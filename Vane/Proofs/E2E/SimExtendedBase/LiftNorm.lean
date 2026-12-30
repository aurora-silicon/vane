module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseLiftNorm.lean)

Content moved verbatim from the original monolithic module.
-/

namespace Vane.Proofs.E2E

open Vane.Pe
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Spec
open Vane.Proofs.ProofHelpers

private theorem have_elim {α β : Type} {a : α} {f : α → β} {r : β}
    (h : (have x := a; f x) = r) : f a = r := h

private abbrev LiftEq (outName : String) (env1 env1' env2 : OnnxValEnv)
    (rhs : Except String OnnxValEnv) : Prop :=
  ∃ y, env1' = (outName, y) :: env1 ∧ rhs = .ok ((outName, y) :: env2)

private theorem liftEq_ite_throw {α : Type} {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {e : String} {k1 k2 : α → Except String OnnxValEnv} {r1 r2 : Except String OnnxValEnv}
    (h : (if c = true then throw e >>= k1 else r1) = .ok env1')
    (hk : r1 = .ok env1' → LiftEq outName env1 env1' env2 r2) :
    LiftEq outName env1 env1' env2 (if c = true then throw e >>= k2 else r2) := by
  cases c with
  | true => cases h
  | false => exact hk h

private theorem liftEq_ite_prop_throw {α : Type} {p : Prop} [Decidable p]
    {outName : String} {env1 env1' env2 : OnnxValEnv}
    {e : String} {k1 k2 : α → Except String OnnxValEnv} {r1 r2 : Except String OnnxValEnv}
    (h : (if p then throw e >>= k1 else r1) = .ok env1')
    (hk : r1 = .ok env1' → LiftEq outName env1 env1' env2 r2) :
    LiftEq outName env1 env1' env2 (if p then throw e >>= k2 else r2) := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h ⊢; exact hk h

private theorem liftEq_ite_branch {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {t1 e1 t2 e2 : Except String OnnxValEnv}
    (h : (if c = true then t1 else e1) = .ok env1')
    (ht : t1 = .ok env1' → LiftEq outName env1 env1' env2 t2)
    (he : e1 = .ok env1' → LiftEq outName env1 env1' env2 e2) :
    LiftEq outName env1 env1' env2 (if c = true then t2 else e2) := by
  cases c with
  | true => exact ht h
  | false => exact he h

private theorem liftEq_bind {α : Type} {outName : String} {env1 env1' env2 : OnnxValEnv}
    {m : Except String α} {k1 k2 : α → Except String OnnxValEnv}
    (h : (m >>= k1) = .ok env1')
    (hk : ∀ a, k1 a = .ok env1' → LiftEq outName env1 env1' env2 (k2 a)) :
    LiftEq outName env1 env1' env2 (m >>= k2) := by
  obtain ⟨a, hm, h1⟩ := except_bind_ok h
  obtain ⟨y, hy, h2⟩ := hk a h1
  exact ⟨y, hy, except_bind_eq_ok hm h2⟩

private theorem liftEq_pure_cons {outName : String} {env1 env1' env2 : OnnxValEnv}
    {y : TensorVal UInt16}
    (h : (pure ((outName, y) :: env1) : Except String OnnxValEnv) = .ok env1') :
    LiftEq outName env1 env1' env2 (pure ((outName, y) :: env2)) := by
  cases h; exact ⟨y, rfl, rfl⟩

private theorem liftEq_map_cons {outName : String} {env1 env1' env2 : OnnxValEnv}
    {m : Except String (TensorVal UInt16)}
    (h : ((fun y => (outName, y) :: env1) <$> m) = .ok env1') :
    LiftEq outName env1 env1' env2 ((fun y => (outName, y) :: env2) <$> m) := by
  obtain ⟨y, hm, hEq⟩ := except_map_ok h
  exact ⟨y, hEq.symm, by rw [hm]; rfl⟩

private theorem liftEq_have {α : Type} {outName : String} {env1 env1' env2 : OnnxValEnv}
    {a : α} {f : α → Except String OnnxValEnv}
    (h : LiftEq outName env1 env1' env2 (f a)) :
    LiftEq outName env1 env1' env2 (have x := a; f x) := h

private theorem liftEq_ite_bool_false {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {a b : Except String OnnxValEnv}
    (hc : c = false) (hb : LiftEq outName env1 env1' env2 b) :
    LiftEq outName env1 env1' env2 (if c = true then a else b) := by
  rw [hc]; exact hb

private theorem fp16_init_isNone_false {fp16Sub fp16Full : List OnnxInitSpec}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    {nm : String} (hSub : (onnxFp16InitLookup fp16Sub nm).isNone = false) :
    (onnxFp16InitLookup fp16Full nm).isNone = false := by
  cases h0 : onnxFp16InitLookup fp16Sub nm with
  | none => simp [h0] at hSub
  | some _ => simp [hFp _ _ h0]

theorem evalOnnxReduceMean_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxReduceMean opset i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxReduceMean opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  change LiftEq nd.outputs[0]! envSub envSub' envFull (evalOnnxReduceMean opset i64 envFull nd)
  unfold evalOnnxReduceMean at hR ⊢
  refine liftEq_ite_prop_throw hR fun h5 => ?_; dsimp -zeta only at h5 ⊢
  obtain ⟨hOutB, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  have hOut : nd.outputs.size = 1 := by simpa [bne_eq_false_iff_eq] using hOutB
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  refine liftEq_ite_bool_false hOutB ?_; dsimp -zeta only
  -- Join point 0: opset < 18 input count guard
  extract_lets -underBinder +onlyGivenNames jp0_1 at h6
  extract_lets -underBinder +onlyGivenNames jp0_2
  have hTail0 : jp0_1 () = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jp0_2 ()) := by
    intro h6b
    dsimp -zeta only [jp0_1] at h6b; dsimp -zeta only [jp0_2]; clear jp0_1 jp0_2 h6
    refine liftEq_bind h6b fun attrs h7 => ?_
    refine liftEq_ite_throw h7 fun h8 => ?_; dsimp -zeta only at h8 ⊢
    obtain ⟨hND, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
    have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome ||
        (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
      simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
    refine liftEq_ite_bool_false hNDf ?_; dsimp -zeta only
    cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
    rw [hX] at h9; rw [hEnv _ _ hX]; dsimp -zeta only at h9 ⊢
    -- Join point 1: `rawAxes`
    extract_lets -underBinder +onlyGivenNames jpRaw1 at h9
    extract_lets -underBinder +onlyGivenNames jpRaw2
    have hTailRaw : ∀ rawAxes, jpRaw1 rawAxes = .ok envSub' →
        LiftEq nd.outputs[0]! envSub envSub' envFull (jpRaw2 rawAxes) := by
      intro rawAxes h10
      dsimp -zeta only [jpRaw1] at h10; dsimp -zeta only [jpRaw2]; clear jpRaw1 jpRaw2 h9
      refine liftEq_ite_branch h10 (fun hNoop => liftEq_pure_cons hNoop) fun hRed => ?_
      -- Join point 2: `sortedAxes`
      extract_lets -underBinder +onlyGivenNames _ jpSort1 at hRed
      extract_lets -underBinder +onlyGivenNames jpSort2
      have hTailSort : ∀ sa, jpSort1 sa = .ok envSub' →
          LiftEq nd.outputs[0]! envSub envSub' envFull (jpSort2 sa) := by
        intro sa h11
        dsimp -zeta only [jpSort1] at h11; dsimp -zeta only [jpSort2]; clear jpSort1 jpSort2 hRed
        refine liftEq_ite_throw h11 fun h12 => ?_; dsimp -zeta only at h12 ⊢
        -- Join point 3: `yKeep`
        extract_lets -underBinder +onlyGivenNames _ jpY1 at h12
        extract_lets -underBinder +onlyGivenNames jpY2
        have hTailY : ∀ yKeep, jpY1 yKeep = .ok envSub' →
            LiftEq nd.outputs[0]! envSub envSub' envFull (jpY2 yKeep) := by
          intro yKeep h13
          dsimp -zeta only [jpY1] at h13; dsimp -zeta only [jpY2]; clear jpY1 jpY2 h12
          refine liftEq_ite_branch h13 (fun hKd => liftEq_pure_cons hKd) fun hSq => ?_
          replace hSq := have_elim hSq; refine liftEq_have ?_
          cases hEv : evalReshape (dropAxesFromShapeAux 0 sa x.shape).toArray yKeep with
          | none => rw [hEv] at hSq; cases hSq
          | some y => rw [hEv] at hSq; dsimp -zeta only at hSq ⊢; exact liftEq_pure_cons hSq
        clear_value jpY1 jpY2
        refine liftEq_ite_branch h12 (fun hE => hTailY _ (except_bind_pure_ok hE)) fun hNE => ?_
        exact liftEq_bind hNE hTailY
      clear_value jpSort1 jpSort2
      refine liftEq_ite_branch hRed (fun hE => hTailSort _ (except_bind_pure_ok hE)) fun hNE => ?_
      exact liftEq_bind hNE hTailSort
    clear_value jpRaw1 jpRaw2
    by_cases h18 : opset < 18
    · rw [ite_eq_left h18] at h9 ⊢; exact hTailRaw _ (except_bind_pure_ok h9)
    · rw [ite_eq_right h18] at h9 ⊢
      refine liftEq_ite_branch h9 (fun hA2 => ?_) (fun hNoA2 => hTailRaw _ (except_bind_pure_ok hNoA2))
      replace hA2 := have_elim hA2; refine liftEq_have ?_
      cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
      | none => rw [hAx] at hA2; cases hA2
      | some axSp =>
        rw [hAx] at hA2; dsimp -zeta only at hA2 ⊢
        refine liftEq_ite_throw hA2 fun hA3 => ?_; dsimp -zeta only at hA3 ⊢
        exact hTailRaw _ (except_bind_pure_ok hA3)
  clear_value jp0_1 jp0_2
  by_cases h18 : opset < 18
  · rw [ite_eq_left h18] at h6 ⊢; exact liftEq_ite_throw h6 hTail0
  · rw [ite_eq_right h18] at h6 ⊢; exact liftEq_ite_throw h6 hTail0

theorem evalOnnxLayerNorm_lift {opset : Int}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxLayerNorm opset envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxLayerNorm opset envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  change LiftEq nd.outputs[0]! envSub envSub' envFull (evalOnnxLayerNorm opset envFull nd)
  unfold evalOnnxLayerNorm at hR ⊢
  refine liftEq_ite_prop_throw hR fun h5 => ?_; dsimp -zeta only at h5 ⊢
  obtain ⟨hIO, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h6 fun attrs h6b => ?_
  refine liftEq_ite_throw h6b fun h6c => ?_; dsimp -zeta only at h6c ⊢
  refine liftEq_ite_throw h6c fun h7 => ?_; dsimp -zeta only at h7 ⊢
  refine liftEq_ite_throw h7 fun h8 => ?_; dsimp -zeta only at h8 ⊢
  obtain ⟨_, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
  refine liftEq_ite_bool_false hFr0 ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  rw [hX] at h9; rw [hEnv _ _ hX]; dsimp -zeta only at h9 ⊢
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => rw [hS] at h9; cases h9 | some s =>
  rw [hS] at h9; rw [hEnv _ _ hS]; dsimp -zeta only at h9 ⊢
  -- Join point: `bias?`
  extract_lets -underBinder +onlyGivenNames jpB1 at h9
  extract_lets -underBinder +onlyGivenNames jpB2
  have hTailB : ∀ bias?, jpB1 bias? = .ok envSub' →
      LiftEq nd.outputs[0]! envSub envSub' envFull (jpB2 bias?) := by
    intro bias? h10
    dsimp -zeta only [jpB1] at h10; dsimp -zeta only [jpB2]; clear jpB1 jpB2 h9
    refine liftEq_ite_throw h10 fun h11 => ?_; dsimp -zeta only at h11 ⊢
    refine liftEq_ite_throw h11 fun h12 => ?_; dsimp -zeta only at h12 ⊢
    -- Join point: optional bias shape guard
    extract_lets -underBinder +onlyGivenNames jpBG1 at h12
    extract_lets -underBinder +onlyGivenNames jpBG2
    have hTailBG : jpBG1 () = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpBG2 ()) := by
      intro h13
      dsimp -zeta only [jpBG1] at h13; dsimp -zeta only [jpBG2]; clear jpBG1 jpBG2 h12
      refine liftEq_ite_throw h13 fun h14 => ?_; dsimp -zeta only at h14 ⊢
      refine liftEq_bind h14 fun _ h15 => ?_
      refine liftEq_bind h15 fun _ h16 => ?_
      refine liftEq_bind h16 fun _ h17 => ?_
      refine liftEq_bind h17 fun _ h18 => ?_
      refine liftEq_bind h18 fun _ h19 => ?_
      refine liftEq_bind h19 fun _ h20 => ?_
      refine liftEq_bind h20 fun _ h21 => ?_
      refine liftEq_bind h21 fun _ h22 => ?_
      cases bias? with
      | none => exact liftEq_pure_cons (except_bind_pure_ok h22)
      | some _ => exact liftEq_map_cons h22
    clear_value jpBG1 jpBG2
    cases bias? with
    | none => exact hTailBG h12
    | some _ => exact liftEq_ite_throw h12 hTailBG
  clear_value jpB1 jpB2
  cases hBOpt : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
  | none => rw [hBOpt] at h9; dsimp -zeta only at h9 ⊢; exact hTailB none (except_bind_pure_ok h9)
  | some bn =>
    rw [hBOpt] at h9; dsimp -zeta only at h9 ⊢
    cases hBi : onnxValEnvLookup envSub bn with
    | none => rw [hBi] at h9; cases h9
    | some b => rw [hBi] at h9; rw [hEnv _ _ hBi]; dsimp -zeta only at h9 ⊢; exact hTailB (some b) (except_bind_pure_ok h9)

theorem evalOnnxGroupNorm_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxGroupNorm opset fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxGroupNorm opset fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  change LiftEq nd.outputs[0]! envSub envSub' envFull (evalOnnxGroupNorm opset fp16Full envFull nd)
  unfold evalOnnxGroupNorm at hR ⊢
  refine liftEq_ite_prop_throw hR fun h5 => ?_; dsimp -zeta only at h5 ⊢
  obtain ⟨hIO, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h6 fun attrsEps h7 => ?_
  refine liftEq_ite_throw h7 fun h8 => ?_; dsimp -zeta only at h8 ⊢
  obtain ⟨_, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
  refine liftEq_ite_bool_false hFr0 ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  rw [hX] at h9; rw [hEnv _ _ hX]; dsimp -zeta only at h9 ⊢
  obtain ⟨hSF, h9b⟩ := except_ite_throw_any h9; clear h9; dsimp -zeta only at h9b
  refine liftEq_ite_bool_false (fp16_init_isNone_false hFp hSF) ?_; dsimp -zeta only
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => rw [hS] at h9b; cases h9b | some s =>
  rw [hS] at h9b; rw [hEnv _ _ hS]; dsimp -zeta only at h9b ⊢
  obtain ⟨hBF, h9c⟩ := except_ite_throw_any h9b; clear h9b; dsimp -zeta only at h9c
  refine liftEq_ite_bool_false (fp16_init_isNone_false hFp hBF) ?_; dsimp -zeta only
  cases hB : onnxValEnvLookup envSub nd.inputs[2]! with | none => rw [hB] at h9c; cases h9c | some b =>
  rw [hB] at h9c; rw [hEnv _ _ hB]; dsimp -zeta only at h9c ⊢
  -- Join point 1: `(is3D, c, h, w, x4)`
  extract_lets -underBinder +onlyGivenNames jpSh1 at h9c
  extract_lets -underBinder +onlyGivenNames jpSh2
  have hTailSh : ∀ tup, jpSh1 tup = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpSh2 tup) := by
    intro ⟨is3D, c, hD, wD, x4⟩ h10
    dsimp -zeta only [jpSh1] at h10; dsimp -zeta only [jpSh2]; clear jpSh1 jpSh2 h9c
    refine liftEq_ite_throw h10 fun h11 => ?_; dsimp -zeta only at h11 ⊢
    refine liftEq_ite_throw h11 fun h12 => ?_; dsimp -zeta only at h12 ⊢
    replace h12 := have_elim h12
    refine liftEq_ite_throw h12 fun h13 => ?_; dsimp -zeta only at h13 ⊢
    replace h13 := have_elim h13
    refine liftEq_ite_throw h13 fun h14 => ?_; dsimp -zeta only at h14 ⊢
    -- Join point 2: `norm`
    extract_lets -underBinder +onlyGivenNames jpN1 at h14
    extract_lets -underBinder +onlyGivenNames jpN2
    have hTailN : ∀ norm, jpN1 norm = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpN2 norm) := by
      intro norm h15
      dsimp -zeta only [jpN1] at h15; dsimp -zeta only [jpN2]; clear jpN1 jpN2 h14
      replace h15 := have_elim h15; refine liftEq_have ?_
      cases hSc : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) s with
      | none => rw [hSc] at h15; cases h15
      | some sc =>
        rw [hSc] at h15; dsimp -zeta only at h15 ⊢
        cases hBc : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) b with
        | none => rw [hBc] at h15; cases h15
        | some bc =>
          rw [hBc] at h15; dsimp -zeta only at h15 ⊢
          refine liftEq_bind h15 fun _ h16 => ?_
          exact liftEq_map_cons h16
    clear_value jpN1 jpN2
    refine liftEq_ite_branch h14 (fun hG1 => ?_) (fun hGn => ?_)
    · refine liftEq_bind hG1 fun _ h => ?_
      refine liftEq_bind h fun _ h => ?_
      refine liftEq_bind h fun _ h => ?_
      refine liftEq_bind h fun _ h => ?_
      refine liftEq_bind h fun _ h => ?_
      refine liftEq_bind h fun _ h => ?_
      refine liftEq_bind h fun norm4 h => ?_
      cases is3D with
      | false => exact hTailN _ (except_bind_pure_ok h)
      | true =>
        cases hR3 : evalReshape #[1, c, wD] norm4 with
        | none => rw [hR3] at h; cases h
        | some n3 => rw [hR3] at h; dsimp -zeta only at h ⊢; exact hTailN _ (except_bind_pure_ok h)
    · replace hGn := have_elim hGn; refine liftEq_have ?_
      refine liftEq_ite_prop_throw hGn fun hG2 => ?_; dsimp -zeta only at hG2 ⊢
      refine liftEq_ite_throw hG2 fun hG3 => ?_; dsimp -zeta only at hG3 ⊢
      cases hR1 : evalReshape #[1, _, _, wD] x4 with
      | none => rw [hR1] at hG3; cases hG3
      | some xG =>
        rw [hR1] at hG3; dsimp -zeta only at hG3 ⊢
        refine liftEq_bind hG3 fun _ h => ?_
        refine liftEq_bind h fun _ h => ?_
        refine liftEq_bind h fun _ h => ?_
        refine liftEq_bind h fun _ h => ?_
        refine liftEq_bind h fun _ h => ?_
        refine liftEq_bind h fun _ h => ?_
        refine liftEq_bind h fun normG h => ?_
        cases hR2 : evalReshape x.shape.toArray normG with
        | none => rw [hR2] at h; cases h
        | some n => rw [hR2] at h; dsimp -zeta only at h ⊢; exact hTailN _ (except_bind_pure_ok h)
  clear_value jpSh1 jpSh2
  rcases x with ⟨xSh, xData⟩; dsimp -zeta only at h9c ⊢
  split at h9c
  · refine liftEq_ite_throw h9c fun h10 => ?_; dsimp -zeta only at h10 ⊢
    exact hTailSh _ (except_bind_pure_ok h10)
  · refine liftEq_ite_throw h9c fun h10 => ?_; dsimp -zeta only at h10 ⊢
    cases hR4 : evalReshape #[1, _, 1, _] ⟨_, xData⟩ with
    | none => rw [hR4] at h10; cases h10
    | some x4 => rw [hR4] at h10; dsimp -zeta only at h10 ⊢; exact hTailSh _ (except_bind_pure_ok h10)
  · cases h9c

theorem evalOnnxBatchNorm_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hR : evalOnnxBatchNorm opset fp16Sub envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxBatchNorm opset fp16Full envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  change LiftEq nd.outputs[0]! envSub envSub' envFull (evalOnnxBatchNorm opset fp16Full envFull nd)
  unfold evalOnnxBatchNorm at hR ⊢
  refine liftEq_ite_prop_throw hR fun h5 => ?_; dsimp -zeta only at h5 ⊢
  obtain ⟨hIO, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h6 fun attrsEps h7 => ?_
  refine liftEq_ite_throw h7 fun h8 => ?_; dsimp -zeta only at h8 ⊢
  obtain ⟨_, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
  refine liftEq_ite_bool_false hFr0 ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  rw [hX] at h9; rw [hEnv _ _ hX]; dsimp -zeta only at h9 ⊢
  obtain ⟨hSF, h9b⟩ := except_ite_throw_any h9; clear h9; dsimp -zeta only at h9b
  refine liftEq_ite_bool_false (fp16_init_isNone_false hFp hSF) ?_; dsimp -zeta only
  cases hS : onnxValEnvLookup envSub nd.inputs[1]! with | none => rw [hS] at h9b; cases h9b | some s =>
  rw [hS] at h9b; rw [hEnv _ _ hS]; dsimp -zeta only at h9b ⊢
  obtain ⟨hBF, h9c⟩ := except_ite_throw_any h9b; clear h9b; dsimp -zeta only at h9c
  refine liftEq_ite_bool_false (fp16_init_isNone_false hFp hBF) ?_; dsimp -zeta only
  cases hB : onnxValEnvLookup envSub nd.inputs[2]! with | none => rw [hB] at h9c; cases h9c | some b =>
  rw [hB] at h9c; rw [hEnv _ _ hB]; dsimp -zeta only at h9c ⊢
  obtain ⟨hMF, h9d⟩ := except_ite_throw_any h9c; clear h9c; dsimp -zeta only at h9d
  refine liftEq_ite_bool_false (fp16_init_isNone_false hFp hMF) ?_; dsimp -zeta only
  cases hM : onnxValEnvLookup envSub nd.inputs[3]! with | none => rw [hM] at h9d; cases h9d | some m =>
  rw [hM] at h9d; rw [hEnv _ _ hM]; dsimp -zeta only at h9d ⊢
  obtain ⟨hVF, h9e⟩ := except_ite_throw_any h9d; clear h9d; dsimp -zeta only at h9e
  refine liftEq_ite_bool_false (fp16_init_isNone_false hFp hVF) ?_; dsimp -zeta only
  cases hV : onnxValEnvLookup envSub nd.inputs[4]! with | none => rw [hV] at h9e; cases h9e | some v =>
  rw [hV] at h9e; rw [hEnv _ _ hV]; dsimp -zeta only at h9e ⊢
  -- Join point: `(is3D, c)`
  extract_lets -underBinder +onlyGivenNames jpSh1 at h9e
  extract_lets -underBinder +onlyGivenNames jpSh2
  have hTailSh : ∀ tup, jpSh1 tup = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpSh2 tup) := by
    intro ⟨is3D, c⟩ h10
    dsimp -zeta only [jpSh1] at h10; dsimp -zeta only [jpSh2]; clear jpSh1 jpSh2 h9e
    refine liftEq_ite_throw h10 fun h11 => ?_; dsimp -zeta only at h11 ⊢
    refine liftEq_ite_throw h11 fun h12 => ?_; dsimp -zeta only at h12 ⊢
    refine liftEq_ite_throw h12 fun h13 => ?_; dsimp -zeta only at h13 ⊢
    refine liftEq_ite_throw h13 fun h14 => ?_; dsimp -zeta only at h14 ⊢
    replace h14 := have_elim h14; refine liftEq_have ?_
    cases h1 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) s with | none => rw [h1] at h14; cases h14 | some _ =>
    rw [h1] at h14; dsimp -zeta only at h14 ⊢
    cases h2 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) b with | none => rw [h2] at h14; cases h14 | some _ =>
    rw [h2] at h14; dsimp -zeta only at h14 ⊢
    cases h3 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) m with | none => rw [h3] at h14; cases h14 | some _ =>
    rw [h3] at h14; dsimp -zeta only at h14 ⊢
    cases h4 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) v with | none => rw [h4] at h14; cases h14 | some _ =>
    rw [h4] at h14; dsimp -zeta only at h14 ⊢
    refine liftEq_bind h14 fun _ h => ?_
    refine liftEq_bind h fun _ h => ?_
    refine liftEq_bind h fun _ h => ?_
    refine liftEq_bind h fun _ h => ?_
    refine liftEq_bind h fun _ h => ?_
    exact liftEq_map_cons h
  clear_value jpSh1 jpSh2
  rcases x with ⟨xSh, xData⟩; dsimp -zeta only at h9e ⊢
  split at h9e
  · refine liftEq_ite_throw h9e fun h10 => ?_; dsimp -zeta only at h10 ⊢
    exact hTailSh _ (except_bind_pure_ok h10)
  · refine liftEq_ite_throw h9e fun h10 => ?_; dsimp -zeta only at h10 ⊢
    exact hTailSh _ (except_bind_pure_ok h10)
  · cases h9e

theorem evalOnnxSlice_lift {opset : Int} {i64 : OnnxInt64InitMap}
    {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hSl : evalOnnxSlice opset i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxSlice opset i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  change LiftEq nd.outputs[0]! envSub envSub' envFull (evalOnnxSlice opset i64 envFull nd)
  unfold evalOnnxSlice at hSl ⊢
  refine liftEq_ite_prop_throw hSl fun h5 => ?_; dsimp -zeta only at h5 ⊢
  obtain ⟨hIO, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_ite_throw h6 fun h7 => ?_; dsimp -zeta only at h7 ⊢
  refine liftEq_ite_throw h7 fun h8 => ?_; dsimp -zeta only at h8 ⊢
  obtain ⟨hND, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome ||
      (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
  refine liftEq_ite_bool_false hNDf ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  rw [hX] at h9; rw [hEnv _ _ hX]; dsimp -zeta only at h9 ⊢
  refine liftEq_bind h9 fun starts h9b => ?_
  refine liftEq_bind h9b fun ends h9c => ?_
  refine liftEq_ite_throw h9c fun h10 => ?_; dsimp -zeta only at h10 ⊢
  replace h10 := have_elim h10
  refine liftEq_ite_prop_throw h10 fun h11 => ?_; dsimp -zeta only at h11 ⊢
  -- Join point 1: `axes`
  extract_lets -underBinder +onlyGivenNames jpAx1 at h11
  extract_lets -underBinder +onlyGivenNames jpAx2
  have hTailAx : ∀ axes, jpAx1 axes = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpAx2 axes) := by
    intro axes h12
    dsimp -zeta only [jpAx1] at h12; dsimp -zeta only [jpAx2]; clear jpAx1 jpAx2 h11
    -- Join point 2: `steps`
    extract_lets -underBinder +onlyGivenNames jpSt1 at h12
    extract_lets -underBinder +onlyGivenNames jpSt2
    have hTailSt : ∀ steps, jpSt1 steps = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpSt2 steps) := by
      intro steps h13
      dsimp -zeta only [jpSt1] at h13; dsimp -zeta only [jpSt2]; clear jpSt1 jpSt2 h12
      replace h13 := have_elim h13; refine liftEq_have ?_
      refine liftEq_bind h13 fun ⟨beg, en, st⟩ h14 => ?_
      cases hEv : evalSlice beg en st x with
      | none => rw [hEv] at h14; cases h14
      | some y => rw [hEv] at h14; dsimp -zeta only at h14 ⊢; exact liftEq_pure_cons h14
    clear_value jpSt1 jpSt2
    refine liftEq_ite_branch h12 (fun hS => ?_) (fun hNoS => hTailSt _ (except_bind_pure_ok hNoS))
    refine liftEq_bind hS fun s hS1 => ?_
    refine liftEq_ite_throw hS1 fun hS2 => ?_; dsimp -zeta only at hS2 ⊢
    exact hTailSt _ (except_bind_pure_ok hS2)
  clear_value jpAx1 jpAx2
  refine liftEq_ite_branch h11 (fun hA => ?_) (fun hNoA => hTailAx _ (except_bind_pure_ok hNoA))
  refine liftEq_bind hA fun a hA1 => ?_
  refine liftEq_ite_throw hA1 fun hA2 => ?_; dsimp -zeta only at hA2 ⊢
  exact hTailAx _ (except_bind_pure_ok hA2)


end Vane.Proofs.E2E
