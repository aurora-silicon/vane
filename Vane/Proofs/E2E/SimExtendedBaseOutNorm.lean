module
public import Vane.Spec.OnnxGraphSem
import Vane.Proofs.ProofHelpers
import Vane.Proofs.E2E.SimExtendedBase

public section

/-!
# Split submodule of `SimExtendedBase`/`SimDenseConvT1D` (Vane/Proofs/E2E/SimExtendedBaseOutNorm.lean)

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

private theorem except_ite_branch_ok {ε α : Type} {c : Bool} {t e : Except ε α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r)
    (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

private theorem except_ite_prop_ite_throw_ok {ε α : Type} {p : Prop} [Decidable p]
    {c1 c2 : Bool} {e1 e2 : ε} {k : Unit → Except ε α} {r : α}
    (h : (if p then (if c1 = true then throw e1 >>= k else k ())
          else (if c2 = true then throw e2 >>= k else k ())) = .ok r) :
    k () = .ok r := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact (except_ite_throw_any h).2
  · rw [ite_eq_right hp] at h; exact (except_ite_throw_any h).2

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

private theorem liftEq_ite_bool_false {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {a b : Except String OnnxValEnv}
    (hc : c = false) (hb : LiftEq outName env1 env1' env2 b) :
    LiftEq outName env1 env1' env2 (if c = true then a else b) := by
  rw [hc]; exact hb

private theorem liftEq_opt_reshape_jp {outName : String} {env1 env1' env2 : OnnxValEnv}
    {c : Bool} {o : Option (TensorVal UInt16)} {fallback : TensorVal UInt16} {err : String}
    {jp1 jp2 : TensorVal UInt16 → Except String OnnxValEnv}
    (hTail : ∀ t, jp1 t = .ok env1' → LiftEq outName env1 env1' env2 (jp2 t))
    (h : (if c = true then
            match (generalizing := false) o with
            | some t => do let v ← pure t; jp1 v
            | none => do let v ← throw err; jp1 v
          else do let v ← pure fallback; jp1 v) = .ok env1') :
    LiftEq outName env1 env1' env2
      (if c = true then
         match (generalizing := false) o with
         | some t => do let v ← pure t; jp2 v
         | none => do let v ← throw err; jp2 v
       else do let v ← pure fallback; jp2 v) := by
  cases c with
  | false => exact hTail fallback (except_bind_pure_ok h)
  | true =>
    cases o with
    | none => cases h
    | some t => exact hTail t (except_bind_pure_ok h)

theorem evalOnnxReduceMean_out {opset : Int} {i64 : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxReduceMean opset i64 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxReduceMean at h
  obtain ⟨_, h1⟩ := except_ite_prop_throw_any h; clear h; dsimp -zeta only at h1
  obtain ⟨hOut, h2⟩ := except_ite_throw_any h1; clear h1; dsimp -zeta only at h2
  have hOut1 : nd.outputs.size = 1 := by simpa [bne_eq_false_iff_eq] using hOut
  extract_lets -underBinder +onlyGivenNames jp0 at h2
  have h2b : jp0 () = .ok env' := except_ite_prop_ite_throw_ok h2
  clear h2; dsimp -zeta only [jp0] at h2b; clear jp0
  obtain ⟨attrs, _, h3⟩ := except_bind_ok h2b; clear h2b
  obtain ⟨hNe, h4⟩ := except_ite_throw_any h3; clear h3; dsimp -zeta only at h4
  obtain ⟨hND, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  cases hX : onnxValEnvLookup env nd.inputs[0]! with
  | none => rw [hX] at h5; cases h5
  | some x =>
    rw [hX] at h5; dsimp -zeta only at h5
    extract_lets -underBinder +onlyGivenNames jpRaw at h5
    have hRaw : ∃ rawAxes, jpRaw rawAxes = .ok env' := by
      clear_value jpRaw
      by_cases h18 : opset < 18
      · rw [ite_eq_left h18] at h5; exact ⟨_, except_bind_pure_ok h5⟩
      · rw [ite_eq_right h18] at h5
        refine except_ite_branch_ok h5 (fun hA2 => ?_) (fun hNoA2 => ⟨_, except_bind_pure_ok hNoA2⟩)
        replace hA2 := have_elim hA2
        cases hAx : onnxInt64EnvLookup i64 nd.inputs[1]! with
        | none => rw [hAx] at hA2; cases hA2
        | some axSp =>
          rw [hAx] at hA2; dsimp -zeta only at hA2
          have hAx2 := (except_ite_throw_any hA2).2; dsimp -zeta only at hAx2
          exact ⟨_, except_bind_pure_ok hAx2⟩
    clear h5; obtain ⟨rawAxes, h7⟩ := hRaw; dsimp -zeta only [jpRaw] at h7; clear jpRaw
    refine except_ite_branch_ok h7 (fun hNoop => ?_) (fun hRed => ?_)
    · cases hNoop; exact ⟨hOut1, hNe, hND', x, rfl⟩
    · extract_lets -underBinder +onlyGivenNames _ jpSort at hRed
      have hSort : ∃ sa, jpSort sa = .ok env' := by
        clear_value jpSort
        refine except_ite_branch_ok hRed (fun hE => ⟨_, except_bind_pure_ok hE⟩) (fun hNE => ?_)
        obtain ⟨sa, _, hSa⟩ := except_bind_ok hNE; exact ⟨sa, hSa⟩
      clear hRed; obtain ⟨sa, h8⟩ := hSort; dsimp -zeta only [jpSort] at h8; clear jpSort
      have h9 := (except_ite_throw_any h8).2; clear h8; dsimp -zeta only at h9
      extract_lets -underBinder +onlyGivenNames _ jpY at h9
      have hY : ∃ yKeep, jpY yKeep = .ok env' := by
        clear_value jpY
        refine except_ite_branch_ok h9 (fun hE => ⟨_, except_bind_pure_ok hE⟩) (fun hNE => ?_)
        obtain ⟨yK, _, hYK⟩ := except_bind_ok hNE; exact ⟨yK, hYK⟩
      clear h9; obtain ⟨yKeep, h10⟩ := hY; dsimp -zeta only [jpY] at h10; clear jpY
      refine except_ite_branch_ok h10 (fun hKd => ?_) (fun hSq => ?_)
      · cases hKd; exact ⟨hOut1, hNe, hND', yKeep, rfl⟩
      · replace hSq := have_elim hSq
        cases hR : evalReshape (dropAxesFromShapeAux 0 sa x.shape).toArray yKeep with
        | none => rw [hR] at hSq; cases hSq
        | some y => rw [hR] at hSq; cases hSq; exact ⟨hOut1, hNe, hND', y, rfl⟩

theorem evalOnnxGroupNorm_out {opset : Int} {fp16 : List OnnxInitSpec}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxGroupNorm opset fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxGroupNorm at h
  obtain ⟨_, h1⟩ := except_ite_prop_throw_any h; clear h; dsimp -zeta only at h1
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1; clear h1; dsimp -zeta only at h2
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  obtain ⟨_, _, h3⟩ := except_bind_ok h2; clear h2
  obtain ⟨hNe, h4⟩ := except_ite_throw_any h3; clear h3; dsimp -zeta only at h4
  obtain ⟨hND, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h5; cases h5 | some x =>
  rw [hX] at h5; dsimp -zeta only at h5
  obtain ⟨_, h5b⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h5b
  cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => rw [hS] at h5b; cases h5b | some s =>
  rw [hS] at h5b; dsimp -zeta only at h5b
  obtain ⟨_, h5c⟩ := except_ite_throw_any h5b; clear h5b; dsimp -zeta only at h5c
  cases hB : onnxValEnvLookup env nd.inputs[2]! with | none => rw [hB] at h5c; cases h5c | some b =>
  rw [hB] at h5c; dsimp -zeta only at h5c
  extract_lets -underBinder +onlyGivenNames jpSh at h5c
  have hSh : ∃ tup, jpSh tup = .ok env' := by
    clear_value jpSh
    rcases x with ⟨xSh, xData⟩; dsimp -zeta only at h5c
    split at h5c
    · have h6 := (except_ite_throw_any h5c).2; dsimp -zeta only at h6
      exact ⟨_, except_bind_pure_ok h6⟩
    · have h6 := (except_ite_throw_any h5c).2; dsimp -zeta only at h6
      split at h6
      · exact ⟨_, except_bind_pure_ok h6⟩
      · cases h6
    · cases h5c
  clear h5c; obtain ⟨⟨is3D, c, hD, wD, x4⟩, h6⟩ := hSh; dsimp -zeta only [jpSh] at h6; clear jpSh
  have h7 := (except_ite_throw_any h6).2; clear h6; dsimp -zeta only at h7
  have h8 := (except_ite_throw_any h7).2; clear h7; dsimp -zeta only at h8
  have h9 := (except_ite_throw_any (have_elim h8)).2; clear h8; dsimp -zeta only at h9
  have h10 := (except_ite_throw_any (have_elim h9)).2; clear h9; dsimp -zeta only at h10
  extract_lets -underBinder +onlyGivenNames jpNorm at h10
  have hNorm : ∃ norm, jpNorm norm = .ok env' := by
    clear_value jpNorm
    refine except_ite_branch_ok h10 (fun hG1 => ?_) (fun hGn => ?_)
    · obtain ⟨_, _, hG1⟩ := except_bind_ok hG1
      obtain ⟨_, _, hG1⟩ := except_bind_ok hG1
      obtain ⟨_, _, hG1⟩ := except_bind_ok hG1
      obtain ⟨_, _, hG1⟩ := except_bind_ok hG1
      obtain ⟨_, _, hG1⟩ := except_bind_ok hG1
      obtain ⟨_, _, hG1⟩ := except_bind_ok hG1
      obtain ⟨norm4, _, hG1⟩ := except_bind_ok hG1
      refine except_ite_branch_ok hG1 (fun h3D => ?_) (fun h4D => ⟨_, except_bind_pure_ok h4D⟩)
      split at h3D
      · exact ⟨_, except_bind_pure_ok h3D⟩
      · cases h3D
    · replace hGn := have_elim hGn
      have hG2 := (except_ite_prop_throw_any hGn).2; dsimp -zeta only at hG2
      have hG3 := (except_ite_throw_any hG2).2; dsimp -zeta only at hG3
      split at hG3
      · obtain ⟨_, _, hG3⟩ := except_bind_ok hG3
        obtain ⟨_, _, hG3⟩ := except_bind_ok hG3
        obtain ⟨_, _, hG3⟩ := except_bind_ok hG3
        obtain ⟨_, _, hG3⟩ := except_bind_ok hG3
        obtain ⟨_, _, hG3⟩ := except_bind_ok hG3
        obtain ⟨_, _, hG3⟩ := except_bind_ok hG3
        obtain ⟨normG, _, hG3⟩ := except_bind_ok hG3
        split at hG3
        · exact ⟨_, except_bind_pure_ok hG3⟩
        · cases hG3
      · cases hG3
  clear h10; obtain ⟨norm, h11⟩ := hNorm; dsimp -zeta only [jpNorm] at h11; clear jpNorm
  replace h11 := have_elim h11
  cases hSc : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) s with
  | none => rw [hSc] at h11; cases h11
  | some sc =>
    rw [hSc] at h11; dsimp -zeta only at h11
    cases hBc : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) b with
    | none => rw [hBc] at h11; cases h11
    | some bc =>
      rw [hBc] at h11; dsimp -zeta only at h11
      obtain ⟨_, _, h12⟩ := except_bind_ok h11
      obtain ⟨y, _, hP⟩ := except_map_ok h12
      exact ⟨hOut, hNe, hND, y, hP.symm⟩

theorem evalOnnxBatchNorm_out {opset : Int} {fp16 : List OnnxInitSpec}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxBatchNorm opset fp16 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  unfold evalOnnxBatchNorm at h
  obtain ⟨_, h1⟩ := except_ite_prop_throw_any h; clear h; dsimp -zeta only at h1
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1; clear h1; dsimp -zeta only at h2
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  obtain ⟨_, _, h3⟩ := except_bind_ok h2; clear h2
  obtain ⟨hNe, h4⟩ := except_ite_throw_any h3; clear h3; dsimp -zeta only at h4
  obtain ⟨hND, h5⟩ := except_ite_throw_any h4; clear h4; dsimp -zeta only at h5
  cases hX : onnxValEnvLookup env nd.inputs[0]! with | none => rw [hX] at h5; cases h5 | some x =>
  rw [hX] at h5; dsimp -zeta only at h5
  have h5b := (except_ite_throw_any h5).2; clear h5; dsimp -zeta only at h5b
  cases hS : onnxValEnvLookup env nd.inputs[1]! with | none => rw [hS] at h5b; cases h5b | some s =>
  rw [hS] at h5b; dsimp -zeta only at h5b
  have h5c := (except_ite_throw_any h5b).2; clear h5b; dsimp -zeta only at h5c
  cases hB : onnxValEnvLookup env nd.inputs[2]! with | none => rw [hB] at h5c; cases h5c | some b =>
  rw [hB] at h5c; dsimp -zeta only at h5c
  have h5d := (except_ite_throw_any h5c).2; clear h5c; dsimp -zeta only at h5d
  cases hM : onnxValEnvLookup env nd.inputs[3]! with | none => rw [hM] at h5d; cases h5d | some m =>
  rw [hM] at h5d; dsimp -zeta only at h5d
  have h5e := (except_ite_throw_any h5d).2; clear h5d; dsimp -zeta only at h5e
  cases hV : onnxValEnvLookup env nd.inputs[4]! with | none => rw [hV] at h5e; cases h5e | some v =>
  rw [hV] at h5e; dsimp -zeta only at h5e
  extract_lets -underBinder +onlyGivenNames jpSh at h5e
  have hSh : ∃ tup, jpSh tup = .ok env' := by
    clear_value jpSh
    rcases x with ⟨xSh, xData⟩; dsimp -zeta only at h5e
    split at h5e
    · have h6 := (except_ite_throw_any h5e).2; dsimp -zeta only at h6
      exact ⟨_, except_bind_pure_ok h6⟩
    · have h6 := (except_ite_throw_any h5e).2; dsimp -zeta only at h6
      exact ⟨_, except_bind_pure_ok h6⟩
    · cases h5e
  clear h5e; obtain ⟨⟨is3D, c⟩, h6⟩ := hSh; dsimp -zeta only [jpSh] at h6; clear jpSh
  have h7 := (except_ite_throw_any h6).2; clear h6; dsimp -zeta only at h7
  have h8 := (except_ite_throw_any h7).2; clear h7; dsimp -zeta only at h8
  have h9 := (except_ite_throw_any h8).2; clear h8; dsimp -zeta only at h9
  have h10 := have_elim (except_ite_throw_any h9).2; clear h9
  cases h1 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) s with | none => rw [h1] at h10; cases h10 | some _ =>
  rw [h1] at h10; dsimp -zeta only at h10
  cases h2 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) b with | none => rw [h2] at h10; cases h10 | some _ =>
  rw [h2] at h10; dsimp -zeta only at h10
  cases h3 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) m with | none => rw [h3] at h10; cases h10 | some _ =>
  rw [h3] at h10; dsimp -zeta only at h10
  cases h4 : evalReshape (if is3D then #[1, c, 1] else #[1, c, 1, 1]) v with | none => rw [h4] at h10; cases h10 | some _ =>
  rw [h4] at h10; dsimp -zeta only at h10
  obtain ⟨_, _, h11⟩ := except_bind_ok h10
  obtain ⟨_, _, h12⟩ := except_bind_ok h11
  obtain ⟨_, _, h13⟩ := except_bind_ok h12
  obtain ⟨_, _, h14⟩ := except_bind_ok h13
  obtain ⟨_, _, h15⟩ := except_bind_ok h14
  obtain ⟨y, _, hP⟩ := except_map_ok h15
  exact ⟨hOut, hNe, hND, y, hP.symm⟩

theorem evalOnnxPad_lift {opset : Int} {fp16Sub fp16Full : List OnnxInitSpec}
    {i64 : OnnxInt64InitMap} {envSub envSub' envFull : OnnxValEnv} {nd : OnnxNode}
    (hFp : ∀ nm sp, onnxFp16InitLookup fp16Sub nm = some sp → onnxFp16InitLookup fp16Full nm = some sp)
    (hEnv : ∀ nm tv, onnxValEnvLookup envSub nm = some tv → onnxValEnvLookup envFull nm = some tv)
    (hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup envFull nm).isSome = false)
    (hPd : evalOnnxPad opset fp16Sub i64 envSub nd = .ok envSub') :
    ∃ y, envSub' = [(nd.outputs[0]!, y)] ++ envSub ∧
      evalOnnxPad opset fp16Full i64 envFull nd = .ok ([(nd.outputs[0]!, y)] ++ envFull) := by
  change LiftEq nd.outputs[0]! envSub envSub' envFull (evalOnnxPad opset fp16Full i64 envFull nd)
  unfold evalOnnxPad at hPd ⊢
  refine liftEq_ite_prop_throw hPd fun h5 => ?_; dsimp -zeta only at h5 ⊢
  obtain ⟨hIO, h6⟩ := except_ite_throw_any h5; clear h5; dsimp -zeta only at h6
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  have hFr0 : (onnxValEnvLookup envFull nd.outputs[0]!).isSome = false :=
    hFrOut _ (by rw [array_toList_singleton hOut]; simp)
  refine liftEq_ite_bool_false hIO ?_; dsimp -zeta only
  refine liftEq_bind h6 fun _ h7 => ?_
  refine liftEq_ite_throw h7 fun h8 => ?_; dsimp -zeta only at h8 ⊢
  obtain ⟨hND, h9⟩ := except_ite_throw_any h8; clear h8; dsimp -zeta only at h9
  have hNDf : ((onnxValEnvLookup envFull nd.outputs[0]!).isSome ||
      (onnxInt64EnvLookup i64 nd.outputs[0]!).isSome) = false := by
    simp only [Bool.or_eq_false_iff] at hND ⊢; exact ⟨hFr0, hND.2⟩
  refine liftEq_ite_bool_false hNDf ?_; dsimp -zeta only
  cases hX : onnxValEnvLookup envSub nd.inputs[0]! with | none => rw [hX] at h9; cases h9 | some x =>
  rw [hX] at h9; rw [hEnv _ _ hX]; dsimp -zeta only at h9 ⊢
  cases hPs : onnxInt64EnvLookup i64 nd.inputs[1]! with | none => rw [hPs] at h9; cases h9 | some ps =>
  rw [hPs] at h9; dsimp -zeta only at h9 ⊢
  refine liftEq_ite_throw h9 fun h10 => ?_; dsimp -zeta only at h10 ⊢
  -- Join point 1: `(is3D, c, h, w)` from `x.shape`
  extract_lets -underBinder +onlyGivenNames jpSh1 at h10
  extract_lets -underBinder +onlyGivenNames jpSh2
  have hTailSh : ∀ tup, jpSh1 tup = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpSh2 tup) := by
    intro ⟨is3D, c, hD, wD⟩ hS1
    dsimp -zeta only [jpSh1] at hS1; dsimp -zeta only [jpSh2]; clear jpSh1 jpSh2 h10
    refine liftEq_bind hS1 fun padsNat h11 => ?_
    -- Join point 2: `(pC0, pH0, pW0, pC1, pH1, pW1)` from `is3D` & `padsNat`
    extract_lets -underBinder +onlyGivenNames jpP1 at h11
    extract_lets -underBinder +onlyGivenNames jpP2
    have hTailP : ∀ tup, jpP1 tup = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpP2 tup) := by
      intro ⟨pC0, pH0, pW0, pC1, pH1, pW1⟩ hP1
      dsimp -zeta only [jpP1] at hP1; dsimp -zeta only [jpP2]; clear jpP1 jpP2 h11
      -- Join point 3: `fillWord`
      extract_lets -underBinder +onlyGivenNames jpF1 at hP1
      extract_lets -underBinder +onlyGivenNames jpF2
      have hTailF : ∀ fillWord, jpF1 fillWord = .ok envSub' →
          LiftEq nd.outputs[0]! envSub envSub' envFull (jpF2 fillWord) := by
        intro fillWord hF1
        dsimp -zeta only [jpF1] at hF1; dsimp -zeta only [jpF2]; clear jpF1 jpF2 hP1
        replace hF1 := have_elim (have_elim (have_elim hF1))
        refine liftEq_ite_throw hF1 fun hF2 => ?_; dsimp -zeta only at hF2 ⊢
        refine liftEq_ite_throw hF2 fun hF3 => ?_; dsimp -zeta only at hF3 ⊢
        refine liftEq_ite_throw hF3 fun hF4 => ?_; dsimp -zeta only at hF4 ⊢
        refine liftEq_ite_branch hF4 (fun hZ => liftEq_pure_cons hZ) fun hNZ => ?_
        -- Join point 4: `x4`
        extract_lets -underBinder +onlyGivenNames jpX1 at hNZ
        extract_lets -underBinder +onlyGivenNames jpX2
        have hTailX : ∀ x4, jpX1 x4 = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpX2 x4) := by
          intro x4 hX1
          dsimp -zeta only [jpX1] at hX1; dsimp -zeta only [jpX2]; clear jpX1 jpX2 hNZ
          -- Join point 5: `curC`
          extract_lets -underBinder +onlyGivenNames jpC1 at hX1
          extract_lets -underBinder +onlyGivenNames jpC2
          have hTailC : ∀ curC, jpC1 curC = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpC2 curC) := by
            intro curC hC1
            dsimp -zeta only [jpC1] at hC1; dsimp -zeta only [jpC2]; clear jpC1 jpC2 hX1
            -- Join point 6: `curH`
            extract_lets -underBinder +onlyGivenNames jpH1 at hC1
            extract_lets -underBinder +onlyGivenNames jpH2
            have hTailH : ∀ curH, jpH1 curH = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpH2 curH) := by
              intro curH hH1
              dsimp -zeta only [jpH1] at hH1; dsimp -zeta only [jpH2]; clear jpH1 jpH2 hC1
              -- Join point 7: `curW`
              extract_lets -underBinder +onlyGivenNames jpW1 at hH1
              extract_lets -underBinder +onlyGivenNames jpW2
              have hTailW : ∀ curW, jpW1 curW = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpW2 curW) := by
                intro curW hW1
                dsimp -zeta only [jpW1] at hW1; dsimp -zeta only [jpW2]; clear jpW1 jpW2 hH1
                -- Join point 8: `y`
                extract_lets -underBinder +onlyGivenNames jpY1 at hW1
                extract_lets -underBinder +onlyGivenNames jpY2
                have hTailY : ∀ y, jpY1 y = .ok envSub' → LiftEq nd.outputs[0]! envSub envSub' envFull (jpY2 y) := by
                  intro y hY1
                  dsimp -zeta only [jpY1] at hY1; dsimp -zeta only [jpY2]; clear jpY1 jpY2 hW1
                  exact liftEq_pure_cons hY1
                clear_value jpY1 jpY2
                exact liftEq_opt_reshape_jp hTailY hW1
              clear_value jpW1 jpW2
              exact liftEq_opt_reshape_jp hTailW hH1
            clear_value jpH1 jpH2
            exact liftEq_opt_reshape_jp hTailH hC1
          clear_value jpC1 jpC2
          exact liftEq_opt_reshape_jp hTailC hX1
        clear_value jpX1 jpX2
        exact liftEq_opt_reshape_jp hTailX hNZ
      clear_value jpF1 jpF2
      cases hCOpt : (if (nd.inputs.size == 3 && !nd.inputs[2]!.isEmpty) = true then some nd.inputs[2]! else none) with
      | none => rw [hCOpt] at hP1; dsimp -zeta only at hP1 ⊢; exact hTailF 0x0000 (except_bind_pure_ok hP1)
      | some cvName =>
        rw [hCOpt] at hP1; dsimp -zeta only at hP1 ⊢
        obtain ⟨hFi, hFb⟩ := except_ite_throw_any hP1; clear hP1; dsimp -zeta only at hFb
        have hFiF : (onnxFp16InitLookup fp16Full cvName).isNone = false := by
          cases h0 : onnxFp16InitLookup fp16Sub cvName with
          | none => simp [h0] at hFi
          | some _ => simp [hFp _ _ h0]
        refine liftEq_ite_bool_false hFiF ?_; dsimp -zeta only
        cases hCv : onnxValEnvLookup envSub cvName with | none => rw [hCv] at hFb; cases hFb | some cv =>
        rw [hCv] at hFb; rw [hEnv _ _ hCv]; dsimp -zeta only at hFb ⊢
        rcases cv with ⟨cvSh, cvData⟩; dsimp -zeta only at hFb ⊢
        split at hFb
        · refine liftEq_ite_throw hFb fun hFc => ?_; dsimp -zeta only at hFc ⊢
          exact hTailF _ (except_bind_pure_ok hFc)
        · refine liftEq_ite_throw hFb fun hFc => ?_; dsimp -zeta only at hFc ⊢
          exact hTailF _ (except_bind_pure_ok hFc)
        · cases hFb
    clear_value jpP1 jpP2
    refine liftEq_ite_branch h11 (fun h11 => ?_) (fun h11 => ?_)
    · split at h11
      · refine liftEq_ite_throw h11 fun h12 => ?_; dsimp -zeta only at h12 ⊢
        exact hTailP _ (except_bind_pure_ok h12)
      · cases h11
    · split at h11
      · refine liftEq_ite_throw h11 fun h12 => ?_; dsimp -zeta only at h12 ⊢
        exact hTailP _ (except_bind_pure_ok h12)
      · cases h11
  clear_value jpSh1 jpSh2
  rcases x with ⟨xSh, xData⟩; dsimp -zeta only at h10 ⊢
  split at h10
  · refine liftEq_ite_throw h10 fun h10b => ?_; dsimp -zeta only at h10b ⊢
    exact hTailSh _ (except_bind_pure_ok h10b)
  · refine liftEq_ite_throw h10 fun h10b => ?_; dsimp -zeta only at h10b ⊢
    exact hTailSh _ (except_bind_pure_ok h10b)
  · cases h10

theorem evalOnnxPad_out {opset : Int} {fp16 : List OnnxInitSpec} {i64 : OnnxInt64InitMap}
    {env env' : OnnxValEnv} {nd : OnnxNode}
    (h : evalOnnxPad opset fp16 i64 env nd = .ok env') :
    nd.outputs.size = 1 ∧ nd.outputs[0]!.isEmpty = false ∧
    (onnxValEnvLookup env nd.outputs[0]!).isSome = false ∧
    ∃ y, env' = (nd.outputs[0]!, y) :: env := by
  have hUnf := h
  unfold evalOnnxPad at hUnf
  obtain ⟨_, h1⟩ := except_ite_prop_throw_any hUnf; clear hUnf; dsimp -zeta only at h1
  obtain ⟨hIO, h2⟩ := except_ite_throw_any h1; clear h1; dsimp -zeta only at h2
  have hOut : nd.outputs.size = 1 := by
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hIO; exact hIO.2
  obtain ⟨_, _, h3⟩ := except_bind_ok h2; clear h2
  obtain ⟨hNe, h4⟩ := except_ite_throw_any h3; clear h3; dsimp -zeta only at h4
  obtain ⟨hND, _⟩ := except_ite_throw_any h4; clear h4
  have hND' : (onnxValEnvLookup env nd.outputs[0]!).isSome = false := by
    simp only [Bool.or_eq_false_iff] at hND; exact hND.1
  have hFrOut : ∀ nm ∈ nd.outputs.toList, (onnxValEnvLookup env nm).isSome = false := by
    intro nm hM; rw [array_toList_singleton hOut, List.mem_singleton] at hM; subst hM; exact hND'
  obtain ⟨y, hy, _⟩ := evalOnnxPad_lift (fun _ _ h => h) (fun _ _ h => h) hFrOut h
  exact ⟨hOut, hNe, hND', y, hy⟩


end Vane.Proofs.E2E
