module

import Vane.Proofs.ProofHelpers
public import Vane.Proofs.CoreToHwx.Common.Fp16Lift
public import Vane.Proofs.CoreToHwx.Common.DagInvariants
import Vane.Proofs.CoreToHwx.MatmulView.ReshapeTranspose

public section

/-!
# Shared CoreIR → `DagAneNode` Invariants & Helpers (`Vane.Proofs.CoreToHwx.Common`)

Alias environment invariant, extensionality & op-validity helpers. FP16 lift lemmas and the `MultiCoreDagDesc` evaluation invariant live in the `Common.Fp16Lift` and `Common.DagInvariants` submodules, publicly re-exported above.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Alias Environment Invariant, Extensionality & Op-Validity Helpers
-- ============================================================================

/-- Invariant on `CoreAliasEnv` threaded through `extractCoreDagNodes`:
    every aliased key is bound in `sEnv`, and for every `v` bound in `sEnv` with physical
    `TensorDims` `d`, `resolveAlias aEnv v` is bound in `sEnv` with the SAME physical `d`
    and pixel-for-pixel identical `Tensor UInt16 d` in `cEnv` (allowing cross-rank no-op
    reshapes such as `[1, C] ↔ [1, C, 1, 1]` and `[H, M, K] ↔ [1, H*M, 1, K]`). -/
@[expose] def CoreAliasEnvValid (sEnv : CoreShapeEnv) (aEnv : CoreAliasEnv)
    (cEnv : Env UInt16) : Prop :=
  (∀ p ∈ aEnv, (lookupLogicalShape sEnv p.1).isSome = true) ∧
  ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
    ∃ rLogSh, lookupLogicalShape sEnv (resolveAlias aEnv v) = some (rLogSh, d) ∧
      ∀ (txVal : TensorVal UInt16) (hx : logicalToDims? txVal.shape = some d),
        cEnv v = some txVal →
        ∃ (rxVal : TensorVal UInt16) (hrx : logicalToDims? rxVal.shape = some d),
          cEnv (resolveAlias aEnv v) = some rxVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            tensorValToTensorLogical d rxVal hrx ch r col =
              tensorValToTensorLogical d txVal hx ch r col

theorem coreAliasEnvValid_nil (sEnv : CoreShapeEnv) (cEnv : Env UInt16) :
    CoreAliasEnvValid sEnv [] cEnv :=
  ⟨fun _ h => (by cases h), fun _ logSh _ hl => ⟨logSh, hl, fun txVal hx hEnv => ⟨txVal, hx, hEnv, fun _ _ _ => rfl⟩⟩⟩

theorem resolveAlias_fresh {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv} {outId : ValueId}
    (hKeys : ∀ p ∈ aEnv, (lookupLogicalShape sEnv p.1).isSome = true)
    (hFresh : lookupLogicalShape sEnv outId = none) :
    resolveAlias aEnv outId = outId := by
  induction aEnv with
  | nil => rfl
  | cons p _ ih =>
    dsimp only [resolveAlias]
    cases heq : (p.1 == outId) with
    | true =>
      have hs := hKeys p (List.mem_cons_self ..)
      rw [beq_iff_eq.mp heq, hFresh] at hs; cases hs
    | false => exact ih (fun q hq => hKeys q (List.mem_cons_of_mem _ hq))

private theorem alias_keys_lift {sEnv sEnv' : CoreShapeEnv} {p : ValueId × ValueId}
    (hs : (lookupLogicalShape sEnv p.1).isSome = true)
    (hPresShape : ∀ w l d, lookupLogicalShape sEnv w = some (l, d) → lookupLogicalShape sEnv' w = some (l, d)) :
    (lookupLogicalShape sEnv' p.1).isSome = true := by
  cases hl : lookupLogicalShape sEnv p.1 with
  | none => rw [hl] at hs; cases hs
  | some entry => rw [hPresShape p.1 entry.1 entry.2 hl]; rfl

private theorem alias_lift_existing {sEnv sEnv' : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv cEnv' : Env UInt16} {v : ValueId} {logSh : List Nat} {d : TensorDims}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hlv : lookupLogicalShape sEnv v = some (logSh, d))
    (hPresS : ∀ w l d', lookupLogicalShape sEnv w = some (l, d') → cEnv' w = cEnv w)
    (hPresShape : ∀ w l d', lookupLogicalShape sEnv w = some (l, d') → lookupLogicalShape sEnv' w = some (l, d')) :
    ∃ rLogSh, lookupLogicalShape sEnv' (resolveAlias aEnv v) = some (rLogSh, d) ∧
      ∀ (txVal : TensorVal UInt16) (hx : logicalToDims? txVal.shape = some d),
        cEnv' v = some txVal →
        ∃ (rxVal : TensorVal UInt16) (hrx : logicalToDims? rxVal.shape = some d),
          cEnv' (resolveAlias aEnv v) = some rxVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            tensorValToTensorLogical d rxVal hrx ch r col =
              tensorValToTensorLogical d txVal hx ch r col := by
  obtain ⟨rLogSh, hRSh, hREnv⟩ := hAlias.2 v logSh d hlv
  refine ⟨rLogSh, hPresShape _ rLogSh d hRSh, fun txVal hx hEnv => ?_⟩
  obtain ⟨rxVal, hrx, hRE, hPix⟩ := hREnv txVal hx ((hPresS v logSh d hlv).symm.trans hEnv)
  exact ⟨rxVal, hrx, (hPresS _ rLogSh d hRSh).trans hRE, hPix⟩

theorem coreAliasEnvValid_const {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {outId : ValueId} {tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) :
    CoreAliasEnvValid sEnv aEnv (Env.set cEnv outId tyVal) :=
  ⟨hAlias.1, fun _ _ _ hlv => alias_lift_existing hAlias hlv hPresS (fun _ _ _ h => h)⟩

theorem coreAliasEnvValid_step {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {outId : ValueId} {outLog : List Nat} {outDims : TensorDims} {tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hFresh : lookupLogicalShape sEnv outId = none)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) :
    CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) := by
  refine ⟨fun p hp => alias_keys_lift (hAlias.1 p hp) hPresShape, fun v logSh d hlv => ?_⟩
  dsimp only [lookupLogicalShape] at hlv
  cases heq : (outId == v) with
  | true =>
    rw [heq] at hlv; cases hlv
    rw [← beq_iff_eq.mp heq, resolveAlias_fresh hAlias.1 hFresh]
    exact ⟨outLog, by dsimp only [lookupLogicalShape]; rw [beq_self_eq_true]; rfl,
      fun txVal hx hEnv => ⟨txVal, hx, hEnv, fun _ _ _ => rfl⟩⟩
  | false =>
    rw [heq] at hlv
    exact alias_lift_existing hAlias hlv hPresS hPresShape

theorem coreAliasEnvValid_alias {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {inId outId : ValueId} {inLog outLog : List Nat} {outDims : TensorDims}
    {txVal tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hInSh : lookupLogicalShape sEnv inId = some (inLog, outDims))
    (hInEnv : cEnv inId = some txVal)
    (hInLog : logicalToDims? txVal.shape = some outDims)
    (hOutLog : logicalToDims? tyVal.shape = some outDims)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal hOutLog ch r col =
        tensorValToTensorLogical outDims txVal hInLog ch r col)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) :
    CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv)
      (Env.set cEnv outId tyVal) := by
  refine ⟨fun p hp => (List.mem_cons.mp hp).elim
      (fun e => by rw [e]; dsimp only [lookupLogicalShape]; rw [beq_self_eq_true]; rfl)
      (fun hp' => alias_keys_lift (hAlias.1 p hp') hPresShape), fun v logSh d hlv => ?_⟩
  dsimp only [lookupLogicalShape] at hlv
  cases heq : (outId == v) with
  | true =>
    rw [heq] at hlv; cases hlv
    rw [← beq_iff_eq.mp heq]
    simp only [resolveAlias, beq_self_eq_true, ↓reduceIte]
    obtain ⟨rLogSh, hRInSh, hRInEnv⟩ := hAlias.2 inId inLog outDims hInSh
    refine ⟨rLogSh, hPresShape _ rLogSh outDims hRInSh, fun _ _ hEnv' => ?_⟩
    dsimp only [Env.set] at hEnv'; rw [beq_self_eq_true] at hEnv'; cases hEnv'
    obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hRInEnv txVal hInLog hInEnv
    exact ⟨rxVal, hrx, (hPresS _ rLogSh outDims hRInSh).trans hRE, fun ch r col =>
      (hRPix ch r col).trans (hPix ch r col).symm⟩
  | false =>
    rw [heq] at hlv
    simp only [resolveAlias, heq, Bool.false_eq_true, ↓reduceIte]
    exact alias_lift_existing hAlias hlv hPresS hPresShape

theorem tensorVal_eq_of_4d_pixel_eq {d : TensorDims} {t1 t2 : TensorVal UInt16}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (h1 : t1.shape = [1, d.c, d.h, d.w])
    (h2 : t2.shape = [1, d.c, d.h, d.w])
    (hPix : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      tensorValToTensor d t1 h1 ch r col = tensorValToTensor d t2 h2 ch r col) :
    t1 = t2 := by
  cases t1; cases t2; dsimp only at h1 h2 hPix; subst h1
  have hsh : _ = [1, d.c, d.h, d.w] := h2; subst hsh
  congr 1; funext idx
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hPos.2.1 hPos.2.2
  have hIdxLt : idx.val < d.c * (d.h * d.w) := Nat.lt_of_lt_of_eq idx.isLt (shapeProd_dimsToShape4D d)
  let ch : Fin d.c := ⟨idx.val / (d.h * d.w), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let r : Fin d.h := ⟨(idx.val % (d.h * d.w)) / d.w,
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hHwPos) (Nat.mul_comm d.h d.w))⟩
  let col : Fin d.w := ⟨(idx.val % (d.h * d.w)) % d.w, Nat.mod_lt _ hPos.2.2⟩
  have hP := hPix ch r col
  dsimp only [tensorValToTensor] at hP
  rwa [show (⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt d ch r col⟩ : Fin (shapeProd [1, d.c, d.h, d.w])) = idx
    from Fin.ext (flatIdx4D_recomb d hPos hIdxLt)] at hP

theorem coreConcatInputs_resolveAlias {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} (hAlias : CoreAliasEnvValid sEnv aEnv cEnv) :
    ∀ {vs : List ValueId} {entries : List (List Nat × TensorDims)} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      lookupLogicalShapeList sEnv vs = some entries →
      CoreConcatInputs cEnv vs (entries.map Prod.snd) ts →
      CoreConcatInputs cEnv (vs.map (resolveAlias aEnv)) (entries.map Prod.snd) ts ∧
      (∀ v ∈ vs.map (resolveAlias aEnv), (lookupLogicalShape sEnv v).isSome = true) := by
  intro vs; induction vs with
  | nil =>
    intro _ ts hLu hCci; cases hLu
    cases ts with | cons _ _ => exact False.elim hCci | nil => exact ⟨trivial, fun _ h => by cases h⟩
  | cons v vs ih =>
    intro _ ts hLu hCci; dsimp only [lookupLogicalShapeList] at hLu
    cases hv : lookupLogicalShape sEnv v with | none => rw [hv] at hLu; cases hLu | some entry =>
    cases hr : lookupLogicalShapeList sEnv vs with | none => rw [hv, hr] at hLu; cases hLu | some _ =>
    rw [hv, hr] at hLu; cases hLu; rcases entry with ⟨logSh, d⟩
    cases ts with | nil => exact False.elim hCci | cons elem tsRest =>
    rcases elem with ⟨d', t⟩
    rcases hCci with ⟨rfl, ⟨tVal, hsh, hEnv, hEq⟩, hRest⟩
    obtain ⟨_, hRSh, hREnv⟩ := hAlias.2 v logSh d' hv
    obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hREnv tVal hsh hEnv
    obtain ⟨hCciRest, hMemRest⟩ := ih hr hRest
    refine ⟨⟨rfl, ⟨rxVal, hrx, hRE, fun ch r col => (hEq ch r col).trans (hRPix ch r col).symm⟩, hCciRest⟩,
      fun w hw => (List.mem_cons.mp hw).elim (fun e => by rw [e, hRSh]; rfl) (hMemRest w)⟩

private theorem floatToFiniteNormF16?_valid {v : Float} {lbl : String} {h : UInt16}
    (heq : floatToFiniteNormF16? v lbl = some h) : isFiniteNormF16 h = true := by
  unfold floatToFiniteNormF16? at heq
  cases hf : floatToFiniteF16? v lbl with
  | error _ => rw [hf] at heq; cases heq
  | ok _ => rw [hf] at heq; have ⟨hfn, hw⟩ := option_ite_some_none heq; cases hw; exact hfn

private theorem extractNeActOp_map_valid {v : Float} {lbl : String} {ctor : UInt16 → NeActOpDesc} {op : NeActOpDesc}
    (h : (floatToFiniteNormF16? v lbl).map ctor = some op) (hCtor : ∀ x, isFiniteNormF16 x = true → (ctor x).Valid) : op.Valid := by
  cases hf : floatToFiniteNormF16? v lbl with
  | none => rw [hf] at h; cases h
  | some x => rw [hf] at h; cases h; exact hCtor x (floatToFiniteNormF16?_valid hf)

private theorem extractNeActOp_lut_valid {lspec : LutSpec} {op : NeActOpDesc}
    (h : (match buildLutTable lspec with
          | .error _ => none
          | .ok lp => if !isFiniteNormF16 lp.preScaleBits then none
            else if !(match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) then none
            else match decodeLutBytes lp.bytes 0 with | .error _ => none | .ok tbl => some (.generalLut tbl lp.preScaleBits lp.inputShiftBits)) = some op) :
    op.Valid := by
  cases hb : buildLutTable lspec with | error _ => rw [hb] at h; cases h | ok lp =>
  rw [hb] at h; have ⟨hps, h⟩ := option_ite_none_some h; have ⟨hsh, h⟩ := option_ite_none_some h
  have hshTrue : (match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) = true := Bool.not_eq_eq_eq_not.mp hsh
  cases hd : decodeLutBytes lp.bytes 0 with | error _ => rw [hd] at h; cases h | ok _ =>
  rw [hd] at h; cases h; refine ⟨Bool.not_eq_eq_eq_not.mp hps, ?_⟩
  cases hs : lp.inputShiftBits with | none => trivial | some _ => rw [hs] at hshTrue; exact hshTrue

theorem extractNeActOp?_valid {spec : NeActSpec} {op : NeActOpDesc}
    (h : extractNeActOp? spec = some op) : op.Valid := by
  cases spec with
  | copy | relu => cases h; trivial
  | lut lspec =>
    cases lspec with
    | relu6 | abs | sign => cases h; trivial
    | clip lo hi =>
      dsimp only [extractNeActOp?] at h; have ⟨_, h⟩ := option_ite_none_some h
      cases hlo : floatToFiniteNormF16? lo "clip.lo" with | none => rw [hlo] at h; cases h | some _ =>
      rw [hlo] at h; cases hhi : floatToFiniteNormF16? hi "clip.hi" with | none => rw [hhi] at h; cases h | some _ =>
      rw [hhi] at h; have ⟨hle, hop⟩ := option_ite_some_none h; cases hop
      exact ⟨floatToFiniteNormF16?_valid hlo, floatToFiniteNormF16?_valid hhi, of_decide_eq_true hle⟩
    | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ => exact extractNeActOp_map_valid h (fun _ hx => hx)
    | _ => exact extractNeActOp_lut_valid h

theorem extractConvAct?_valid {act : Vane.Conv.ConvActivation} {desc : ConvActDesc}
    (h : extractConvAct? act = some desc) : desc.Valid := by
  cases act with
  | none | relu => cases h; trivial
  | lut lspec =>
    dsimp only [extractConvAct?] at h
    cases ho : extractNeActOp? (.lut lspec) with | none => rw [ho] at h; cases h | some op =>
    rw [ho] at h; cases op with | copy | relu => cases h | _ => cases h; exact ⟨extractNeActOp?_valid ho, (fun hc => nomatch hc), (fun hc => nomatch hc)⟩

theorem coreUnaryToDagOp?_valid {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    (h : coreUnaryToDagOp? uop = some dagOp) : dagOp.Valid := by
  cases uop with
  | log | softplus => cases h
  | scalarDiv c =>
    dsimp only [coreUnaryToDagOp?] at h
    cases hd : PeOp.scalarDiv c with | error _ => rw [hd] at h; cases h | ok pop =>
    rw [hd] at h; cases pop with
    | chain inS bi sc => cases inS with | some _ => cases h | none => cases bi with | some _ => cases h | none => cases sc with | none => cases h | some _ => cases h; rfl
    | _ => cases h
  | _ => cases h; first | trivial | rfl


end Vane.Proofs
