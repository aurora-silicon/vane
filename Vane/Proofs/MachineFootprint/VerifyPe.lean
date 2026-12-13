module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyPhases
import all Vane.Verify

public section

/-!
# PE Op-Family Footprint Containment (`verifyPeTaskMulti_footprint`)
-/

namespace Vane.Proofs

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp

private theorem ebind {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h

private theorem ebind_ {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a h

private theorem eite_ {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k h

private theorem eiteProp_ {α : Type} {p : Prop} [Decidable p] {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if p then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; cases h
  · simp only [hp, ↓reduceIte] at h; exact k h

private theorem eite_branch {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (h : (if c = true then t else e) = .ok r) (ht : t = .ok r → P) (he : e = .ok r → P) : P := by
  cases c with | true => exact ht h | false => exact he h

private theorem eiteT {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (hc : c = true) (h : (if c = true then t else e) = .ok r) (k : t = .ok r → P) : P := by
  rw [hc] at h; exact k h

private theorem eiteF {α : Type} {c : Bool} {t e : Except String α} {r : α} {P : Prop}
    (hc : c = false) (h : (if c = true then t else e) = .ok r) (k : e = .ok r → P) : P := by
  rw [hc] at h; exact k h

private theorem ebind5_ {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {f : α1 → α2 → α3 → α4 → α5 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => f a1 a2 a3 a4 a5) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5, m5 a1 a2 a3 a4 = .ok a5 → f a1 a2 a3 a4 a5 = .ok r → P) : P :=
  ebind_ h fun a1 h => ebind_ h fun a2 h => ebind_ h fun a3 h => ebind_ h fun a4 h => ebind h fun a5 h5 hf => k a1 a2 a3 a4 a5 h5 hf

private theorem ebind6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 h => ebind h fun a5 h5 h => ebind h fun a6 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf

private theorem srcDims_eq_of_bcast {bcastWord : UInt32} {pfx : String}
    {c h w c' h' w' : Nat} {bC bH bW : UInt32}
    (hD : srcDims bcastWord pfx c h w = .ok (c', h', w'))
    (hC : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "C") = .ok bC)
    (hH : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "H") = .ok bH)
    (hW : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "W") = .ok bW) :
    c' = (if bC == 1 then 1 else c) ∧
    h' = (if bH == 1 then 1 else h) ∧
    w' = (if bW == 1 then 1 else w) := by
  unfold srcDims at hD
  refine ebind hD fun fc hFc h => ebind h fun fh hFh h => ebind h fun fw hFw hPure => ?_
  rw [hC] at hFc; cases hFc; rw [hH] at hFh; cases hFh; rw [hW] at hFw; cases hFw
  cases hPure; exact ⟨rfl, rfl, rfl⟩

private theorem pe_l2_bcast_guard_skip
    {c1 : Bool} {p2 : Prop} [Decidable p2] {c3 : Bool} {e2 e3 : String}
    {k : Unit → Except String VerifiedTaskFootprint} {fp : VerifiedTaskFootprint}
    (h : (if c1 = true then do
            if p2 then throw e2
            if c3 = true then throw e3
            k ()
          else k ()) = .ok fp) :
    k () = .ok fp := by
  cases c1 with
  | false => exact h
  | true =>
    simp only [↓reduceIte] at h
    exact eiteProp_ h fun h => eite_ h id

private theorem verifyPeTaskMulti_footprint_twoSrc
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hTwoOp : decodeTwoSrcOp info task.writes = .ok op)
    (hModeTwo : ∃ wPc, task.writes.find? (fun w => w.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peCommonTwoSrcValue) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPeTaskMulti at hVer
  refine ebind5_ hVer fun _ _ _ _ dims hDimsV h => eite_ h fun h => eite_ h fun h =>
    ebind h fun peCtrl hPeCtrl h => eite_ h fun h => eite_ h fun h => eite_ h fun h => ?_
  rcases peCtrl with ⟨peMode, k, m⟩
  rcases vDecodePeCtrl_ok hPeCtrl with ⟨wPc, wPt, kU, hfPc, hPeMode, hfPt, hKU, hKEq⟩
  rcases hModeTwo with ⟨wPc', hfPc', hPM'⟩
  rw [hfPc] at hfPc'; cases hfPc'; rw [hPeMode] at hPM'; cases hPM'
  have hTwo : (peCommonTwoSrcValue == peCommonTwoSrcValue) = true := beq_self_eq_true _
  refine ebind h fun wSrc1Cfg hS1CfgW h => ebind h fun src1Cfg hS1Cfg h => ?_
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at h
  refine eiteT hTwo h fun h => ebind h fun wSrc2Cfg hS2CfgW h => ebind h fun s2Opt hS2Opt h => ?_
  rcases ex_map_ok hS2Opt with ⟨s2Cfg, hS2Cfg, rfl⟩
  dsimp -zeta only [jpS2Cfg] at h
  refine ebind h fun wResCfg hResCfgW h => ebind h fun resPort hResCfg h => ?_
  extract_lets -underBinder +onlyGivenNames jpBcast at h
  refine eiteT hTwo h fun h =>
    ebind6 h fun b1W b1H b1C b2W b2H b2C hB1W hB1H hB1C hB2W hB2H hB2C h =>
    eite_ h fun h => eite_ h fun h => ?_
  dsimp -zeta only at h
  extract_lets -underBinder +onlyGivenNames c1v h1v w1v c2v h2v w2v jpBc1 at h
  have h := pe_l2_bcast_guard_skip (k := jpBc1) h
  dsimp -zeta only [jpBc1] at h
  extract_lets -underBinder +onlyGivenNames jpBc2 at h
  have h := pe_l2_bcast_guard_skip (k := jpBc2) h
  dsimp -zeta only [jpBc2] at h
  refine ebind h fun _ hP h => ?_; cases hP
  dsimp -zeta only [jpBcast, c1v, h1v, w1v, c2v, h2v, w2v] at h
  refine ebind h fun src1DmaTgt? hS1Tgt h => ebind h fun src2DmaTgt? hS2Tgt h =>
    ebind h fun resDmaTgt? hResTgt h => ?_
  extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at h
  have hVer5 : jpS7 () = .ok fp :=
    eiteT hTwo h fun h => by
      cases hOp : peOpW with
      | some _ => rw [hOp] at h; exact eite_ h fun h => eite_ h id
      | none => rw [hOp] at h; cases h
  dsimp -zeta only [jpS7] at hVer5
  refine ebind hVer5 fun src1L2Acc hL2S1 h => ebind h fun src2L2Acc hL2S2 h => eite_ h fun h =>
    ebind h fun resL2Acc hL2Res h => ebind_ h fun _ h =>
    ebind6 h fun d1s d2s d3 _ _ _ hD1 hD2 hD3 _ _ _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  have hL2Eq : fp.l2Accesses = (#[src1L2Acc].push src2L2Acc).push resL2Acc := congrArg VerifiedTaskFootprint.l2Accesses hFp
  have hDEq : fp.dramAccesses = d3 := congrArg VerifiedTaskFootprint.dramAccesses hFp
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  have hfS2Cfg := myRequireDecodedWrite_ok hS2CfgW
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  rcases vDecodeSrcPortCfg_ok hS1Cfg with ⟨m1V, hm1V, hS1IsL2⟩
  rcases vDecodeSrcPortCfg_ok hS2Cfg with ⟨m2V, hm2V, hS2IsL2⟩
  rcases vDecodeResPortCfg_ok hResCfg with ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩
  rcases decodeTwoSrcOp_extract hTwoOp with
    ⟨_, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
      hDims, hTh, hBcast, hD1Op, hD2Op, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, hOp⟩
  rcases decodeDims_pos hDims with ⟨hc0, hh0, _⟩
  rcases srcDims_cases hD1Op with ⟨hc1c, hh1c, _⟩
  rcases srcDims_cases hD2Op with ⟨hc2c, hh2c, _⟩
  have hc1p : 0 < c1 := hc1c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hc0)
  have hh1p : 0 < h1 := hh1c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hh0)
  have hc2p : 0 < c2 := hc2c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hc0)
  have hh2p : 0 < h2 := hh2c.elim (fun h => h ▸ Nat.zero_lt_one) (fun h => h ▸ hh0)
  rcases vDecodeCommonDims_match_dims hDimsV hDims hTh with ⟨rfl, rfl, rfl, rfl⟩
  rcases reg_eq_find hBcast with ⟨wBc, hfBc, rfl⟩
  change decodeFieldChecked peBcastLayout (match task.writes.find? (fun w => w.byteAddr == regPeBcast) with | some wb => wb.value | none => 0) _ = _ at hB1W hB1H hB1C hB2W hB2H hB2C
  rw [hfBc] at hB1W hB1H hB1C hB2W hB2H hB2C
  rcases srcDims_eq_of_bcast hD1Op hB1C hB1H hB1W with ⟨rfl, rfl, rfl⟩
  rcases srcDims_eq_of_bcast hD2Op hB2C hB2H hB2W with ⟨rfl, rfl, rfl⟩
  rcases decodeSrcMemPort_extract hSrc1 with ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  rcases decodeSrcMemPort_extract hSrc2 with ⟨cfgW2', m2', hfC2', hm2', hS2L2Ex, hS2DmaEx⟩
  rw [hfS2Cfg] at hfC2'; cases hfC2'; rw [hm2V] at hm2'; cases hm2'
  rcases decodeResMemPort_extract hDst with ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  rcases vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1Tgt (fun hne => (hS1DmaEx hne).2.2.2) with ⟨hS1TgtL2, hS1TgtDma⟩
  rcases vResolveDmaPort_match (isOutput := false) hS2IsL2 hS2Tgt (fun hne => (hS2DmaEx hne).2.2.2) with ⟨hS2TgtL2, hS2TgtDma⟩
  rcases vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgt (fun hne => (hResDmaEx hne).2.2.2) with ⟨hResTgtL2, hResTgtDma⟩
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeSrcStage_props hSS1).1
    (fun wB wR r hfB hfR hr => by
      rcases decodeSrcStage_some_extract (hSS1.trans (congrArg Except.ok hr)) with ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
  have hL2_2 := vVerifySrcL2Port_mem_cov (hOk := hL2S2) (opT := .s2 t) hS2IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS2L2Ex (fun hne => (hS2DmaEx hne).2.1) (decodeSrcStage_props hSS2).1
    (fun wB wR r hfB hfR hr => by
      rcases decodeSrcStage_some_extract (hSS2.trans (congrArg Except.ok hr)) with ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
  have hL2_3 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => hKEq ▸ decodeResStage_l2_pe_dir_bounds hfResCfg hDirU hfB hfPt hKU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have hD1Cov := (vAppendSrcDma3D_ok false (t := t)
    (c := if b1C == 1 then 1 else dims.cin) (h := if b1H == 1 then 1 else dims.hin) (w := if b1W == 1 then 1 else dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma (fun h => (hS1DmaEx h).2.2.1)
    (decodeSrcMemPort_props hSrc1).1 hc1p hh1p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1).2
  rcases vAppendSrcDma3D_ok true (t := t)
    (c := if b2C == 1 then 1 else dims.cin) (h := if b2H == 1 then 1 else dims.hin) (w := if b2W == 1 then 1 else dims.win)
    hS2IsL2 (fun h => (hS2L2Ex h).1) hS2TgtL2 hS2TgtDma (fun h => (hS2DmaEx h).2.2.1)
    (decodeSrcMemPort_props hSrc2).1 hc2p hh2p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD2 with ⟨hD12, hD2Cov⟩
  rcases vAppendResDma3D_ok (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma (fun h => (hResDmaEx h).2.2.1)
    (decodeResMemPort_props hDst).1 hc0 hh0 hD3 with ⟨hD23, hD3Cov⟩
  have ha1 : src1L2Acc ∈ fp.l2Accesses.toList := hL2Eq ▸ mem_toList_push_left (mem_toList_push_left (List.Mem.head _))
  have ha2 : src2L2Acc ∈ fp.l2Accesses.toList := hL2Eq ▸ mem_toList_push_left (mem_toList_push_right _ _)
  have ha3 : resL2Acc ∈ fp.l2Accesses.toList := hL2Eq ▸ mem_toList_push_right _ _
  rw [hOp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; rcases hL2_1.1 hEq with ⟨ht, hlo, hhi⟩; exact ⟨src1L2Acc, ha1, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; rcases hD1Cov hNe with ⟨a, ha, hop, hres, hw, hlo, hhi⟩; exact ⟨a, hDEq ▸ hD23 _ (hD12 _ ha), hop, hres, hw, hlo, hhi⟩
  · intro r hr; rcases hL2_1.2 r hr with ⟨ht, hw, hlo, hhi⟩; exact ⟨src1L2Acc, ha1, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; rcases hL2_2.1 hEq with ⟨ht, hlo, hhi⟩; exact ⟨src2L2Acc, ha2, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; rcases hD2Cov hNe with ⟨a, ha, hop, hres, hw, hlo, hhi⟩; exact ⟨a, hDEq ▸ hD23 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; rcases hL2_2.2 r hr with ⟨ht, hw, hlo, hhi⟩; exact ⟨src2L2Acc, ha2, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; rcases hL2_3.1 hEq with ⟨ht, hw, hlo, hhi⟩; exact ⟨resL2Acc, ha3, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; rcases hD3Cov hNe with ⟨a, ha, hop, hres, hw, hlo, hhi⟩; exact ⟨a, hDEq ▸ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; rcases hL2_3.2 r hr with ⟨ht, hw, hlo, hhi⟩; exact ⟨resL2Acc, ha3, ht, Or.inr hw, hlo, hhi⟩

private theorem verifyPeTaskMulti_footprint_oneSrc
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known false fFn = .ok op)
    (hModeNotTwo : ∃ wPc peMode, task.writes.find? (fun w => w.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peMode ∧
      (peMode == peCommonTwoSrcValue) = false) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPeTaskMulti at hVer
  refine ebind5_ hVer fun _ _ _ _ dims hDimsV h => eite_ h fun h => eite_ h fun h =>
    ebind h fun peCtrl hPeCtrl h => eite_ h fun h => eite_ h fun h => eite_ h fun h => ?_
  rcases peCtrl with ⟨peMode, k, m⟩
  rcases vDecodePeCtrl_ok hPeCtrl with ⟨wPc, wPt, kU, hfPc, hPeMode, hfPt, hKU, hKEq⟩
  rcases hModeNotTwo with ⟨wPc', pm', hfPc', hPM', hTwo⟩
  rw [hfPc] at hfPc'; cases hfPc'; rw [hPeMode] at hPM'; cases hPM'
  refine ebind h fun wSrc1Cfg hS1CfgW h => ebind h fun src1Cfg hS1Cfg h => ?_
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at h
  refine eiteF hTwo h fun h => ebind_ h fun _ h => ebind h fun _ hP h => ?_; cases hP
  dsimp -zeta only [jpS2Cfg] at h
  refine ebind h fun wResCfg hResCfgW h => ebind h fun resPort hResCfg h => ?_
  extract_lets -underBinder +onlyGivenNames jpBcast at h
  refine eiteF hTwo h fun h => ?_
  extract_lets -underBinder +onlyGivenNames jpBcOpt at h
  have h : jpBcOpt () = .ok fp := by
    cases hwb : findDecodedWrite task.writes regPeBcast with
    | none => rw [hwb] at h; exact h
    | some _ => rw [hwb] at h; exact eite_ h id
  dsimp -zeta only [jpBcOpt] at h
  refine ebind_ h fun _ h => ebind h fun _ hP h => ?_; cases hP
  dsimp -zeta only [jpBcast] at h
  refine ebind h fun src1DmaTgt? hS1Tgt h => ebind_ h fun _ h => ebind h fun resDmaTgt? hResTgt h => ?_
  extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at h
  have hVer4 : jpS7 () = .ok fp :=
    eiteF hTwo h fun h => by
      cases hOp : peOpW with
      | some _ => rw [hOp] at h; exact eite_ h fun h => eite_ h id
      | none => rw [hOp] at h; exact eite_ h id
  dsimp -zeta only [jpS7] at hVer4
  refine ebind hVer4 fun src1L2Acc hL2S1 h => eite_ h fun h =>
    ebind h fun resL2Acc hL2Res h => ebind_ h fun _ h =>
    ebind6 h fun d1s d1s' d2 _ _ _ hD1 hD2P hD2 _ _ _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  have hD1Eq : d1s' = d1s := (Except.ok.inj hD2P).symm
  rw [hD1Eq] at hD2
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  rcases vDecodeSrcPortCfg_ok hS1Cfg with ⟨m1V, hm1V, hS1IsL2⟩
  rcases vDecodeResPortCfg_ok hResCfg with ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩
  rcases decodeOneSrcOp_extract hOne with
    ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, hOp⟩
  rcases decodeDims_pos hDims with ⟨hc0, hh0, _⟩
  rcases vDecodeCommonDims_match_dims hDimsV hDims hTh with ⟨rfl, rfl, rfl, rfl⟩
  rcases decodeSrcMemPort_extract hSrc with ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  rcases decodeResMemPort_extract hDst with ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  rcases vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1Tgt (fun hne => (hS1DmaEx hne).2.2.2) with ⟨hS1TgtL2, hS1TgtDma⟩
  rcases vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgt (fun hne => (hResDmaEx hne).2.2.2) with ⟨hResTgtL2, hResTgtDma⟩
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodeSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => by
      rcases decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr)) with ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩
      rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
      exact ⟨hLo, by rw [hHi]; exact Nat.le_refl _⟩)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => hKEq ▸ decodeResStage_l2_pe_dir_bounds hfResCfg hDirU hfB hfPt hKU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have hD1Cov := (vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma (fun h => (hS1DmaEx h).2.2.1)
    (decodeSrcMemPort_props hSrc).1 hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hD1).2
  rcases vAppendResDma3D_ok (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma (fun h => (hResDmaEx h).2.2.1)
    (decodeResMemPort_props hDst).1 hc0 hh0 hD2 with ⟨hD12, hD2Cov⟩
  rw [hOp]
  exact pair_l2_dram_footprint_mk (congrArg VerifiedTaskFootprint.l2Accesses hFp)
    (congrArg VerifiedTaskFootprint.dramAccesses hFp) hD12 hL2_1 hL2_2 hD1Cov hD2Cov

theorem verifyPeTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hPe : (do
      let mode ← decodeFieldChecked peCommonLayout (← reg task.writes regPeCommon "peCommon") "mode"
      if mode == peCommonTwoSrcValue then
        decodeTwoSrcOp info task.writes
      else if mode != peCommonOneSrcValue then
        unsupported s!"PE mode {toHex mode.toNat}"
      else
        match task.writes.find? (fun (w : DecodedWrite) => w.byteAddr == regPeOp) with
        | none =>
          let inScale ← chainConst (α := F16Exact) task.writes regPeInScale "peInScale"
          let bias    ← chainConst (α := F16Exact) task.writes regPeBias "peBias"
          let scale   ← chainConst (α := F16Exact) task.writes regPeScale "peScale"
          if inScale.isNone && bias.isNone && scale.isNone then
            .error "PE chain task without a constant"
          decodeOneSrcOp info task.writes chainRegs false (peF16Chain inScale bias scale)
        | some w =>
          if w.value == peOpAbsValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .abs)
          else if w.value == peOpSquareValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .square)
          else unsupported s!"peOp {toHex w.value.toNat}") = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  refine ebind hPe fun pcV hPcReg h => ebind h fun peMode hPeMode hPe => ?_
  rcases reg_eq_find hPcReg with ⟨wPc, hfPc, rfl⟩
  cases hTwo : (peMode == peCommonTwoSrcValue) with
  | true =>
    simp only [hTwo, ↓reduceIte] at hPe
    cases beq_iff_eq.mp hTwo
    exact verifyPeTaskMulti_footprint_twoSrc hVer hPe ⟨wPc, hfPc, hPeMode⟩
  | false =>
    simp only [hTwo, Bool.false_eq_true, ↓reduceIte] at hPe
    have hOneSrc : ∃ known f, decodeOneSrcOp info task.writes known false f = .ok op :=
      eite_branch hPe (fun h => by cases h) fun hPe => by
        cases hpo : task.writes.find? (fun w => w.byteAddr == regPeOp) with
        | none =>
          rw [hpo] at hPe
          exact ebind_ hPe fun inS h => ebind_ h fun bi h => ebind_ h fun sc h =>
            eite_ h fun h => ⟨chainRegs, peF16Chain inS bi sc, h⟩
        | some w =>
          rw [hpo] at hPe
          exact eite_branch hPe (fun h => ⟨knownRegs, peF16Unary .abs, h⟩)
            (fun h => eite_branch h (fun h => ⟨knownRegs, peF16Unary .square, h⟩) (fun h => by cases h))
    rcases hOneSrc with ⟨known, fFn, hOne⟩
    exact verifyPeTaskMulti_footprint_oneSrc hVer hOne ⟨wPc, peMode, hfPc, hPeMode, hTwo⟩

end Vane.Proofs
