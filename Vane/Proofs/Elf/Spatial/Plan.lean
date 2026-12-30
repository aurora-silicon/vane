module

public import Vane.Proofs.Elf.Core.Layout
public import Vane.Elf.SpatialServerEmit
import all Vane.Elf.SpatialServerEmit
import all Vane.Hwx
import all Vane.Proofs.Elf.Core.Layout
import all Vane.Proofs.Elf.Core.Plan

public section

/-!
# Spatially Tiled `VaneServer` Auxiliary Planning & `.rodata` Entry Specs (`Vane.Proofs.Elf.SpatialServerPlan`)

Proves byte-serialization and extraction invariants for the structural recursion helpers in
`Vane.Elf.SpatialServerEmit`:
- `progBufTableEntryBytes`, `baBytes_emitSpatialProgBufTablesAux`
- `tileStepEntryBytes`, `baBytes_emitSpatialTileTableAux`
- `validateSpatialOutputsAux_spec`
- `SpatialProgValid`, `validateSpatialProgramsAux_spec`
- `SpatialTileStepValid`, `planSpatialTilesAux_spec`
-/

namespace Vane.Proofs.Elf.SpatialServerPlan

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Sections
open Vane.Pe
open Vane.Backend.SpatialTile
open Vane.VerifyTileView
open Vane.VerifiedHwx
open Vane.UnifiedChain
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan

/-- 32-byte `H16Buffer[2]` `.rodata` entry for one spatial tile program slot. -/
def progBufTableEntryBytes (seg1Vaddr tileInBufBssOff tileOutBufBssOff : Nat)
    (sp : SpatialProgSpec) : List (BitVec 8) :=
  if sp.inputFirst then
    u64BytesLE (seg1Vaddr + tileInBufBssOff) ++ u64BytesLE sp.tileInBytes ++
    u64BytesLE (seg1Vaddr + tileOutBufBssOff) ++ u64BytesLE sp.tileOutBytes
  else
    u64BytesLE (seg1Vaddr + tileOutBufBssOff) ++ u64BytesLE sp.tileOutBytes ++
    u64BytesLE (seg1Vaddr + tileInBufBssOff) ++ u64BytesLE sp.tileInBytes

theorem progBufTableEntryBytes_length (seg1Vaddr tileInBufBssOff tileOutBufBssOff : Nat)
    (sp : SpatialProgSpec) :
    (progBufTableEntryBytes seg1Vaddr tileInBufBssOff tileOutBufBssOff sp).length = 32 := by
  unfold progBufTableEntryBytes; split <;> simp [u64BytesLE]

theorem baBytes_emitSpatialProgBufTablesAux (buf : ByteArray)
    (seg1Vaddr tileInBufBssOff tileOutBufBssOff : Nat) (specs : List SpatialProgSpec) :
    baBytes (emitSpatialProgBufTablesAux buf seg1Vaddr tileInBufBssOff tileOutBufBssOff specs) =
      baBytes buf ++ specs.flatMap (progBufTableEntryBytes seg1Vaddr tileInBufBssOff tileOutBufBssOff) := by
  induction specs generalizing buf with
  | nil => simp [emitSpatialProgBufTablesAux]
  | cons sp rest ih =>
    unfold emitSpatialProgBufTablesAux
    rw [ih]
    cases hif : sp.inputFirst
    · simp only [hif, Bool.false_eq_true, ↓reduceIte, progBufTableEntryBytes,
        baBytes_pushU64LE, List.flatMap_cons, List.append_assoc]
    · simp only [hif, ↓reduceIte, progBufTableEntryBytes,
        baBytes_pushU64LE, List.flatMap_cons, List.append_assoc]

/-- 112-byte (14 × `u64`) `TileStepDesc` `.rodata` entry for one tile execution. -/
def tileStepEntryBytes (progBufTablesOff seg1Vaddr : Nat) (st : SpatialTileStepSpec) :
    List (BitVec 8) :=
  u64BytesLE st.programIdx ++
  u64BytesLE (SEG0_VADDR + progBufTablesOff + 32 * st.programIdx) ++
  u64BytesLE st.tileInBytes ++
  u64BytesLE (seg1Vaddr + st.inSrcBssOff) ++
  u64BytesLE st.validInH ++
  u64BytesLE st.validInRowBytes ++
  u64BytesLE st.tileInPlane ++
  u64BytesLE st.tileInRow ++
  u64BytesLE (seg1Vaddr + st.outSrcBssOff) ++
  u64BytesLE (seg1Vaddr + st.outDstBssOff) ++
  u64BytesLE st.outH ++
  u64BytesLE st.outRowBytes ++
  u64BytesLE st.tileOutPlane ++
  u64BytesLE st.tileOutRow

theorem tileStepEntryBytes_length (progBufTablesOff seg1Vaddr : Nat) (st : SpatialTileStepSpec) :
    (tileStepEntryBytes progBufTablesOff seg1Vaddr st).length = 112 := by
  have hu : ∀ x, (u64BytesLE x).length = 8 := fun _ => rfl
  simp only [tileStepEntryBytes, List.length_append, hu]

theorem baBytes_emitSpatialTileTableAux (buf : ByteArray) (progBufTablesOff seg1Vaddr : Nat)
    (steps : List SpatialTileStepSpec) :
    baBytes (emitSpatialTileTableAux buf progBufTablesOff seg1Vaddr steps) =
      baBytes buf ++ steps.flatMap (tileStepEntryBytes progBufTablesOff seg1Vaddr) := by
  induction steps generalizing buf with
  | nil => simp only [List.flatMap_nil, List.append_nil]; rfl
  | cons st rest ih =>
    dsimp only [emitSpatialTileTableAux]
    rw [ih, List.flatMap_cons]
    simp only [baBytes_pushU64LE, tileStepEntryBytes, List.append_assoc]

theorem validateSpatialOutputsAux_spec {fullOutH fullOutW acc res : Nat}
    {outs : List DagAneOutput}
    (h : validateSpatialOutputsAux fullOutH fullOutW outs acc = .ok res) :
    res = acc + (outs.map (fun o => o.dims.c)).sum ∧
    ∀ o ∈ outs, 0 < o.dims.c ∧ o.dims.h = fullOutH ∧ o.dims.w = fullOutW := by
  induction outs generalizing acc with
  | nil =>
    simp only [validateSpatialOutputsAux, Except.ok.injEq] at h
    exact ⟨by simp [h], fun _ hm => by cases hm⟩
  | cons o rest ih =>
    unfold validateSpatialOutputsAux at h
    rcases Layout.except_ite_ok h with ⟨hCond, hRec⟩
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hCond
    have hc : 0 < o.dims.c := by omega
    have hh : o.dims.h = fullOutH := by omega
    have hw : o.dims.w = fullOutW := by omega
    rcases ih hRec with ⟨hSum, hAll⟩
    refine ⟨by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
    intro x hx
    cases hx with
    | head => exact ⟨hc, hh, hw⟩
    | tail _ hm => exact hAll x hm

/-- Per-program invariant extracted from `validateSpatialProgramsAux`. -/
def SpatialProgValid (target : TaskStream.Target) (fullInC totalOutC : Nat)
    (p : CompiledTileProgram) (vh : VerifiedHwx) (sp : SpatialProgSpec) : Prop :=
  vh.info.target = target ∧
  0 < vh.hwx.size ∧ vh.hwx.size ≤ maxFileSize ∧
  0 < p.inH ∧ 0 < p.inW ∧ 0 < p.outH ∧ 0 < p.outW ∧
  vh.info.surfaces.size = 2 ∧
  SectionBytesValid vh.sections.generic ∧
  SectionBytesValid vh.sections.operation ∧
  SectionBytesValid vh.sections.procedure ∧
  SectionBytesValid vh.sections.textProperties ∧
  sp.inH = p.inH ∧ sp.inW = p.inW ∧ sp.outH = p.outH ∧ sp.outW = p.outW ∧
  sp.tileInBytes = surfSpan { c := fullInC, h := p.inH, w := p.inW } ∧
  sp.tileOutBytes = surfSpan { c := totalOutC, h := p.outH, w := p.outW } ∧
  0 < sp.tileInBytes ∧ sp.tileInBytes % 64 = 0 ∧ sp.tileInBytes ≤ MAX_RW_BYTES ∧
  0 < sp.tileOutBytes ∧ sp.tileOutBytes % 64 = 0 ∧ sp.tileOutBytes ≤ MAX_RW_BYTES ∧
  ∃ s0 s1,
    vh.info.surfaces[0]? = some s0 ∧ vh.info.surfaces[1]? = some s1 ∧
    ((sp.inputFirst = true ∧ s0.direction = .input ∧ s1.direction = .output ∧
      s0.span.toNat = sp.tileInBytes ∧ s1.span.toNat = sp.tileOutBytes) ∨
     (sp.inputFirst = false ∧ s0.direction = .output ∧ s1.direction = .input ∧
      s0.span.toNat = sp.tileOutBytes ∧ s1.span.toNat = sp.tileInBytes))

private theorem checkSectionValid_sp {nm : String} {bs : ByteArray}
    (h : checkSectionValid nm bs = .ok ()) : SectionBytesValid bs := by
  unfold checkSectionValid at h
  rcases Layout.except_ite_ok h with ⟨hOk, _⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hOk
  exact ⟨by omega, by omega, by omega⟩

private theorem getElem_reverse_cons_lt {α : Type} (x : α) (acc : List α) {i : Nat}
    (hi : i < acc.length) :
    (x :: acc).reverse[i]'(by simp; omega) = acc.reverse[i]'(by simp; omega) := by
  have h1 : (x :: acc).reverse = acc.reverse ++ [x] := List.reverse_cons
  rw [List.getElem_of_eq h1]
  exact List.getElem_append_left (by simp; omega)

private theorem getElem_reverse_cons_eq {α : Type} (x : α) (acc : List α) :
    (x :: acc).reverse[acc.length]'(by simp) = x := by
  have h1 : (x :: acc).reverse = acc.reverse ++ [x] := List.reverse_cons
  rw [List.getElem_of_eq h1]
  rw [List.getElem_append_right (by simp)]
  simp

theorem validateSpatialProgramsAux_spec
    {target : TaskStream.Target} {fullInC totalOutC idx maxIn maxOut maxInOut maxOutOut : Nat}
    {programs : Array CompiledTileProgram} {stageHwx : Array VerifiedHwx}
    {acc specs : List SpatialProgSpec}
    (hLen : programs.size = stageHwx.size)
    (hAccLen : acc.length = idx)
    (hIdxLe : idx ≤ stageHwx.size)
    (hAccValid : ∀ i (hi : i < idx),
      SpatialProgValid target fullInC totalOutC
        (programs[i]'(by omega)) (stageHwx[i]'(by omega))
        (acc.reverse[i]'(by rw [List.length_reverse]; omega)) ∧
      (acc.reverse[i]'(by rw [List.length_reverse]; omega)).tileInBytes ≤ maxIn ∧
      (acc.reverse[i]'(by rw [List.length_reverse]; omega)).tileOutBytes ≤ maxOut)
    (h : validateSpatialProgramsAux target fullInC totalOutC programs stageHwx idx maxIn maxOut acc =
      .ok (specs, maxInOut, maxOutOut)) :
    ∃ (hSpecsLen : specs.length = stageHwx.size),
      maxIn ≤ maxInOut ∧ maxOut ≤ maxOutOut ∧
      ∀ i (hi : i < stageHwx.size),
        SpatialProgValid target fullInC totalOutC
          (programs[i]'(by omega)) (stageHwx[i]'hi)
          (specs[i]'(hSpecsLen ▸ hi)) ∧
        (specs[i]'(hSpecsLen ▸ hi)).tileInBytes ≤ maxInOut ∧
        (specs[i]'(hSpecsLen ▸ hi)).tileOutBytes ≤ maxOutOut := by
  unfold validateSpatialProgramsAux at h
  split at h
  · next hlt =>
    have hpLt : idx < programs.size := by omega
    rw [Array.getElem?_eq_getElem hpLt] at h
    dsimp only at h
    rcases Layout.except_ite_ok h with ⟨hTgt, h⟩
    rcases Layout.except_ite_ok h with ⟨hHwxSz, h⟩
    rcases Layout.except_ite_ok h with ⟨hDims, h⟩
    rcases Layout.except_ite_ok h with ⟨hSurfSz, h⟩
    cases hGen : checkSectionValid "generic" (stageHwx[idx]'hlt).sections.generic with
    | error e => simp [hGen, bind, Except.bind] at h
    | ok u =>
      cases u
      simp only [hGen, bind, Except.bind] at h
      cases hOp : checkSectionValid "operation" (stageHwx[idx]'hlt).sections.operation with
      | error e => simp [hOp] at h
      | ok u =>
        cases u
        simp only [hOp] at h
        cases hPr : checkSectionValid "procedure" (stageHwx[idx]'hlt).sections.procedure with
        | error e => simp [hPr] at h
        | ok u =>
          cases u
          simp only [hPr] at h
          cases hTp : checkSectionValid "textProperties" (stageHwx[idx]'hlt).sections.textProperties with
          | error e => simp [hTp] at h
          | ok u =>
            cases u
            simp only [hTp] at h
            rcases Layout.except_ite_ok h with ⟨hInB, h⟩
            rcases Layout.except_ite_ok h with ⟨hOutB, h⟩
            cases hs0 : (stageHwx[idx]'hlt).info.surfaces[0]? with
            | none => simp [hs0] at h
            | some s0 =>
              cases hs1 : (stageHwx[idx]'hlt).info.surfaces[1]? with
              | none => simp [hs0, hs1] at h
              | some s1 =>
                simp only [hs0, hs1] at h
                have hTgtEq : (stageHwx[idx]'hlt).info.target = target := by
                  revert hTgt
                  cases (stageHwx[idx]'hlt).info.target <;> cases target <;> decide
                have hHwxPos : 0 < (stageHwx[idx]'hlt).hwx.size := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hHwxSz
                  have hne : (stageHwx[idx]'hlt).hwx.isEmpty = false := by
                    cases hb : (stageHwx[idx]'hlt).hwx.isEmpty
                    · rfl
                    · exact absurd (Or.inl hb) hHwxSz
                  unfold ByteArray.isEmpty at hne; simp only [beq_eq_false_iff_ne] at hne; omega
                have hHwxLe : (stageHwx[idx]'hlt).hwx.size ≤ maxFileSize := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hHwxSz
                  exact Nat.le_of_not_lt fun hgt => hHwxSz (Or.inr hgt)
                have hDimPos : 0 < (programs[idx]'hpLt).inH ∧ 0 < (programs[idx]'hpLt).inW ∧
                    0 < (programs[idx]'hpLt).outH ∧ 0 < (programs[idx]'hpLt).outW := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at hDims; omega
                have hSurfEq : (stageHwx[idx]'hlt).info.surfaces.size = 2 := by
                  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hSurfSz; exact hSurfSz
                have hInBOk : 0 < surfSpan { c := fullInC, h := (programs[idx]'hpLt).inH, w := (programs[idx]'hpLt).inW } ∧
                    surfSpan { c := fullInC, h := (programs[idx]'hpLt).inH, w := (programs[idx]'hpLt).inW } % 64 = 0 ∧
                    surfSpan { c := fullInC, h := (programs[idx]'hpLt).inH, w := (programs[idx]'hpLt).inW } ≤ MAX_RW_BYTES := by
                  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hInB; omega
                have hOutBOk : 0 < surfSpan { c := totalOutC, h := (programs[idx]'hpLt).outH, w := (programs[idx]'hpLt).outW } ∧
                    surfSpan { c := totalOutC, h := (programs[idx]'hpLt).outH, w := (programs[idx]'hpLt).outW } % 64 = 0 ∧
                    surfSpan { c := totalOutC, h := (programs[idx]'hpLt).outH, w := (programs[idx]'hpLt).outW } ≤ MAX_RW_BYTES := by
                  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hOutB; omega
                have mkStep : ∀ (sp : SpatialProgSpec),
                    SpatialProgValid target fullInC totalOutC (programs[idx]'hpLt) (stageHwx[idx]'hlt) sp →
                    validateSpatialProgramsAux target fullInC totalOutC programs stageHwx (idx + 1)
                      (Nat.max maxIn sp.tileInBytes) (Nat.max maxOut sp.tileOutBytes) (sp :: acc) =
                      .ok (specs, maxInOut, maxOutOut) →
                    ∃ (hSpecsLen : specs.length = stageHwx.size),
                      maxIn ≤ maxInOut ∧ maxOut ≤ maxOutOut ∧
                      ∀ i (hi : i < stageHwx.size),
                        SpatialProgValid target fullInC totalOutC (programs[i]'(by omega)) (stageHwx[i]'hi) (specs[i]'(hSpecsLen ▸ hi)) ∧
                        (specs[i]'(hSpecsLen ▸ hi)).tileInBytes ≤ maxInOut ∧ (specs[i]'(hSpecsLen ▸ hi)).tileOutBytes ≤ maxOutOut := by
                  intro sp hSpV hNext
                  rcases validateSpatialProgramsAux_spec hLen (by simp [hAccLen]) (by omega)
                    (fun i hi => by
                      by_cases hltI : i < idx
                      · have hPrev := hAccValid i hltI
                        have hEq := getElem_reverse_cons_lt sp acc (i := i) (by omega)
                        rw [hEq]
                        exact ⟨hPrev.1, Nat.le_trans hPrev.2.1 (Nat.le_max_left _ _),
                          Nat.le_trans hPrev.2.2 (Nat.le_max_left _ _)⟩
                      · have hiEq : i = idx := by omega
                        subst hiEq
                        have hEq : (sp :: acc).reverse[i]'(by simp [hAccLen]) = sp := by
                          have h := getElem_reverse_cons_eq sp acc
                          simp [hAccLen] at h ⊢
                        rw [hEq]
                        exact ⟨hSpV, Nat.le_max_right _ _, Nat.le_max_right _ _⟩) hNext with
                    ⟨hSL, hM1, hM2, hAll⟩
                  exact ⟨hSL, Nat.le_trans (Nat.le_max_left _ _) hM1, Nat.le_trans (Nat.le_max_left _ _) hM2, hAll⟩
                split at h
                · next hIf1 =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hIf1
                  rcases hIf1 with ⟨⟨⟨hd0, hd1⟩, hs0s⟩, hs1s⟩
                  have hd0' : s0.direction = .input := by revert hd0; cases s0.direction <;> decide
                  have hd1' : s1.direction = .output := by revert hd1; cases s1.direction <;> decide
                  let sp : SpatialProgSpec := {
                    inputFirst := true
                    tileInBytes := surfSpan { c := fullInC, h := (programs[idx]'hpLt).inH, w := (programs[idx]'hpLt).inW }
                    tileOutBytes := surfSpan { c := totalOutC, h := (programs[idx]'hpLt).outH, w := (programs[idx]'hpLt).outW }
                    inH := (programs[idx]'hpLt).inH, inW := (programs[idx]'hpLt).inW
                    outH := (programs[idx]'hpLt).outH, outW := (programs[idx]'hpLt).outW
                  }
                  exact mkStep sp ⟨hTgtEq, hHwxPos, hHwxLe, hDimPos.1, hDimPos.2.1, hDimPos.2.2.1, hDimPos.2.2.2,
                    hSurfEq, checkSectionValid_sp hGen, checkSectionValid_sp hOp, checkSectionValid_sp hPr,
                    checkSectionValid_sp hTp, rfl, rfl, rfl, rfl, rfl, rfl,
                    hInBOk.1, hInBOk.2.1, hInBOk.2.2, hOutBOk.1, hOutBOk.2.1, hOutBOk.2.2,
                    s0, s1, hs0, hs1, Or.inl ⟨rfl, hd0', hd1', hs0s, hs1s⟩⟩ h
                · split at h
                  · next hIf2 =>
                    simp only [Bool.and_eq_true, beq_iff_eq] at hIf2
                    rcases hIf2 with ⟨⟨⟨hd0, hd1⟩, hs0s⟩, hs1s⟩
                    have hd0' : s0.direction = .output := by revert hd0; cases s0.direction <;> decide
                    have hd1' : s1.direction = .input := by revert hd1; cases s1.direction <;> decide
                    let sp : SpatialProgSpec := {
                      inputFirst := false
                      tileInBytes := surfSpan { c := fullInC, h := (programs[idx]'hpLt).inH, w := (programs[idx]'hpLt).inW }
                      tileOutBytes := surfSpan { c := totalOutC, h := (programs[idx]'hpLt).outH, w := (programs[idx]'hpLt).outW }
                      inH := (programs[idx]'hpLt).inH, inW := (programs[idx]'hpLt).inW
                      outH := (programs[idx]'hpLt).outH, outW := (programs[idx]'hpLt).outW
                    }
                    exact mkStep sp ⟨hTgtEq, hHwxPos, hHwxLe, hDimPos.1, hDimPos.2.1, hDimPos.2.2.1, hDimPos.2.2.2,
                      hSurfEq, checkSectionValid_sp hGen, checkSectionValid_sp hOp, checkSectionValid_sp hPr,
                      checkSectionValid_sp hTp, rfl, rfl, rfl, rfl, rfl, rfl,
                      hInBOk.1, hInBOk.2.1, hInBOk.2.2, hOutBOk.1, hOutBOk.2.1, hOutBOk.2.2,
                      s0, s1, hs0, hs1, Or.inr ⟨rfl, hd0', hd1', hs0s, hs1s⟩⟩ h
                  · cases h
  · next hge =>
    have hEq : idx = stageHwx.size := by omega
    subst hEq
    cases h
    exact ⟨by simp [hAccLen], Nat.le_refl _, Nat.le_refl _, fun i hi => hAccValid i hi⟩
termination_by stageHwx.size - idx

/-- Per-tile step invariant extracted from `planSpatialTilesAux`. -/
def SpatialTileStepValid (fullInD : TensorDims) (totalOutC fullOutH fullOutW : Nat)
    (inBaseBssOff outBaseBssOff tileOutBufBssOff : Nat)
    (programs : Array CompiledTileProgram) (t : TilePlacement) (st : SpatialTileStepSpec) : Prop :=
  ∃ (hp : t.programIdx < programs.size),
    let p := programs[t.programIdx]'hp
    let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
    let tileInD : TensorDims := { c := fullInD.c, h := p.inH, w := p.inW }
    let tileOutD : TensorDims := { c := totalOutC, h := p.outH, w := p.outW }
    t.inY0 ≤ fullInD.h ∧ t.inX0 ≤ fullInD.w ∧
    t.outY0 + t.outH ≤ fullOutH ∧ t.outX0 + t.outW ≤ fullOutW ∧
    t.cropY + t.outH ≤ p.outH ∧ t.cropX + t.outW ≤ p.outW ∧
    st = {
      programIdx      := t.programIdx
      tileInBytes     := surfSpan tileInD
      inSrcBssOff     := inBaseBssOff + t.inY0 * surfRow fullInD + 2 * t.inX0
      validInH        := Nat.min p.inH (fullInD.h - t.inY0)
      validInRowBytes := 2 * Nat.min p.inW (fullInD.w - t.inX0)
      tileInPlane     := surfPlane tileInD
      tileInRow       := surfRow tileInD
      outSrcBssOff    := tileOutBufBssOff + t.cropY * surfRow tileOutD + 2 * t.cropX
      outDstBssOff    := outBaseBssOff + t.outY0 * surfRow fullOutD + 2 * t.outX0
      outH            := t.outH
      outRowBytes     := 2 * t.outW
      tileOutPlane    := surfPlane tileOutD
      tileOutRow      := surfRow tileOutD
    }

theorem planSpatialTilesAux_spec
    {fullInD : TensorDims} {totalOutC fullOutH fullOutW inBaseBssOff outBaseBssOff tileOutBufBssOff idx : Nat}
    {programs : Array CompiledTileProgram} {tiles : Array TilePlacement}
    {acc steps : List SpatialTileStepSpec}
    (hAccLen : acc.length = idx)
    (hIdxLe : idx ≤ tiles.size)
    (hAccValid : ∀ i (hi : i < idx),
      SpatialTileStepValid fullInD totalOutC fullOutH fullOutW
        inBaseBssOff outBaseBssOff tileOutBufBssOff programs
        (tiles[i]'(by omega)) (acc.reverse[i]'(by rw [List.length_reverse]; omega)))
    (h : planSpatialTilesAux fullInD totalOutC fullOutH fullOutW
        inBaseBssOff outBaseBssOff tileOutBufBssOff programs tiles idx acc = .ok steps) :
    ∃ (hStepsLen : steps.length = tiles.size),
      ∀ i (hi : i < tiles.size),
        SpatialTileStepValid fullInD totalOutC fullOutH fullOutW
          inBaseBssOff outBaseBssOff tileOutBufBssOff programs
          (tiles[i]'hi) (steps[i]'(hStepsLen ▸ hi)) := by
  unfold planSpatialTilesAux at h
  split at h
  · next hlt =>
    cases hpGet : programs[(tiles[idx]'hlt).programIdx]? with
    | none => simp [hpGet] at h
    | some p =>
      simp only [hpGet] at h
      have hpLt : (tiles[idx]'hlt).programIdx < programs.size :=
        Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hpGet; cases hpGet
      have hpEq : p = programs[(tiles[idx]'hlt).programIdx]'hpLt := by
        rw [Array.getElem?_eq_getElem hpLt] at hpGet; cases hpGet; rfl
      subst hpEq
      rcases Layout.except_ite_ok h with ⟨hIn0, h⟩
      rcases Layout.except_ite_ok h with ⟨hOut0, h⟩
      rcases Layout.except_ite_ok h with ⟨hCrop0, h⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hIn0 hOut0 hCrop0
      let t := tiles[idx]'hlt
      let p := programs[t.programIdx]'hpLt
      let fullOutD : TensorDims := { c := totalOutC, h := fullOutH, w := fullOutW }
      let tileInD : TensorDims := { c := fullInD.c, h := p.inH, w := p.inW }
      let tileOutD : TensorDims := { c := totalOutC, h := p.outH, w := p.outW }
      let st : SpatialTileStepSpec := {
        programIdx      := t.programIdx
        tileInBytes     := surfSpan tileInD
        inSrcBssOff     := inBaseBssOff + t.inY0 * surfRow fullInD + 2 * t.inX0
        validInH        := Nat.min p.inH (fullInD.h - t.inY0)
        validInRowBytes := 2 * Nat.min p.inW (fullInD.w - t.inX0)
        tileInPlane     := surfPlane tileInD
        tileInRow       := surfRow tileInD
        outSrcBssOff    := tileOutBufBssOff + t.cropY * surfRow tileOutD + 2 * t.cropX
        outDstBssOff    := outBaseBssOff + t.outY0 * surfRow fullOutD + 2 * t.outX0
        outH            := t.outH
        outRowBytes     := 2 * t.outW
        tileOutPlane    := surfPlane tileOutD
        tileOutRow      := surfRow tileOutD
      }
      have hStepV : SpatialTileStepValid fullInD totalOutC fullOutH fullOutW
          inBaseBssOff outBaseBssOff tileOutBufBssOff programs t st :=
        ⟨hpLt, by dsimp only [t]; omega, by dsimp only [t]; omega,
          by dsimp only [t]; omega, by dsimp only [t]; omega,
          by dsimp only [t, p]; omega, by dsimp only [t, p]; omega, rfl⟩
      exact planSpatialTilesAux_spec (by simp [hAccLen]) (by omega)
        (fun i hi => by
          by_cases hltI : i < idx
          · have hPrev := hAccValid i hltI
            rw [getElem_reverse_cons_lt st acc (i := i) (by omega)]; exact hPrev
          · have hiEq : i = idx := by omega
            subst hiEq
            have hEq : (st :: acc).reverse[i]'(by simp [hAccLen]) = st := by
              have h := getElem_reverse_cons_eq st acc
              simp [hAccLen] at h ⊢
            rw [hEq]; exact hStepV) h
  · next hge =>
    have hEq : idx = tiles.size := by omega
    subst hEq
    cases h
    exact ⟨by simp [hAccLen], fun i hi => hAccValid i hi⟩
termination_by tiles.size - idx

end Vane.Proofs.Elf.SpatialServerPlan
