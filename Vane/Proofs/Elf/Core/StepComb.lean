module

public import Vane.Proofs.Elf.Core.Plan
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Unified ELF Server Stepping, Chunk-Index & Frozen-Code Combinators (`Vane.Proofs.Elf.Core.StepComb`)

Shared proof infrastructure factored out of `ServerDecode`, `ServerStepComb`, `SpatialServerDecode`,
and `LlmStepRules`:
1. Generic 9-chunk list splitting and indexed lookup lemmas (`list_split9`, `list_append9_getElem`).
2. `VaneServerStepReachesTrace` combinators (`reaches_refl`, `reaches_mono`, `with_state`,
   `stepEff_det_cpu`, `reaches_det_cpu`, `stepEff_svc_iff`, `reaches_svc`).
3. Frozen-code fetch preservation (`fetchMem_eq_of_frozen_bytes`, `frozen_of_keepsFrozen`,
   `write16_cells_of_frozen`, `keepsFrozen_write16_of_canWrite`, `keepsFrozen_write32_of_canWrite`,
   `keepsFrozen_write64_of_canWrite`, `keepsFrozen_writeBytes_of_canWrite`).
4. All 30 pure-CPU `pcAt`-indexed AArch64 instruction stepping combinators (`step_movz` ..
   `step_cbnz_false`) plus `exec_ret_eq`, parameterized directly by
   `baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some inst`.
-/

namespace Vane.Proofs.Elf.Core.StepComb

open AsmCore
open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules

-- ============================================================================
-- 1. Generic 9-Chunk List Split & Indexed Lookup
-- ============================================================================

theorem list_split9 {α : Type} (l : List α) :
    l = l.take 40 ++ ((l.drop 40).take 40 ++ ((l.drop 80).take 40 ++
        ((l.drop 120).take 40 ++ ((l.drop 160).take 40 ++ ((l.drop 200).take 40 ++
        ((l.drop 240).take 40 ++ ((l.drop 280).take 40 ++ l.drop 320))))))) := by
  have h8 : (l.drop 280).take 40 ++ l.drop 320 = l.drop 280 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 280)
  have h7 : (l.drop 240).take 40 ++ l.drop 280 = l.drop 240 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 240)
  have h6 : (l.drop 200).take 40 ++ l.drop 240 = l.drop 200 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 200)
  have h5 : (l.drop 160).take 40 ++ l.drop 200 = l.drop 160 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 160)
  have h4 : (l.drop 120).take 40 ++ l.drop 160 = l.drop 120 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 120)
  have h3 : (l.drop 80).take 40 ++ l.drop 120 = l.drop 80 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 80)
  have h2 : (l.drop 40).take 40 ++ l.drop 80 = l.drop 40 := by
    simpa [List.drop_drop] using List.take_append_drop 40 (l.drop 40)
  rw [h8, h7, h6, h5, h4, h3, h2, List.take_append_drop]

private theorem list_getElem_eq_getD {α : Type} (l : List α) (i : Nat) (hi : i < l.length) (d : α) :
    l[i]'hi = l[i]?.getD d := by
  rw [List.getElem?_eq_getElem hi]; rfl

theorem list_append9_getElem {α : Type} (d : α) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : List α)
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat)
    (h0 : c0.length = n0) (h1 : c1.length = n1) (h2 : c2.length = n2) (h3 : c3.length = n3)
    (h4 : c4.length = n4) (h5 : c5.length = n5) (h6 : c6.length = n6) (h7 : c7.length = n7)
    (_h8 : c8.length = n8) (idx : Nat)
    (h : idx < (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8).length) :
    (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8)[idx]'h =
      if idx < n0 then c0[idx]?.getD d
      else if idx < n0 + n1 then c1[idx - n0]?.getD d
      else if idx < n0 + n1 + n2 then c2[idx - (n0 + n1)]?.getD d
      else if idx < n0 + n1 + n2 + n3 then c3[idx - (n0 + n1 + n2)]?.getD d
      else if idx < n0 + n1 + n2 + n3 + n4 then c4[idx - (n0 + n1 + n2 + n3)]?.getD d
      else if idx < n0 + n1 + n2 + n3 + n4 + n5 then c5[idx - (n0 + n1 + n2 + n3 + n4)]?.getD d
      else if idx < n0 + n1 + n2 + n3 + n4 + n5 + n6 then c6[idx - (n0 + n1 + n2 + n3 + n4 + n5)]?.getD d
      else if idx < n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 then c7[idx - (n0 + n1 + n2 + n3 + n4 + n5 + n6)]?.getD d
      else c8[idx - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7)]?.getD d := by
  by_cases b0 : idx < n0
  · simp only [b0, ↓reduceIte]
    rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
        List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
        List.getElem_append_left (by simp [h0, h1, h2]; omega),
        List.getElem_append_left (by simp [h0, h1]; omega),
        List.getElem_append_left (by omega), list_getElem_eq_getD (d := d)]
  · by_cases b1 : idx < n0 + n1
    · simp only [b0, b1, ↓reduceIte]
      rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
          List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
          List.getElem_append_left (by simp [h0, h1, h2]; omega),
          List.getElem_append_left (by simp [h0, h1]; omega),
          List.getElem_append_right (by omega)]
      simp only [h0]; exact list_getElem_eq_getD c1 (idx - n0) (by omega) d
    · by_cases b2 : idx < n0 + n1 + n2
      · simp only [b0, b1, b2, ↓reduceIte]
        rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
            List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
            List.getElem_append_left (by simp [h0, h1, h2]; omega),
            List.getElem_append_right (by simp [h0, h1]; omega)]
        simp only [List.length_append, h0, h1]; exact list_getElem_eq_getD c2 (idx - (n0 + n1)) (by omega) d
      · by_cases b3 : idx < n0 + n1 + n2 + n3
        · simp only [b0, b1, b2, b3, ↓reduceIte]
          rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
              List.getElem_append_left (by simp [h0, h1, h2, h3]; omega),
              List.getElem_append_right (by simp [h0, h1, h2]; omega)]
          simp only [List.length_append, h0, h1, h2]; exact list_getElem_eq_getD c3 (idx - (n0 + n1 + n2)) (by omega) d
        · by_cases b4 : idx < n0 + n1 + n2 + n3 + n4
          · simp only [b0, b1, b2, b3, b4, ↓reduceIte]
            rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
                List.getElem_append_left (by simp [h0, h1, h2, h3, h4]; omega),
                List.getElem_append_right (by simp [h0, h1, h2, h3]; omega)]
            simp only [List.length_append, h0, h1, h2, h3]; exact list_getElem_eq_getD c4 (idx - (n0 + n1 + n2 + n3)) (by omega) d
          · by_cases b5 : idx < n0 + n1 + n2 + n3 + n4 + n5
            · simp only [b0, b1, b2, b3, b4, b5, ↓reduceIte]
              rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                  List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                  List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5]; omega),
                  List.getElem_append_right (by simp [h0, h1, h2, h3, h4]; omega)]
              simp only [List.length_append, h0, h1, h2, h3, h4]; exact list_getElem_eq_getD c5 (idx - (n0 + n1 + n2 + n3 + n4)) (by omega) d
            · by_cases b6 : idx < n0 + n1 + n2 + n3 + n4 + n5 + n6
              · simp only [b0, b1, b2, b3, b4, b5, b6, ↓reduceIte]
                rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                    List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6]; omega),
                    List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5]; omega)]
                simp only [List.length_append, h0, h1, h2, h3, h4, h5]; exact list_getElem_eq_getD c6 (idx - (n0 + n1 + n2 + n3 + n4 + n5)) (by omega) d
              · by_cases b7 : idx < n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7
                · simp only [b0, b1, b2, b3, b4, b5, b6, b7, ↓reduceIte]
                  rw [List.getElem_append_left (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega),
                      List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5, h6]; omega)]
                  simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6]; exact list_getElem_eq_getD c7 (idx - (n0 + n1 + n2 + n3 + n4 + n5 + n6)) (by omega) d
                · simp only [b0, b1, b2, b3, b4, b5, b6, b7, ↓reduceIte]
                  rw [List.getElem_append_right (by simp [h0, h1, h2, h3, h4, h5, h6, h7]; omega)]
                  simp only [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7]
                  exact list_getElem_eq_getD c8 (idx - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7))
                    (by simp [List.length_append, h0, h1, h2, h3, h4, h5, h6, h7] at h; omega) d

-- ============================================================================
-- 2. `VaneServerStepReachesTrace` Core Combinators & `ProcessRunsTo` Bridge
-- ============================================================================

theorem reaches_refl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} (h : done s tr) :
    VaneServerStepReachesTrace target done s tr :=
  .here h

theorem reaches_mono {target : TaskStream.Target} {P Q : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (h : VaneServerStepReachesTrace target P s tr) (himp : ∀ s' tr', P s' tr' → Q s' tr') :
    VaneServerStepReachesTrace target Q s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' effs hst => ih s' effs hst)

theorem with_state {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (h : ∀ s', s' = s → VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr :=
  h s rfl

theorem stepEff_det_cpu {target : TaskStream.Target} {s s' : VaneState} {inst : Instr}
    {effs : List VaneEffect}
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some inst)
    (hnotsvc : inst ≠ .system false 0#16)
    (hstep : VaneServerStepEff target s s' effs) :
    s' = { cpu := execInstPure inst s.cpu, dev := s.dev } ∧ effs = [] := by
  cases hstep with
  | exec_cpu _ hf _ hcpu =>
    rw [hfetch] at hf; injection hf with hi; subst hi
    cases hcpu with
    | exec _ hf' _ =>
      rw [hfetch] at hf'; injection hf' with hi'; subst hi'
      exact ⟨rfl, rfl⟩
    | exec_svc _ hf' _ =>
      rw [hfetch] at hf'; injection hf' with hi'; exact absurd hi' hnotsvc
    | halt_unmapped _ hf' => rw [hfetch] at hf'; cases hf'
  | exec_svc _ hf _ =>
    rw [hfetch] at hf; injection hf with hi; exact absurd hi hnotsvc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

theorem reaches_det_cpu {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {inst : Instr}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some inst)
    (hnotsvc : inst ≠ .system false 0#16)
    (hnext : VaneServerStepReachesTrace target done { cpu := execInstPure inst s.cpu, dev := s.dev } tr) :
    VaneServerStepReachesTrace target done s tr := by
  apply VaneServerStepReachesTrace.step hrun
  · exact ⟨{ cpu := execInstPure inst s.cpu, dev := s.dev }, [],
      .exec_cpu hrun hfetch hnotsvc (.exec hrun hfetch hnotsvc)⟩
  · intro s' effs hst
    rcases stepEff_det_cpu hfetch hnotsvc hst with ⟨rfl, rfl⟩
    simpa using hnext

theorem stepEff_svc_iff {target : TaskStream.Target} {s s' : VaneState} {effs : List VaneEffect}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16)) :
    VaneServerStepEff target s s' effs ↔ evalVaneServerSvcRel target s s' effs := by
  constructor
  · intro h
    cases h with
    | exec_cpu _ hf hns _ => rw [hfetch] at hf; cases hf; exact absurd rfl hns
    | exec_svc _ _ hsvc => exact hsvc
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  · intro hsvc; exact .exec_svc hrun hfetch hsvc

theorem reaches_svc {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hprog : ∃ sRaw effs, vaneServerSvcRel target s sRaw effs)
    (hnext : ∀ sRaw sve' effs, vaneServerSvcRel target s sRaw effs → sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        { cpu := { wrapSvcState s.cpu sRaw.cpu with sve := sve' }, dev := sRaw.dev }
        (tr ++ effs)) :
    VaneServerStepReachesTrace target done s tr := by
  apply VaneServerStepReachesTrace.step hrun
  · rcases hprog with ⟨sRaw, effs, hrel⟩
    exact ⟨{ cpu := { wrapSvcState s.cpu sRaw.cpu with sve := s.cpu.sve }, dev := sRaw.dev }, effs,
      (stepEff_svc_iff hrun hfetch).mpr ⟨sRaw, s.cpu.sve, hrel, rfl, rfl⟩⟩
  · intro s' effs hst
    rcases (stepEff_svc_iff hrun hfetch).mp hst with ⟨sRaw, sve', hrel, hvl, rfl⟩
    exact hnext sRaw sve' effs hrel hvl

-- ============================================================================
-- 3. Frozen-Code Fetch & `KeepsFrozen` Write Preservation Helpers
-- ============================================================================

theorem fetchMem_eq_of_frozen_bytes {m m' : Arm64.Memory} {addr : BitVec 64}
    (hk : m.KeepsFrozen m')
    (hfr : ∀ k < 4, m.Frozen (addr + BitVec.ofNat 64 k)) :
    baseCpuProgram.fetchMem m' addr = baseCpuProgram.fetchMem m addr := by
  have hbyte : ∀ k < 4,
      m'.read8 (addr + BitVec.ofNat 64 k) = m.read8 (addr + BitVec.ofNat 64 k) ∧
      m'.perm (addr + BitVec.ofNat 64 k) = m.perm (addr + BitVec.ofNat 64 k) ∧
      m'.metaReadable (addr + BitVec.ofNat 64 k) = m.metaReadable (addr + BitVec.ofNat 64 k) := by
    intro k hk4
    rcases hk _ (hfr k hk4) with ⟨hr, hp, hvm⟩
    refine ⟨hr, hp, ?_⟩
    have hcell : ∀ (x : Arm64.Memory), x.metaReadable (addr + BitVec.ofNat 64 k) =
        match x.vmMeta (addr + BitVec.ofNat 64 k) with | some vm => VmMeta.readable vm | none => true := by
      intro x
      unfold Mem.metaReadable Mem.vmMeta
      cases x.cells (addr + BitVec.ofNat 64 k) with
      | none => rfl
      | some p =>
        rcases p with ⟨pv, b⟩
        cases pv with
        | none => rfl
        | some pvv => rcases pvv with ⟨_, _⟩; rfl
    rw [hcell m', hcell m, hvm]
  have hr32 : m'.read32 addr = m.read32 addr :=
    read32_eq_of_read8 (fun k hk4 => (hbyte k hk4).1)
  have hex : m'.canExec addr 4 = m.canExec addr 4 := by
    have h0 := hbyte 0 (by omega)
    have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega)
    have h3 := hbyte 3 (by omega)
    have ha2 : addr + 1#64 + 1#64 = addr + 2#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : addr + 2#64 + 1#64 = addr + 3#64 := by rw [BitVec.add_assoc]; rfl
    simp only [Mem.canExec, Mem.allPerm, ha2, ha3,
      show addr + BitVec.ofNat 64 0 = addr by simp] at h0 h1 h2 h3 ⊢
    rw [h0.2.1, h1.2.1, h2.2.1, h3.2.1]
  unfold CpuProgram.fetchMem
  simp only [hex, hr32]

theorem frozen_of_keepsFrozen {m m' : Arm64.Memory} {a : BitVec 64}
    (hk : m.KeepsFrozen m') (hfr : m.Frozen a) : m'.Frozen a := by
  unfold Mem.Frozen at hfr ⊢
  rw [(hk _ hfr).2.1]
  exact hfr

theorem write16_cells_of_frozen {V : Type} [VmMeta V] (m : Mem V) {addr a : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) (hfr : m.Frozen a) :
    (m.write16 addr v).cells a = m.cells a := by
  unfold Mem.write16
  simp only [BitVec.add_zero]
  rcases canWrite_split hw with ⟨h0, h1⟩
  have hfr1 : (m.write8 addr (v.extractLsb' 0 8)).Frozen a := by
    unfold Mem.Frozen at hfr ⊢; rw [write8_perm]; exact hfr
  have hw1 : (m.write8 addr (v.extractLsb' 0 8)).canWrite (addr + 1#64) 1 = true := by
    rw [write8_canWrite]; exact h1
  exact (write8_cells_of_frozen _ _ hw1 hfr1).trans (write8_cells_of_frozen m _ h0 hfr)

theorem keepsFrozen_write16_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) :
    m.KeepsFrozen (m.write16 addr v) := by
  intro a hfr
  have hc := write16_cells_of_frozen m v hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

theorem keepsFrozen_write32_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64} (v : BitVec 32)
    (hw : m.canWrite addr 4 = true) :
    m.KeepsFrozen (m.write32 addr v) := by
  intro a hfr
  have hc := write32_cells_of_frozen m v hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

theorem keepsFrozen_write64_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64} (v : BitVec 64)
    (hw : m.canWrite addr 8 = true) :
    m.KeepsFrozen (m.write64 addr v) := by
  intro a hfr
  have hc := write64_cells_of_frozen m v hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

theorem keepsFrozen_writeBytes_of_canWrite {V : Type} [VmMeta V] (m : Mem V) {addr : BitVec 64}
    (bs : List (BitVec 8)) (hw : m.canWrite addr bs.length = true) :
    m.KeepsFrozen (m.writeBytes addr bs) := by
  intro a hfr
  have hc := writeBytes_cells_of_frozen m bs hw hfr
  exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩

-- ============================================================================
-- 4. Generic `pcAt`-Indexed Pure-CPU Instruction Stepping Combinators
-- ============================================================================

theorem step_movz {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.moveWide .W64 .MOVZ rd imm16 hw))
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hv : imm16.zeroExtend 64 <<< hw = v) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem step_movk {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.moveWide .W64 .MOVK rd imm16 hw))
    (hval : (cpu.readReg64 rd &&& ~~~(0xffff#64 <<< hw)) ||| (imm16.zeroExtend 64 <<< hw) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_movn {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd : Reg) (imm16 : BitVec 16) (hw : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.moveWide .W64 .MOVN rd imm16 hw))
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hv : ~~~(imm16.zeroExtend 64 <<< hw) = v) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execMoveWide, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hv] using hnext

theorem step_movReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0))
    (hrm : cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hrm] using hnext

theorem step_addImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.addSubImm .W64 .ADD rd rn imm12 shift12))
    (hval : cpu.readReg64 rn + (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_subImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.addSubImm .W64 .SUB rd rn imm12 shift12))
    (hval : cpu.readReg64 rn - (if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_addRegLsl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (sh : Nat) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.addSubShift .W64 .ADD rd rn rm .LSL sh))
    (hval : cpu.readReg64 rn + (cpu.readReg64 rm <<< (sh % 64)) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_add,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_subReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.addSubShift .W64 .SUB rd rn rm .LSL 0))
    (hval : cpu.readReg64 rn - cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, addWithCarry64_res_sub,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_andReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.logicalShift .W64 .AND rd rn rm .LSL 0))
    (hval : cpu.readReg64 rn &&& cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_eorReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.logicalShift .W64 .EOR rd rn rm .LSL 0))
    (hval : cpu.readReg64 rn ^^^ cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_mvn {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.logicalShift .W64 .ORN rd .xzr rm .LSL 0))
    (hval : ~~~(cpu.readReg64 rm) = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execLogicalShift, evalLogical, shiftVal, shift64,
    CpuState.readReg, show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_mul {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rd rn rm : Reg) (v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.dataProc3 .W64 .MADD rd rn rm .xzr))
    (hval : cpu.readReg64 rn * cpu.readReg64 rm = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rd v).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execDataProc3,
    show cpu.readReg64 .xzr = 0#64 from rfl, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hval] using hnext

theorem step_cmpImm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.addSubImm .W64 .SUBS .xzr rn imm12 shift12))
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(if shift12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.writeReg,
    CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem step_cmpReg {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rn rm : Reg)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.addSubShift .W64 .SUBS .xzr rn rm .LSL 0))
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.setPState (AddWithCarry64 (cpu.readReg64 rn) (~~~(cpu.readReg64 rm)) true).2).setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64,
    CpuState.readReg, CpuState.writeReg, CpuState.writeReg64, CpuState.setPState, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem step_ldr64 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.ldr .W64 .X64 false rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 8 = true) (hval : cpu.mem.read64 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt v).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval] using hnext

theorem step_str64 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr v : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.str .X64 rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr) (hval : cpu.readReg64 rt = v)
    (hwr : cpu.mem.canWrite addr 8 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write64 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem step_ldr32 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.ldr .W32 .W32 false rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 4 = true) (hval : cpu.mem.read32 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

theorem step_str32 {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 32)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.str .W32 rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 32 = v)
    (hwr : cpu.mem.canWrite addr 4 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write32 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem step_ldrh {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 16)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.ldr .W32 .H16 false rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 2 = true) (hval : cpu.mem.read16 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

theorem step_strh {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 16)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.str .H16 rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 16 = v)
    (hwr : cpu.mem.canWrite addr 2 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write16 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem step_ldrb {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 8)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.ldr .W32 .B8 false rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr)
    (hrd : cpu.mem.canRead addr 1 = true) (hval : cpu.mem.read8 addr = v)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.writeReg64 rt (v.zeroExtend 64)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  have htrunc : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  simpa [execInstPure, execLdr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.readSized, CpuState.writeReg, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4,
    hsp, haddr, hrd, hval, htrunc] using hnext

theorem step_strb {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt rn : Reg) (off addr : BitVec 64) (v : BitVec 8)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.str .B8 rt (.Offset rn off)))
    (haddr : cpu.readReg64 rn + off = addr) (hval : (cpu.readReg64 rt).truncate 8 = v)
    (hwr : cpu.mem.canWrite addr 1 = true)
    (hnext : VaneServerStepReachesTrace target done ⟨(cpu.setMem (cpu.mem.write8 addr v)).setPC (pcAt (idx + 1)), dev⟩ tr)
    (hsp : checkRegSPAligned cpu rn = true) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, execStr, checkAddrSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Mem.writeSized, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4, hsp, haddr, hval, hwr] using hnext

theorem step_b {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.b off))
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hdst : pcAt idx + off = pcAt dst) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, hpc, hdst] using hnext

theorem step_bl {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.bl off))
    (hnext : VaneServerStepReachesTrace target done
      ⟨(cpu.writeReg64 (.gpr 30#5) (pcAt (idx + 1))).setPC (pcAt dst), dev⟩ tr)
    (hdst : pcAt idx + off = pcAt dst) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, CpuState.setPC, hpc, pcAt_add4, hdst] using hnext

theorem exec_ret_eq {cpu : Arm64.State} {retPc : BitVec 64}
    (hlr : cpu.readReg64 (.gpr 30#5) = retPc) :
    execInstPure (.ret (.gpr 30#5)) cpu = cpu.setPC retPc := by
  simp [execInstPure, hlr]

theorem step_bCond_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.bCond cond off))
    (hcond : ConditionHolds cond cpu.pstate = true)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hdst : pcAt idx + off = pcAt dst) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, hcond, hpc, hdst] using hnext

theorem step_bCond_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (cond : CondCode) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.bCond cond off))
    (hcond : ConditionHolds cond cpu.pstate = false)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, hcond, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem step_cbz_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.cbz .W64 false rt off))
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hdst : pcAt idx + off = pcAt dst) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hz, hpc, hdst] using hnext

theorem step_cbz_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.cbz .W64 false rt off))
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, beq_false_of_ne hnz, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

theorem step_cbnz_true {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx dst : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.cbz .W64 true rt off))
    (hnz : cpu.readReg64 rt ≠ 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt dst), dev⟩ tr)
    (hdst : pcAt idx + off = pcAt dst) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hnz, hpc, hdst] using hnext

theorem step_cbnz_false {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {cpu : Arm64.State} {dev : VaneDeviceState} {tr : List VaneEffect}
    (idx : Nat) (rt : Reg) (off : BitVec 64)
    (hrun : cpu.status = .Running) (hpc : cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem cpu.mem (pcAt idx) = some (.cbz .W64 true rt off))
    (hz : cpu.readReg64 rt = 0#64)
    (hnext : VaneServerStepReachesTrace target done ⟨cpu.setPC (pcAt (idx + 1)), dev⟩ tr) :
    VaneServerStepReachesTrace target done ⟨cpu, dev⟩ tr := by
  apply reaches_det_cpu hrun (hpc ▸ hfetch) (by intro h; cases h)
  simpa [execInstPure, CpuState.readReg, hz, CpuState.advancePC, CpuState.setPC, hpc, pcAt_add4] using hnext

end Vane.Proofs.Elf.Core.StepComb
