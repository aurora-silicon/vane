module

public import Vane.Proofs.MachineFootprint.VerifyCommon
public import Vane.Spec.MachineMicroOp
import Vane.Proofs.BackendDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.MachineFootprint.Refinement
public import Vane.Backend.ValidateDag
import Vane.Proofs.ConcurrentSync.Core.RaceFree
import Vane.Proofs.DonatedConcurrent.Helpers

public section

/-!
# Aliased-BO Buffer Donation Concurrent Soundness (`DonatedConcurrent`)

Proves formal simulation soundness connecting:
- `Vane.Backend.ValidateDag.validateDonationsHwxRaw` (static buffer-donation safety and
  all-pairs happens-before validator over verified footprints),
- `Vane.Verify.verifyHwxTasksWithFootprints` (5-module TCB static safety verifier),
- `Vane.Spec.Machine.runProgram` (sequential fp16 HWX semantics),
- `Vane.Spec.MachineMicroOp.runProgramConcurrent` (4-micro-op concurrent semantics), and
- `Vane.Spec.MachineMicroOp.runProgramConcurrentDonated` (aliased-BO buffer-donation
  4-micro-op concurrent semantics where every donated `(inIdx, outIdx)` shares a single
  mutable `Surface UInt16` initialized to `inputs[inIdx]`).

Key theorems:
1. `runProgramConcurrentDonated_nil`: with `donations = []`, `runProgramConcurrentDonated`
   equals `runProgramConcurrent` identically.
2. `runProgramConcurrentDonated_defined_cells_agree`: unconditionally, for any HWX program
   passing `validateDonationsHwxRaw` and `verifyHwxTasksWithFootprints`, every complete
   concurrent trace produces a surface `yDon` of the exact same size as `yHwx` that agrees
   with `yHwx` on every defined (`isSome`) cell.
3. `runProgramConcurrentDonated_eq_runProgram`: whenever every donated input surface has
   `none` at every cell where `yHwx` is `none`, `runProgramConcurrentDonated` evaluates to
   the exact same `.ok #[yHwx]` as `runProgramConcurrent` and `Machine.runProgram`.
4. `runProgramConcurrentDonated_eq_runProgram_multiDag`: for any multi-output DAG passing
   `validateMultiDagHwx` and `validateDonationsHwxRaw` on `desc.inputSurfaces xs`, the
   cell-none condition is discharged automatically from `surfaceOf` + `validateMultiDagHwx_sound`,
   yielding exact equality `runProgramConcurrentDonated ... = .ok #[yHwx]`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Small `Except` / `forIn` / `List` / `Array` Helpers
-- ============================================================================

private theorem guardOk_bind_dc {β : Type} {c : Bool} {msg : String} {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) : c = true ∧ f () = .ok r :=
  (except_bind_ok h).elim fun _ h' => ⟨guardOk_ok_dag h'.1, h'.2⟩

private theorem requireSome_bind_dc {α β : Type} {o : Option α} {msg : String} {f : α → Except String β} {r : β}
    (h : (requireSome o msg >>= f) = .ok r) : ∃ a, o = some a ∧ f a = .ok r :=
  (except_bind_ok h).elim fun a h' => ⟨a, requireSome_ok_dag h'.1, h'.2⟩

private theorem array_any_of_mem_toList {α : Type} {xs : Array α} {p : α → Bool} {a : α}
    (hMem : a ∈ xs.toList) (hP : p a = true) : xs.any p = true := by
  rw [Array.any_eq_true]
  obtain ⟨idx, hidx, haEq⟩ := List.getElem_of_mem hMem
  exact ⟨idx, Array.length_toList ▸ hidx, (Array.getElem_toList (xs := xs) (i := idx) (h := Array.length_toList ▸ hidx) ▸ haEq) ▸ hP⟩

private theorem forIn_range_except_yield {n : Nat} {f : Nat → Except String (ForInStep Unit)}
    (hYield : ∀ k s, f k = .ok s → s = .yield ())
    (h : forIn (m := Except String) [:n] () (fun k _ => f k) = .ok ()) :
    ∀ k < n, f k = .ok (.yield ()) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hRng : List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [hRng] at h
  intro k hk
  exact forIn_list_except_yield hYield _ h k
    (List.mem_range'.mpr ⟨k, hk, by rw [Nat.zero_add, Nat.one_mul]⟩)

private theorem ex_ite_true_elim {c : Bool} {α : Type} {t e : Except String α} {r : α}
    (hc : c = true) (h : (if c = true then t else e) = .ok r) : t = .ok r := by
  rw [hc] at h; exact h

private theorem ex_ite_forIn_yield {c : Bool} {m : Except String Unit} {s : ForInStep Unit}
    (h : (if c = true then m >>= fun _ => pure (.yield ()) else pure (.yield ())) = .ok s) :
    s = .yield () := by
  cases c with
  | false => cases h; rfl
  | true => obtain ⟨_, _, h⟩ := except_bind_ok h; cases h; rfl

private theorem ite_err_congr {p : Prop} [Decidable p] {α : Type} {e : String} {k1 k2 : Except String α}
    (h : ¬ p → k1 = k2) : (if p then .error e else k1) = (if p then .error e else k2) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]; exact h hp

private theorem ite_false_eq {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp only [h, ↓reduceIte]

private theorem nodup_all_zero_length_le_one {l : List Nat}
    (hNd : l.Nodup) (hZ : ∀ x ∈ l, x = 0) : l.length ≤ 1 := by
  match l with
  | [] => exact Nat.zero_le 1
  | [_] => exact Nat.le_refl 1
  | a :: b :: _ =>
    exfalso
    rw [List.nodup_cons] at hNd
    have ha : a = 0 := hZ a (List.mem_cons_self ..)
    have hb : b = 0 := hZ b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact hNd.1 (ha ▸ hb ▸ List.mem_cons_self ..)

-- ============================================================================
-- 2. Surface Index Equivalence (`myFindSurfaceIndex` = `surfaceIndexOf`)
-- ============================================================================

private theorem forIn_range'_eq_findIdx?_loop {α : Type} [Inhabited α] (a : Array α) (p : α → Bool) :
    ∀ (k : Nat), k ≤ a.size →
      (forIn (m := Id) (List.range' k (a.size - k) 1) ((none : Option Nat), ()) (fun i _ =>
          if p a[i]! = true then ForInStep.done (some i, ())
          else ForInStep.yield (none, ()))).1 =
      Array.findIdx?.loop p a k := by
  intro k hk
  induction hRem : a.size - k generalizing k with
  | zero =>
    unfold Array.findIdx?.loop
    have hlt : ¬ (k < a.size) := Nat.not_lt.mpr (Nat.le_of_sub_eq_zero hRem)
    simp only [hlt, ↓reduceDIte]; rfl
  | succ r ih =>
    have hkLt : k < a.size := Nat.lt_of_sub_eq_succ hRem
    rw [List.range', List.forIn_cons]
    unfold Array.findIdx?.loop
    simp only [hkLt, ↓reduceDIte]
    rw [getElem!_pos a k hkLt]
    cases hp : p a[k] with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind]
      exact ih (k + 1) hkLt (by rw [Nat.sub_add_eq, hRem, Nat.add_sub_cancel])

/-- `myFindSurfaceIndex` (definitional mirror of `Vane.Verify.findSurfaceIndex`) equals
    `ValidateDag.surfaceIndexOf`. -/
theorem myFindSurfaceIndex_eq_surfaceIndexOf (info : HwxInfo) (surf : ValidatedSurface) :
    myFindSurfaceIndex info surf = surfaceIndexOf info surf := by
  unfold myFindSurfaceIndex surfaceIndexOf
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hRng : List.range' [:info.surfaces.size].start [:info.surfaces.size].size [:info.surfaces.size].step =
      List.range' 0 (info.surfaces.size - 0) 1 := by
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [hRng]
  have hLoop := forIn_range'_eq_findIdx?_loop info.surfaces
    (fun s => s.sect.addr == surf.sect.addr) 0 (Nat.zero_le _)
  unfold Array.findIdx?
  rw [← hLoop]
  cases (forIn (m := Id) (List.range' 0 (info.surfaces.size - 0) 1) ((none : Option Nat), ())
      (fun i _ => if (info.surfaces[i]!.sect.addr == surf.sect.addr) = true
        then ForInStep.done (some i, ()) else ForInStep.yield (none, ()))).1 <;> rfl

/-- `surfaceIndexOf` depends only on the surface's section VM address. -/
theorem surfaceIndexOf_eq_of_addr_eq {info : HwxInfo} {s1 s2 : ValidatedSurface}
    (h : s1.sect.addr = s2.sect.addr) :
    surfaceIndexOf info s1 = surfaceIndexOf info s2 := by
  unfold surfaceIndexOf
  rw [h]

-- ============================================================================
-- 3. Unpacking `validateDonationsHwxRaw`
-- ============================================================================

/-- Structural and all-pairs happens-before consequences of `validateDonationsHwxRaw`.
    Either both donation arrays are empty, or there is a unique single-output donation
    `(inIdx, 0)` with matching surface span and dims where every reader task `k` of
    `ins[inIdx]` strictly happens-before every writer task `i` of `outs[0]`. -/
theorem validateDonationsHwxRaw_elim
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    (aneIn.donations = #[] ∧ machineDonations = #[]) ∨
    (∃ (desc : MultiDagAneDesc) (inIdx : Nat),
      extractMultiDagAne? aneIn = some desc ∧
      machineDonations = aneIn.donations ∧
      aneIn.donations.toList = [(inIdx, 0)] ∧
      let ins := info.surfaces.filter (·.direction == .input)
      let outs := info.surfaces.filter (·.direction == .output)
      (desc.outputs.size = 1 ∧ (packRuntimeInputPlan desc.inputs.toList desc.nodes.toList).isPacked = false) ∧
      ins.size = physicalInputCount desc.inputs ∧
      outs.size = 1 ∧
      ∃ (hin : inIdx < ins.size) (hinD : inIdx < desc.runtimeInputs.size)
        (hout : 0 < outs.size) (houtD : 0 < desc.outputs.size),
        ins[inIdx].span = outs[0].span ∧
        desc.runtimeInputs[inIdx].dims = desc.outputs[0].dims ∧
        (∀ k i (hk : k < fps.size) (hi : i < fps.size),
          (∃ a ∈ fps[k].dramAccesses.toList, ∃ nm,
            a.resource = .surface (surfaceIndexOf info ins[inIdx]) nm ∧ a.isWrite = false) →
          (∃ b ∈ fps[i].dramAccesses.toList, ∃ nm',
            b.resource = .surface (surfaceIndexOf info outs[0]) nm' ∧ b.isWrite = true) →
          k < i ∧ reachB (buildHBReachTables fps).1 k i = true)) := by
  unfold validateDonationsHwxRaw at hDon
  by_cases hEmpty : (aneIn.donations.isEmpty && machineDonations.isEmpty) = true
  · left
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hEmpty
    exact ⟨Array.isEmpty_iff.mp h1, Array.isEmpty_iff.mp h2⟩
  · right
    simp only [hEmpty] at hDon
    obtain ⟨hEqDon, hDon⟩ := guardOk_bind_dc hDon
    have hEqDon : machineDonations = aneIn.donations := beq_iff_eq.mp hEqDon
    obtain ⟨desc, hDesc, hDon⟩ := requireSome_bind_dc hDon
    obtain ⟨hNotPackB, hDon⟩ := guardOk_bind_dc hDon
    have hNotPack : (packRuntimeInputPlan desc.inputs.toList desc.nodes.toList).isPacked = false := by
      cases hP : (packRuntimeInputPlan desc.inputs.toList desc.nodes.toList).isPacked <;> simp [hP] at hNotPackB ⊢
    obtain ⟨hOut1, hDon⟩ := guardOk_bind_dc hDon
    have hOut1 : desc.outputs.size = 1 := beq_iff_eq.mp hOut1
    obtain ⟨hSurfSz, hDon⟩ := guardOk_bind_dc hDon
    simp only [Bool.and_eq_true, beq_iff_eq] at hSurfSz
    rcases hSurfSz with ⟨hInSz, hOutSz⟩
    obtain ⟨out0, hOut0, hDon⟩ := requireSome_bind_dc hDon
    obtain ⟨out0Desc, hOut0Desc, hDon⟩ := requireSome_bind_dc hDon
    obtain ⟨_, hDon⟩ := guardOk_bind_dc hDon
    obtain ⟨hOutNd, hDon⟩ := guardOk_bind_dc hDon
    have hOutNd : (aneIn.donations.toList.map Prod.snd).Nodup := decide_eq_true_eq.mp hOutNd
    obtain ⟨⟨⟩, hLoop1, hDon⟩ := except_bind_ok hDon
    rw [← Array.forIn_toList] at hLoop1
    have hLoop1All := forIn_list_except_yield (fun _ _ h => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := except_bind_5 h; cases h; rfl)
      aneIn.donations.toList hLoop1
    obtain ⟨⟨summary', fps'⟩, hVer', hDon⟩ := except_bind_ok hDon
    rw [hVer] at hVer'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hVer'
    rcases hVer' with ⟨rfl, rfl⟩
    obtain ⟨⟨⟩, hDon, _⟩ := except_bind_ok hDon
    rw [← Array.forIn_toList] at hDon
    have hLoop2All := forIn_list_except_yield (fun _ _ h => by
      obtain ⟨_, _, _, _, _, _, h⟩ := except_bind_3 h; cases h; rfl)
      aneIn.donations.toList hDon
    have hAllOut0 : ∀ p ∈ aneIn.donations.toList, p.2 = 0 := fun p hp => by
      obtain ⟨hBnd, _⟩ := guardOk_bind_dc (hLoop1All p hp)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
      exact Nat.lt_one_iff.mp (hOutSz ▸ hBnd.2)
    have hLenLe1 : aneIn.donations.toList.length ≤ 1 :=
      List.length_map (f := Prod.snd) ▸ nodup_all_zero_length_le_one hOutNd fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hAllOut0 p hp
    have hNonEmpty : aneIn.donations.toList ≠ [] := fun hNil =>
      have hArrEmpty : aneIn.donations = #[] := Array.toList_eq_nil_iff.mp hNil
      hEmpty (Bool.and_eq_true_iff.mpr ⟨Array.isEmpty_iff.mpr hArrEmpty, Array.isEmpty_iff.mpr (hEqDon.trans hArrEmpty)⟩)
    obtain ⟨inIdx, hListEq⟩ : ∃ inIdx, aneIn.donations.toList = [(inIdx, 0)] := by
      match hl : aneIn.donations.toList with
      | [] => exact absurd hl hNonEmpty
      | [(ii, oi)] =>
        have : oi = 0 := hAllOut0 (ii, oi) (hl ▸ List.mem_singleton_self _)
        exact ⟨ii, by subst this; rfl⟩
      | _ :: _ :: _ =>
        rw [hl] at hLenLe1
        exact absurd hLenLe1 (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
    obtain ⟨hBnd, hP1⟩ := guardOk_bind_dc (hLoop1All (inIdx, 0) (hListEq ▸ List.mem_singleton_self _))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
    have hInDLt : inIdx < desc.runtimeInputs.size := hBnd.1.1
    have hInLt : inIdx < (info.surfaces.filter (·.direction == .input)).size := hBnd.1.2
    have hOutLt : 0 < (info.surfaces.filter (·.direction == .output)).size := hOutSz ▸ Nat.zero_lt_one
    have hOutDLt : 0 < desc.outputs.size := hOut1 ▸ Nat.zero_lt_one
    obtain ⟨inS, hInS, hP1⟩ := requireSome_bind_dc hP1
    obtain ⟨inDesc, hInDesc, hP1⟩ := requireSome_bind_dc hP1
    obtain ⟨hSpanEq, hP1⟩ := guardOk_bind_dc hP1
    have hSpanEq : inS.span = out0.span := beq_iff_eq.mp hSpanEq
    obtain ⟨hDimsB, _⟩ := guardOk_bind_dc hP1
    have hDimsEq : inDesc.dims = out0Desc.dims := by
      cases h1 : inDesc.dims; cases h2 : out0Desc.dims
      rw [h1, h2] at hDimsB
      change (_ == _ && (_ == _ && _ == _)) = true at hDimsB
      simp only [Bool.and_eq_true, beq_iff_eq] at hDimsB
      rcases hDimsB with ⟨rfl, rfl, rfl⟩; rfl
    have hInSEq := (Array.getElem?_eq_some_iff.mp hInS).2.symm
    have hOut0Eq := (Array.getElem?_eq_some_iff.mp hOut0).2.symm
    have hInDescEq := (Array.getElem?_eq_some_iff.mp hInDesc).2.symm
    have hOut0DescEq := (Array.getElem?_eq_some_iff.mp hOut0Desc).2.symm
    obtain ⟨inS2, hInS2, hP2⟩ := requireSome_bind_dc (hLoop2All (inIdx, 0) (hListEq ▸ List.mem_singleton_self _))
    have hInS2Eq := (Array.getElem?_eq_some_iff.mp hInS2).2.symm
    obtain ⟨outS2, hOutS2, hP2⟩ := requireSome_bind_dc hP2
    have hOutS2Eq := (Array.getElem?_eq_some_iff.mp hOutS2).2.symm
    obtain ⟨⟨⟩, hKLoopRaw, _⟩ := except_bind_ok hP2
    have hKLoop := forIn_range_except_yield (fun _ _ h => ex_ite_forIn_yield h) hKLoopRaw
    refine ⟨desc, inIdx, hDesc, hEqDon, hListEq, ⟨hOut1, hNotPack⟩, hInSz, hOutSz,
      hInLt, hInDLt, hOutLt, hOutDLt,
      hInSEq ▸ hOut0Eq ▸ hSpanEq, hInDescEq ▸ hOut0DescEq ▸ hDimsEq, ?_⟩
    intro k i hk hi hRead hWrite
    have hStepK := ex_ite_true_elim (by
      rw [getElem!_pos _ k hk]
      rcases hRead with ⟨a, haMem, _, haRes, haW⟩
      exact array_any_of_mem_toList haMem (by rw [haRes, haW, hInS2Eq]; simp only [BEq.refl, Bool.not_false, Bool.and_self]))
      (hKLoop k hk)
    obtain ⟨⟨⟩, hILoopRaw, _⟩ := except_bind_ok hStepK
    have hILoop := forIn_range_except_yield (fun _ _ h => ex_ite_forIn_yield h) hILoopRaw
    have hStepI := ex_ite_true_elim (by
      rw [getElem!_pos _ i hi]
      rcases hWrite with ⟨b, hbMem, _, hbRes, hbW⟩
      exact array_any_of_mem_toList hbMem (by rw [hbRes, hbW, hOutS2Eq]; simp only [BEq.refl, Bool.and_self]))
      (hILoop i hi)
    obtain ⟨hOrd, _⟩ := guardOk_bind_dc hStepI
    obtain ⟨hLt, hR⟩ := Bool.and_eq_true_iff.mp hOrd
    exact ⟨decide_eq_true_eq.mp hLt, hR⟩

-- ============================================================================
-- 4. Micro-Op Read/Write Classification & Trace Ordering
-- ============================================================================

/-- Every complete concurrent trace of a donation-validated HWX program executes every read of
    the donated input surface strictly before every write to the aliased output surface. -/
private theorem donated_no_read_after_write
    {info : HwxInfo} {fps : Array VerifiedTaskFootprint}
    {inS out0 : ValidatedSurface} {tr : List MicroOp} {stEnd : ConcState}
    (hAllHB : ∀ k i (hk : k < fps.size) (hi : i < fps.size),
      (∃ a ∈ fps[k].dramAccesses.toList, ∃ nm,
        a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false) →
      (∃ b ∈ fps[i].dramAccesses.toList, ∃ nm',
        b.resource = .surface (surfaceIndexOf info out0) nm' ∧ b.isWrite = true) →
      k < i ∧ reachB (buildHBReachTables fps).1 k i = true)
    (hTr : ConcTrace fps initConcState tr stEnd) :
    NoReadAfterWrite info fps inS out0 tr := by
  intro trPre trSuf mW hEq ⟨hi, hMW, hWriteAcc⟩ mR hInSuf ⟨hk, hReadAcc⟩
  have hHB : HappensBefore fps mR.task mW.task :=
    (Vane.Proofs.buildHBReachTables_hb_iff fps mR.task mW.task hi).mp
      (hAllHB mR.task mW.task hk hi hReadAcc hWriteAcc).2
  rw [hMW] at hEq
  exact concTrace_hb_all_before_r hTr hHB mR rfl trPre trSuf hEq hInSuf

-- ============================================================================
-- 5. Empty Donations Case (`donations = []`)
-- ============================================================================

theorem syncDonatedInputs_nil (prog : ProgState) :
    syncDonatedInputs [] prog = prog := by
  cases prog
  simp only [syncDonatedInputs, List.find?_nil, ProgState.mk.injEq, and_true]
  exact Array.ext Array.size_ofFn (fun _ _ _ => by rw [Array.getElem_ofFn]; rfl)

private theorem evalMicroTrace_donated_nil (ops : Array DecodedTaskOp) :
    ∀ (tr : List MicroOp) (s : MicroProgState),
      evalMicroTrace (donatedMicroStep ops) tr { base := s, donations := [] } =
        (evalMicroTrace (machineMicroStep ops) tr s).map (fun s' => { base := s', donations := [] }) := by
  intro tr
  induction tr with
  | nil => intro _; rfl
  | cons m rest ih =>
    intro s
    simp only [evalMicroTrace, donatedMicroStep, bind, Except.bind, pure, Except.pure]
    cases machineMicroStep ops m s with
    | error _ => rfl
    | ok s' =>
      cases m <;> simpa only [syncDonatedInputs_nil] using ih s'

/-- With an empty donation list, `runProgramConcurrentDonated` is identical to `runProgramConcurrent`. -/
theorem runProgramConcurrentDonated_nil
    (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Machine.Surface UInt16))
    (tr : List MicroOp) :
    runProgramConcurrentDonated hwx info [] inputs tr =
      runProgramConcurrent hwx info inputs tr := by
  unfold runProgramConcurrentDonated runProgramConcurrent
  cases readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat with
  | error _ => rfl
  | ok text =>
    dsimp only [bind, Except.bind]
    cases decodeTaskStream info.target text with
    | error _ => rfl
    | ok tasks =>
      dsimp only [bind, Except.bind]
      refine ite_err_congr fun _ => ite_err_congr fun _ => ite_err_congr fun _ =>
        ite_err_congr fun _ => ite_err_congr fun _ => ?_
      cases decodeProgramOps hwx info tasks with
      | error _ => rfl
      | ok ops =>
        dsimp only [bind, Except.bind, pure, Except.pure]
        simp only [List.find?_nil]
        have hInitOut :
            (Array.ofFn (n := (info.surfaces.filter (·.direction == .output)).size) fun oi =>
              ((info.surfaces.filter (·.direction == .output))[oi],
               Array.replicate ((info.surfaces.filter (·.direction == .output))[oi].span.toNat / 2) (none : Option UInt16))) =
            (info.surfaces.filter (·.direction == .output)).map
              (fun s => (s, Array.replicate (s.span.toNat / 2) none)) :=
          Array.ext (by rw [Array.size_ofFn, Array.size_map])
            (fun _ _ _ => by rw [Array.getElem_ofFn, Array.getElem_map]; rfl)
        rw [hInitOut, evalMicroTrace_donated_nil]
        cases evalMicroTrace (machineMicroStep ops) tr _ <;> rfl

-- ============================================================================
-- 6. Helper: `surfaceOf` Is `none` Outside Valid Coordinates
-- ============================================================================

private theorem surfRow_even (d : TensorDims) : surfRow d % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨32, rfl⟩ (Nat.dvd_of_mod_eq_zero (alignUp64_dvd (2 * d.w))))

private theorem surfPlane_even (d : TensorDims) : surfPlane d % 2 = 0 :=
  mul_mod_zero_of_right (surfRow_even d)

/-- If `yHwx` is defined (`isSome`) at every valid `(ch, r, col)` coordinate of `d`, then
    every cell where `yHwx` is `none` is also `none` in `surfaceOf d x`. -/
theorem surfaceOf_none_outside_defined {d : TensorDims} (x : Tensor UInt16 d)
    {yHwx : Surface UInt16}
    (hDef : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), (elem d yHwx ch r col).isSome = true) :
    ∀ idx, yHwx.getD idx none = none → (surfaceOf d x).getD idx none = none := by
  intro idx hNone
  unfold surfaceOf
  by_cases hlt : idx < surfSpan d / 2
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, Option.getD_some]
    by_cases h : 2 * idx / surfPlane d < d.c ∧ 2 * idx % surfPlane d / surfRow d < d.h ∧
        2 * idx % surfPlane d % surfRow d / 2 < d.w
    · exfalso
      have hDiv1 : 2 * idx = (2 * idx / surfPlane d) * surfPlane d + 2 * idx % surfPlane d :=
        Nat.mul_comm (2 * idx / surfPlane d) _ ▸ (Nat.div_add_mod (2 * idx) (surfPlane d)).symm
      have hDiv2 : 2 * idx % surfPlane d = (2 * idx % surfPlane d / surfRow d) * surfRow d + 2 * idx % surfPlane d % surfRow d :=
        Nat.mul_comm (2 * idx % surfPlane d / surfRow d) _ ▸ (Nat.div_add_mod (2 * idx % surfPlane d) (surfRow d)).symm
      have hRem1Even : (2 * idx % surfPlane d) % 2 = 0 := by
        have hm := congrArg (· % 2) hDiv1
        rw [Nat.mul_mod_right, Nat.add_mod, mul_mod_zero_of_right (surfPlane_even d), Nat.zero_add, Nat.mod_mod] at hm; exact hm.symm
      have hRem2Even : (2 * idx % surfPlane d % surfRow d) % 2 = 0 := by
        have hm := congrArg (· % 2) hDiv2
        rw [hRem1Even, Nat.add_mod, mul_mod_zero_of_right (surfRow_even d), Nat.zero_add, Nat.mod_mod] at hm; exact hm.symm
      have h2Div : 2 * (2 * idx % surfPlane d % surfRow d / 2) = 2 * idx % surfPlane d % surfRow d := by
        have hd := Nat.div_add_mod (2 * idx % surfPlane d % surfRow d) 2; rwa [hRem2Even, Nat.add_zero] at hd
      have hOff : surfOffset d (2 * idx / surfPlane d) (2 * idx % surfPlane d / surfRow d) (2 * idx % surfPlane d % surfRow d / 2) = 2 * idx := by
        unfold surfOffset; rw [h2Div, Nat.add_assoc, ← hDiv2, ← hDiv1]
      have hElem := hDef ⟨2 * idx / surfPlane d, h.1⟩ ⟨2 * idx % surfPlane d / surfRow d, h.2.1⟩ ⟨2 * idx % surfPlane d % surfRow d / 2, h.2.2⟩
      unfold elem at hElem; rw [hOff, Nat.mul_div_right _ (Nat.zero_lt_succ 1), hNone] at hElem; cases hElem
    · simp only [h, ↓reduceDIte]
  · simp only [Array.getD, Array.size_ofFn, hlt, ↓reduceDIte]

-- ============================================================================
-- 8. Top-Level Aliased-BO Buffer Donation Concurrent Soundness Theorems
-- ============================================================================

/-- Core simulation theorem: for any HWX program passing `validateDonationsHwxRaw` and
    `verifyHwxTasksWithFootprints`, every complete concurrent trace evaluates under
    `runProgramConcurrent` to `.ok #[yHwx]` AND under `runProgramConcurrentDonated` to
    `.ok #[yDon]` with `yDon.size = yHwx.size`, agreeing on every defined cell of `yHwx`,
    and agreeing on every unwritten cell with `inputs[inIdx]` (when donated). -/
private theorem runProgramConcurrentDonated_core
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    ∃ yDon,
      runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yDon] ∧
      yDon.size = yHwx.size ∧
      (∀ idx, (yHwx.getD idx none).isSome = true → yDon.getD idx none = yHwx.getD idx none) ∧
      (∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
        ∀ idx, yHwx.getD idx none = none →
          yDon.getD idx none = none ∨ yDon.getD idx none = inputs[inIdx]!.getD idx none) := by
  have hConc : runProgramConcurrent hwx info inputs tr = .ok #[yHwx] :=
    runProgramConcurrent_eq_runProgram hwx info summary fps inputs #[yHwx] hVer hRun tr stEnd hTr hDone
  rcases validateDonationsHwxRaw_elim hDon hVer with ⟨hEmpty, _⟩ | hSingle
  · refine ⟨hConc, yHwx, ?_, rfl, fun _ _ => rfl, fun _ _ hm => by rw [hEmpty] at hm; cases hm⟩
    rw [hEmpty]; exact (runProgramConcurrentDonated_nil ..).trans hConc
  · rcases hSingle with ⟨_, inIdx, _, _, hDonList, _, _, hOutSz,
      hin, _, hout, _, hSpanEq, _, hAllHB⟩
    obtain ⟨text, tasks, ops, hText, hTasks, hDecOps, hFpsSz, hOpsSz, _, _, hWf, hFp⟩ :=
      verifyHwxTasksWithFootprints_ops_footprint hVer hRun
    have hOpsFpsSz : ops.size = fps.size := hOpsSz.trans hFpsSz.symm
    have hConcUnf := hConc
    unfold runProgramConcurrent at hConcUnf
    rw [hText] at hConcUnf; dsimp only [bind, Except.bind] at hConcUnf
    rw [hTasks] at hConcUnf; dsimp only [bind, Except.bind] at hConcUnf
    obtain ⟨hTasksPos, hConcUnf⟩ := except_ite_prop_error_ok hConcUnf
    obtain ⟨hInNd, hConcUnf⟩ := except_ite_prop_error_ok hConcUnf
    obtain ⟨hOutNd, hConcUnf⟩ := except_ite_prop_error_ok hConcUnf
    obtain ⟨hInputsSz, hConcUnf⟩ := except_ite_prop_error_ok hConcUnf
    have hInputsSz' : inputs.size = (info.surfaces.filter (·.direction == .input)).size :=
      Decidable.byContradiction fun hNe => hInputsSz (bne_iff_ne.mpr hNe)
    obtain ⟨hSurfSizes, hConcUnf⟩ := except_ite_prop_error_ok hConcUnf
    have hSurfSizesAll : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
        (fun p => p.2.size == p.1.span.toNat / 2) = true := by
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hSurfSizes; exact hSurfSizes
    rw [hDecOps] at hConcUnf
    dsimp only [bind, Except.bind, pure, Except.pure] at hConcUnf
    cases hEvalM : evalMicroTrace (machineMicroStep ops) tr _ with
    | error _ => rw [hEvalM] at hConcUnf; cases hConcUnf
    | ok mEnd =>
      rw [hEvalM] at hConcUnf
      simp only [Except.ok.injEq] at hConcUnf
      let ins := info.surfaces.filter (·.direction == .input)
      let outs := info.surfaces.filter (·.direction == .output)
      let out0 := outs[0]
      have hOutsEq : outs = #[out0] :=
        array_eq_singleton_of_size_one hOutSz (Array.getElem?_eq_getElem hout)
      have hInIdxLtInputs : inIdx < inputs.size := hInputsSz'.symm ▸ hin
      let yInit := inputs[inIdx]
      have hYInitSz : yInit.size = out0.span.toNat / 2 := by
        have hAt := (Array.all_eq_true.mp hSurfSizesAll) inIdx
          (by simp only [Array.size_zip, hInputsSz', Nat.min_self]; exact hin)
        have hSz1 : inputs[inIdx].size = ins[inIdx].span.toNat / 2 := by
          simp only [Array.getElem_zip, beq_iff_eq] at hAt; exact hAt
        exact hSpanEq ▸ hSz1
      have hInitOutM : outs.map (fun s => (s, Array.replicate (s.span.toNat / 2) (none : Option UInt16))) =
          #[(out0, Array.replicate (out0.span.toNat / 2) none)] := by rw [hOutsEq, List.map_toArray]; rfl
      have hInitOutD :
          (Array.ofFn (n := outs.size) fun oi =>
            match [(inIdx, 0)].find? (fun d => d.2 == oi.val && d.1 < inputs.size) with
            | some (ii, _) =>
              if h : ii < inputs.size then (outs[oi], inputs[ii])
              else (outs[oi], Array.replicate (outs[oi].span.toNat / 2) none)
            | none => (outs[oi], Array.replicate (outs[oi].span.toNat / 2) none)) =
          #[(out0, yInit)] :=
        Array.ext (by simp only [Array.size_ofFn, outs, hOutSz]; rfl) (fun j hj _ => by
          have hj0 : j = 0 := Nat.lt_one_iff.mp (hOutSz ▸ Array.size_ofFn (n := outs.size) ▸ hj)
          subst hj0
          simp only [Array.getElem_ofFn, List.find?_cons, BEq.refl, hInIdxLtInputs, decide_true, Bool.and_self, ↓reduceDIte]
          rfl)
      let st0M : ProgState := {
        inputs := ins.zip inputs
        outputs := outs.map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[]
      }
      let st0D : ProgState := {
        inputs := ins.zip inputs, outputs := #[(out0, yInit)], l2 := #[], scratch := #[]
      }
      have hSim0 : DonSimRel ins inIdx out0 yInit false (fun _ => False)
          { base := initMicroProgState st0D, donations := [(inIdx, 0)] }
          (initMicroProgState st0M) :=
        { donEq := rfl, l2Eq := rfl, scratchEq := rfl, src1Eq := rfl, src2Eq := rfl, resEq := rfl
          inSzM := by simp only [initMicroProgState, st0M, Array.size_zip, ins, hInputsSz', Nat.min_self]
          inSzD := by simp only [initMicroProgState, st0D, Array.size_zip, ins, hInputsSz', Nat.min_self]
          inSurfM := fun _ _ => by simp only [initMicroProgState, st0M, Array.getElem_zip]
          inSurfD := fun _ _ => by simp only [initMicroProgState, st0D, Array.getElem_zip]
          inAgreeNe := fun _ _ _ => rfl
          inAgreeBefore := fun _ => rfl
          inInitVal := fun _ => by simp only [initMicroProgState, st0M, Array.getElem_zip, yInit]
          outShape := ⟨yInit, Array.replicate (out0.span.toNat / 2) none,
            rfl, hInitOutM, by rw [Array.size_replicate, hYInitSz],
            by rw [Array.size_replicate, hYInitSz]; exact Nat.le_refl _, fun _ => rfl,
            fun idx => ⟨False.elim, fun _ => ⟨array_replicate_getD _ none idx, rfl⟩⟩⟩ }
      have hNRAW := donated_no_read_after_write hAllHB hTr
      obtain ⟨dEnd, _, WEnd, hEvalD, hSimEnd⟩ :=
        donSim_trace
          (fun s1 s2 hAddr => (myFindSurfaceIndex_eq_surfaceIndexOf info s1).trans (surfaceIndexOf_eq_of_addr_eq hAddr))
          hin hOpsFpsSz hWf hFp tr hSim0 hNRAW (fun hF => by cases hF) hEvalM
      obtain ⟨yD, yM, hOutD', hOutM', hYSz', _, _, hYCells'⟩ := hSimEnd.outShape
      have hYMEq : yM = yHwx := by
        rw [hOutM', List.map_toArray] at hConcUnf
        have h0 := congrArg (fun a => a[0]?) hConcUnf
        simp only [List.map_cons, List.map_nil, List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0
      subst hYMEq
      refine ⟨hConc, yD, ?_, hYSz', ?_, ?_⟩
      · unfold runProgramConcurrentDonated
        rw [hText]; dsimp only [bind, Except.bind]
        rw [hTasks]; dsimp only [bind, Except.bind]
        rw [ite_false_eq hTasksPos, ite_false_eq hInNd, ite_false_eq hOutNd,
            ite_false_eq hInputsSz, ite_false_eq hSurfSizes, hDonList]
        rw [hDecOps]; dsimp only [bind, Except.bind, pure, Except.pure]
        have hEvalM' : (evalMicroTrace (donatedMicroStep ops) tr
            { base := initMicroProgState st0D, donations := [(inIdx, 0)] } >>= fun v =>
              Except.ok (v.base.prog.outputs.map Prod.snd)) = .ok #[yD] := by
          rw [hEvalD]; dsimp only [bind, Except.bind]; rw [hOutD', List.map_toArray]; rfl
        exact (congrArg (fun os =>
          evalMicroTrace (donatedMicroStep ops) tr
            { base := initMicroProgState { inputs := ins.zip inputs, outputs := os, l2 := #[], scratch := #[] },
              donations := [(inIdx, 0)] } >>= fun v =>
            Except.ok (v.base.prog.outputs.map Prod.snd)) hInitOutD).trans hEvalM'
      · intro idx hSome
        by_cases hW : WEnd idx
        · exact (hYCells' idx).1 hW
        · exfalso; rw [((hYCells' idx).2 hW).1] at hSome; cases hSome
      · intro inIdx' outIdx' hMem idx hNone
        rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩
        by_cases hW : WEnd idx
        · exact .inl (by rw [(hYCells' idx).1 hW, hNone])
        · exact .inr (by rw [getElem!_pos inputs _ hInIdxLtInputs]; exact ((hYCells' idx).2 hW).2)

/-- Unconditional cell-agreement soundness for aliased-BO buffer donations:
    for any HWX program passing `validateDonationsHwxRaw` and `verifyHwxTasksWithFootprints`,
    every complete concurrent trace produces an output surface `yDon` of the exact same size
    as `yHwx` that agrees with `yHwx` on every defined (`isSome`) cell. -/
theorem runProgramConcurrentDonated_defined_cells_agree
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    ∃ yDon,
      runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yDon] ∧
      yDon.size = yHwx.size ∧
      ∀ idx, (yHwx.getD idx none).isSome = true → yDon.getD idx none = yHwx.getD idx none := by
  obtain ⟨hConc, yDon, hDonRun, hSz, hAgree, _⟩ :=
    runProgramConcurrentDonated_core hDon hVer hRun hTr hDone
  exact ⟨hConc, yDon, hDonRun, hSz, hAgree⟩

/-- Exact aliased-BO buffer donation concurrent soundness:
    whenever every donated input surface has `none` at every cell where `yHwx` is `none`,
    every complete concurrent trace evaluates under BOTH `runProgramConcurrent` AND
    `runProgramConcurrentDonated` to the exact same `.ok #[yHwx]`. -/
theorem runProgramConcurrentDonated_eq_runProgram
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hCellNone : ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
      ∀ idx, yHwx.getD idx none = none → inputs[inIdx]!.getD idx none = none)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yHwx] := by
  obtain ⟨hConc, yDon, hDonRun, hSz, hAgree, hUnwritten⟩ :=
    runProgramConcurrentDonated_core hDon hVer hRun hTr hDone
  have hEq : yDon = yHwx := Array.ext hSz fun idx hi1 hi2 => by
    have hGetEq : yDon.getD idx none = yHwx.getD idx none := by
      cases hy : yHwx.getD idx none with
      | some _ => exact (hAgree idx (by rw [hy]; rfl)).trans hy
      | none =>
        cases hList : aneIn.donations.toList with
        | nil =>
          have hEmpty : aneIn.donations = #[] := Array.toList_eq_nil_iff.mp hList
          rw [hEmpty, Array.toList_empty, runProgramConcurrentDonated_nil, hConc, Except.ok.injEq] at hDonRun
          have h0 := congrArg (fun a => a[0]?) hDonRun
          simp only [List.getElem?_toArray, List.getElem?_cons_zero, Option.some.injEq] at h0
          rw [← h0, hy]
        | cons p _ =>
          rcases hUnwritten p.1 p.2 (hList ▸ List.mem_cons_self ..) idx hy with hN | hIn
          · exact hN
          · rw [hIn, hCellNone p.1 p.2 (hList ▸ List.mem_cons_self ..) idx hy]
    simp only [Array.getD, hi1, hi2, ↓reduceDIte] at hGetEq; exact hGetEq
  rw [hEq] at hDonRun
  exact ⟨hConc, hDonRun⟩

/-- End-to-end multi-output DAG aliased-BO buffer donation concurrent soundness:
    combines `validateMultiDagHwx_sound`, `validateDonationsHwxRaw`, and
    `verifyHwxTasksWithFootprints`, automatically discharging the unwritten-cell condition
    for `desc.inputSurfaces xs` via `surfaceOf_none_outside_defined`. -/
theorem runProgramConcurrentDonated_eq_runProgram_multiDag
    {aneIn : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hMulti : validateMultiDagHwx aneIn hwx info true = .ok ())
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (xs : desc.Inputs)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.runtimeInputs.size)
        (ch : Fin desc.runtimeInputs[ii].dims.c) (r : Fin desc.runtimeInputs[ii].dims.h)
        (col : Fin desc.runtimeInputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col)
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    ∃ yHwx,
      Machine.runProgram hwx info (desc.hwxInputSurfaces xs) = .ok #[yHwx] ∧
      runProgramConcurrent hwx info (desc.hwxInputSurfaces xs) tr = .ok #[yHwx] ∧
      runProgramConcurrentDonated hwx info aneIn.donations.toList (desc.hwxInputSurfaces xs) tr = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  obtain ⟨yHwx, hRun, hElems⟩ := validateMultiDagHwx_sound aneIn hwx info true desc hDesc hMulti xs hInputsNorm
  have hCellNone : ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.hwxInputSurfaces xs)[inIdx]!.getD idx none = none := by
    intro inIdx outIdx hMem idx hNone
    rcases validateDonationsHwxRaw_elim hDon hVer with ⟨hEmpty, _⟩ | hSingle
    · rw [hEmpty] at hMem; cases hMem
    · rcases hSingle with ⟨desc', inIdx', hDesc', _, hDonList, ⟨_, hNotPack⟩, _, _,
        _, hinD', _, houtD', _, hDimsEq, _⟩
      rw [hDesc] at hDesc'; cases hDesc'
      rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      have hSurfAt : (desc.hwxInputSurfaces xs)[inIdx]! = surfaceOf desc.runtimeInputs[inIdx].dims (xs ⟨inIdx, hinD'⟩) := by
        unfold MultiDagAneDesc.hwxInputSurfaces MultiDagAneDesc.inputSurfaces packPhysicalInputSurfaces
        simp only [hNotPack, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        split
        · rw [getElem!_pos _ _ (by simp only [Array.size_ofFn]; exact hinD')]
          exact Array.getElem_ofFn _
        · rw [getElem!_pos _ _ (by simp only [Array.size_push, Array.size_ofFn]; omega)]
          rw [Array.getElem_push_lt (by simp only [Array.size_ofFn]; exact hinD')]
          exact Array.getElem_ofFn _
      rw [hSurfAt]
      have hDef : ∀ (ch : Fin desc.outputs[0].dims.c) (r : Fin desc.outputs[0].dims.h)
          (col : Fin desc.outputs[0].dims.w), (elem desc.outputs[0].dims yHwx ch r col).isSome = true := by
        intro ch r col
        have hE := hElems ⟨0, houtD'⟩ ch r col
        rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
        exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
      have hDefIn : ∀ (ch : Fin desc.runtimeInputs[inIdx].dims.c) (r : Fin desc.runtimeInputs[inIdx].dims.h)
          (col : Fin desc.runtimeInputs[inIdx].dims.w),
          (elem desc.runtimeInputs[inIdx].dims yHwx ch r col).isSome = true := by
        rw [hDimsEq]; exact hDef
      exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone
  obtain ⟨hConc, hDonRun⟩ :=
    runProgramConcurrentDonated_eq_runProgram hDon hVer hRun hCellNone hTr hDone
  exact ⟨yHwx, hRun, hConc, hDonRun, hElems⟩

end Vane.Proofs
