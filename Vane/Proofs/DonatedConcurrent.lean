module

public import Vane.Proofs.MachineFootprint.VerifyCommon
public import Vane.Spec.MachineMicroOp
import Vane.Proofs.BackendDag
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.MachineFootprint.Refinement
public import Vane.Backend.ValidateDag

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
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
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
      desc.outputs.size = 1 ∧
      ins.size = desc.inputs.size ∧
      outs.size = 1 ∧
      ∃ (hin : inIdx < ins.size) (hinD : inIdx < desc.inputs.size)
        (hout : 0 < outs.size) (houtD : 0 < desc.outputs.size),
        ins[inIdx].span = outs[0].span ∧
        desc.inputs[inIdx].dims = desc.outputs[0].dims ∧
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
    have hInLt : inIdx < (info.surfaces.filter (·.direction == .input)).size := hBnd.1
    have hInDLt : inIdx < desc.inputs.size := hInSz ▸ hInLt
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
    refine ⟨desc, inIdx, hDesc, hEqDon, hListEq, hOut1, hInSz, hOutSz,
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

private def opSrc1Target : DecodedTaskOp → MemTarget
  | .oneSrc _ _ _ src _ _ _ _ => src.target
  | .twoSrc _ _ _ _ _ _ _ _ _ src1 _ _ _ _ _ _ => src1.target
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ _ _ => src.target
  | .pePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ => src.target
  | .nePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ => src.target
  | .peReduce _ _ _ _ _ _ src _ _ _ => src.target
  | .neChannelReduce _ _ _ _ src _ _ _ => src.target
  | .neView _ _ _ _ _ src _ _ _ => src.target
  | .neMatmul _ _ _ _ _ _ src _ _ _ => src.target

private def opKernTarget? : DecodedTaskOp → Option MemTarget
  | .neMatmul _ _ _ _ _ kern _ _ _ _ => some kern.target
  | .oneSrc .. | .twoSrc .. | .neConv .. | .pePool .. | .nePool .. | .peReduce .. | .neChannelReduce .. | .neView .. => none

private def opSrc2Target? : DecodedTaskOp → Option MemTarget
  | .twoSrc _ _ _ _ _ _ _ _ _ _ src2 _ _ _ _ _ => some src2.target
  | .oneSrc .. | .neConv .. | .pePool .. | .nePool .. | .peReduce .. | .neChannelReduce .. | .neView .. | .neMatmul .. => none

private def opDstTarget : DecodedTaskOp → MemTarget
  | .oneSrc _ _ _ _ dst _ _ _ => dst.target
  | .twoSrc _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _ => dst.target
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _ => dst.target
  | .pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ => dst.target
  | .nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ => dst.target
  | .peReduce _ _ _ _ _ _ _ dst _ _ => dst.target
  | .neChannelReduce _ _ _ _ _ dst _ _ => dst.target
  | .neView _ _ _ _ _ _ dst _ _ => dst.target
  | .neMatmul _ _ _ _ _ _ _ dst _ _ => dst.target

/-- `m` is an `.s1` or `.s2` micro-op whose decoded task reads `.inputSurf inAddr _`. -/
private def microReadsInputAddr (ops : Array DecodedTaskOp) (inAddr : UInt64) (m : MicroOp) : Prop :=
  match ops[m.task]? with
  | none => False
  | some op =>
    match m with
    | .s1 _ => (∃ sp, opSrc1Target op = .inputSurf inAddr sp) ∨
               (∃ sp, opKernTarget? op = some (.inputSurf inAddr sp))
    | .s2 _ => ∃ sp, opSrc2Target? op = some (.inputSurf inAddr sp)
    | _ => False

/-- `m` is an `.r` micro-op whose decoded task writes `.outputSurf outAddr _`. -/
private def microWritesOutputAddr (ops : Array DecodedTaskOp) (outAddr : UInt64) (m : MicroOp) : Prop :=
  match ops[m.task]? with
  | none => False
  | some op =>
    match m with
    | .r _ => ∃ sp, opDstTarget op = .outputSurf outAddr sp
    | _ => False

/-- Trace-level property: no micro-op after any write to `outAddr` ever reads `inAddr`. -/
private def NoReadAfterWrite (ops : Array DecodedTaskOp) (inAddr outAddr : UInt64)
    (tr : List MicroOp) : Prop :=
  ∀ (trPre trSuf : List MicroOp) (mW : MicroOp),
    tr = trPre ++ mW :: trSuf →
    microWritesOutputAddr ops outAddr mW →
    ∀ mR ∈ trSuf, ¬ microReadsInputAddr ops inAddr mR

private theorem dramCovered_surf_access
    {info : HwxInfo} {fp : VerifiedTaskFootprint} {k : Nat} {m : MicroOp} {isW : Bool}
    {surf : ValidatedSurface} {tgt : MemTarget} {lo hi : Nat}
    (hTgt : (∃ sp, tgt = .inputSurf surf.sect.addr sp) ∨ (∃ sp, tgt = .outputSurf surf.sect.addr sp))
    (hCov : DramCovered info (mySurfRes info) fp k m isW tgt lo hi) :
    ∃ a ∈ fp.dramAccesses.toList, ∃ nm,
      a.resource = .surface (surfaceIndexOf info surf) nm ∧ a.isWrite = isW := by
  rcases hCov with ⟨a, haMem, _, hRes, haW, _, _⟩
  rcases hTgt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  · rcases hRes with ⟨s, hsFind, haRes⟩
    have hsAddr : s.sect.addr = surf.sect.addr := by
      have h := Array.find?_some hsFind
      exact beq_iff_eq.mp h
    exact ⟨a, haMem, s.shortName, by
      rw [haRes, mySurfRes, myFindSurfaceIndex_eq_surfaceIndexOf, surfaceIndexOf_eq_of_addr_eq hsAddr],
      haW⟩

private theorem taskOp_readInput_dramAccess
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {inS : ValidatedSurface} {m : MicroOp}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hRead : microReadsInputAddr ops inS.sect.addr m) :
    ∃ (hk : m.task < fps.size),
      ∃ a ∈ fps[m.task].dramAccesses.toList, ∃ nm,
        a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false := by
  unfold microReadsInputAddr at hRead
  cases hOp : ops[m.task]? with
  | none => rw [hOp] at hRead; exact False.elim hRead
  | some op =>
    rw [hOp] at hRead
    obtain ⟨hLt, hOpEq⟩ := Array.getElem?_eq_some_iff.mp hOp
    have hFpK := hOpEq ▸ hFp m.task hLt
    have hWfK := hOpEq ▸ hWf m.task hLt
    refine ⟨hSz ▸ hLt, ?_⟩
    cases m with
    | s1 _ =>
      rcases hRead with ⟨sp, hSrc⟩ | ⟨sp, hKern⟩
      · cases op with
        | neMatmul _ _ _ _ _ _ _ _ _ _ =>
          simp only [opSrc1Target] at hSrc
          exact dramCovered_surf_access (.inl ⟨sp, hSrc⟩) (hFpK.2.2.1 (by rw [hSrc]; intro hc; cases hc))
        | _ =>
          simp only [opSrc1Target] at hSrc
          exact dramCovered_surf_access (.inl ⟨sp, hSrc⟩) (hFpK.2.1 (by rw [hSrc]; intro hc; cases hc))
      · cases op with
        | neMatmul _ _ _ _ _ _ _ _ _ _ =>
          simp only [opKernTarget?, Option.some.injEq] at hKern
          exact dramCovered_surf_access (.inl ⟨sp, hKern⟩) (hFpK.1 0 hWfK.1 0 hWfK.2.1 0 hWfK.2.2.1)
        | _ => simp only [opKernTarget?] at hKern; cases hKern
    | s2 _ =>
      rcases hRead with ⟨sp, hSrc2⟩
      cases op with
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        simp only [opSrc2Target?, Option.some.injEq] at hSrc2
        exact dramCovered_surf_access (.inl ⟨sp, hSrc2⟩) (hFpK.2.2.2.2.1 (by rw [hSrc2]; intro hc; cases hc))
      | _ => simp only [opSrc2Target?] at hSrc2; cases hSrc2
    | c _ | r _ => exact False.elim hRead

private theorem taskOp_writeOutput_dramAccess
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {out0 : ValidatedSurface} {m : MicroOp}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hWrite : microWritesOutputAddr ops out0.sect.addr m) :
    ∃ (hi : m.task < fps.size), m = .r m.task ∧
      ∃ b ∈ fps[m.task].dramAccesses.toList, ∃ nm,
        b.resource = .surface (surfaceIndexOf info out0) nm ∧ b.isWrite = true := by
  unfold microWritesOutputAddr at hWrite
  cases hOp : ops[m.task]? with
  | none => rw [hOp] at hWrite; exact False.elim hWrite
  | some op =>
    rw [hOp] at hWrite
    obtain ⟨hLt, hOpEq⟩ := Array.getElem?_eq_some_iff.mp hOp
    have hFpI := hOpEq ▸ hFp m.task hLt
    have hWfI := hOpEq ▸ hWf m.task hLt
    cases m with
    | r _ =>
      rcases hWrite with ⟨sp, hDst⟩
      refine ⟨hSz ▸ hLt, rfl, ?_⟩
      cases op with
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        simp only [opDstTarget] at hDst
        exact dramCovered_surf_access (.inr ⟨sp, hDst⟩) (hFpI.2.2.2.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc))
      | neMatmul b m k n _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hNeL2 : dst.target ≠ .l2 := by rw [hDst]; intro hc; cases hc
        have hBase64 : dst.base % 64 = 0 := hWfI.2.2.2.2.2.2.1.1
        have hBase2 : dst.base % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨32, rfl⟩ (Nat.dvd_of_mod_eq_zero hBase64))
        have hIsL2F : dst.isL2 = false := by
          have hRest := hWfI.2.2.2.2.2.2.1.2
          cases hl : dst.isL2 with
          | false => rfl
          | true => simp only [hl, ↓reduceIte] at hRest; exact absurd hRest.1 hNeL2
        have hTouch : neMatmulDstTouchesCell dst b m n (dst.base / 2) := by
          unfold neMatmulDstTouchesCell
          simp only [hIsL2F, Bool.false_eq_true, ↓reduceIte]
          have h2Base : 2 * (dst.base / 2) = dst.base := by
            have hd := Nat.div_add_mod dst.base 2
            rwa [hBase2, Nat.add_zero] at hd
          rw [h2Base, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.zero_div, Nat.zero_mod]
          have hAlignPos : 0 < alignUp (2 * n) 64 :=
            Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.zero_lt_succ 1) hWfI.2.2.2.1) (alignUp64_ge_mf (2 * n))
          exact ⟨Nat.le_refl _, hWfI.1, hWfI.2.1, hAlignPos⟩
        exact dramCovered_surf_access (.inr ⟨sp, hDst⟩) (hFpI.2.2.2.2.2.1 hNeL2 (dst.base / 2) hTouch)
      | _ =>
        simp only [opDstTarget] at hDst
        exact dramCovered_surf_access (.inr ⟨sp, hDst⟩) (hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc))
    | s1 _ | s2 _ | c _ => exact False.elim hWrite

/-- Every complete concurrent trace of a donation-validated HWX program executes every read of
    the donated input surface strictly before every write to the aliased output surface. -/
private theorem donated_no_read_after_write
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {inS out0 : ValidatedSurface} {tr : List MicroOp} {stEnd : ConcState}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hAllHB : ∀ k i (hk : k < fps.size) (hi : i < fps.size),
      (∃ a ∈ fps[k].dramAccesses.toList, ∃ nm,
        a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false) →
      (∃ b ∈ fps[i].dramAccesses.toList, ∃ nm',
        b.resource = .surface (surfaceIndexOf info out0) nm' ∧ b.isWrite = true) →
      k < i ∧ reachB (buildHBReachTables fps).1 k i = true)
    (hTr : ConcTrace fps initConcState tr stEnd) :
    NoReadAfterWrite ops inS.sect.addr out0.sect.addr tr := by
  intro trPre trSuf mW hEq hW mR hInSuf hR
  obtain ⟨hi, hMW, hWriteAcc⟩ := taskOp_writeOutput_dramAccess hSz hWf hFp hW
  obtain ⟨hk, hReadAcc⟩ := taskOp_readInput_dramAccess hSz hWf hFp hR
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
-- 6. Lockstep Simulation for Single Donation `[(inIdx, 0)]`
-- ============================================================================

/-- Lockstep simulation relation between aliased-BO state `d` and non-donated state `m`
    for a single donation `(inIdx, 0)` where `ins[inIdx]` and `out0` share a mutable buffer
    initialized to `yInit = inputs[inIdx]`. -/
private structure DonSimRel
    (ins : Array ValidatedSurface) (inIdx : Nat) (out0 : ValidatedSurface)
    (yInit : Surface UInt16) (outWritten : Bool) (W : Nat → Prop)
    (d : DonatedMicroState) (m : MicroProgState) : Prop where
  donEq : d.donations = [(inIdx, 0)]
  l2Eq : d.base.prog.l2 = m.prog.l2
  scratchEq : d.base.prog.scratch = m.prog.scratch
  src1Eq : d.base.src1Buf = m.src1Buf
  src2Eq : d.base.src2Buf = m.src2Buf
  resEq : d.base.resBuf = m.resBuf
  inSzM : m.prog.inputs.size = ins.size
  inSzD : d.base.prog.inputs.size = ins.size
  inSurfM : ∀ j (hj : j < ins.size), (m.prog.inputs[j]'(inSzM ▸ hj)).1 = ins[j]
  inSurfD : ∀ j (hj : j < ins.size), (d.base.prog.inputs[j]'(inSzD ▸ hj)).1 = ins[j]
  inAgreeNe : ∀ j (hj : j < ins.size), j ≠ inIdx →
    d.base.prog.inputs[j]'(inSzD ▸ hj) = m.prog.inputs[j]'(inSzM ▸ hj)
  inAgreeBefore : outWritten = false → d.base.prog.inputs = m.prog.inputs
  inInitVal : ∀ (hin : inIdx < ins.size), (m.prog.inputs[inIdx]'(inSzM ▸ hin)).2 = yInit
  outShape : ∃ yD yM,
    d.base.prog.outputs = #[(out0, yD)] ∧
    m.prog.outputs = #[(out0, yM)] ∧
    yD.size = yM.size ∧
    yInit.size ≤ yM.size ∧
    (outWritten = false → yD = yInit) ∧
    (∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
            (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none))

private theorem array_find?_eq_of_agree_except
    {ins : Array ValidatedSurface} {inIdx : Nat} {a b : Array (ValidatedSurface × Surface UInt16)}
    {addr : UInt64}
    (hin : inIdx < ins.size)
    (hNe : addr ≠ ins[inIdx].sect.addr)
    (haSz : a.size = ins.size) (hbSz : b.size = ins.size)
    (ha1 : ∀ j (hj : j < ins.size), (a[j]'(haSz ▸ hj)).1 = ins[j])
    (hb1 : ∀ j (hj : j < ins.size), (b[j]'(hbSz ▸ hj)).1 = ins[j])
    (hAgree : ∀ j (hj : j < ins.size), j ≠ inIdx → a[j]'(haSz ▸ hj) = b[j]'(hbSz ▸ hj)) :
    a.find? (fun p => p.1.sect.addr == addr) = b.find? (fun p => p.1.sect.addr == addr) := by
  have hList : ∀ (k : Nat) (hk : k ≤ ins.size),
      (a.toList.drop k).find? (fun p => p.1.sect.addr == addr) =
      (b.toList.drop k).find? (fun p => p.1.sect.addr == addr) := by
    intro k hk
    induction hRem : ins.size - k generalizing k with
    | zero =>
      have hkEq : k = ins.size := Nat.le_antisymm hk (Nat.le_of_sub_eq_zero hRem)
      subst hkEq
      have haD : a.toList.drop ins.size = [] := List.drop_eq_nil_iff.mpr (by rw [Array.length_toList, haSz]; exact Nat.le_refl _)
      have hbD : b.toList.drop ins.size = [] := List.drop_eq_nil_iff.mpr (by rw [Array.length_toList, hbSz]; exact Nat.le_refl _)
      rw [haD, hbD]
    | succ r ih =>
      have hkLt : k < ins.size := Nat.lt_of_sub_eq_succ hRem
      have haDrop : a.toList.drop k = a[k]'(haSz ▸ hkLt) :: a.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (Array.length_toList ▸ haSz ▸ hkLt)
      have hbDrop : b.toList.drop k = b[k]'(hbSz ▸ hkLt) :: b.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (Array.length_toList ▸ hbSz ▸ hkLt)
      rw [haDrop, hbDrop, List.find?_cons, List.find?_cons]
      have hPA : ((a[k]'(haSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by rw [ha1 k hkLt]
      have hPB : ((b[k]'(hbSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by rw [hb1 k hkLt]
      rw [hPA, hPB]
      have hStep : ins.size - (k + 1) = r := by rw [Nat.sub_add_eq, hRem, Nat.add_sub_cancel]
      by_cases hEq : k = inIdx
      · subst hEq
        rw [beq_false_of_ne (Ne.symm hNe)]; exact ih (k + 1) hkLt hStep
      · cases ins[k].sect.addr == addr with
        | true => rw [hAgree k hkLt hEq]
        | false => exact ih (k + 1) hkLt hStep
  rw [← Array.find?_toList, ← Array.find?_toList]
  exact hList 0 (Nat.zero_le _)

private theorem donSim_readBuf_eq
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {tgt : MemTarget}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNotOut : ∀ a sp, tgt ≠ .outputSurf a sp)
    (hGuard : outWritten = true → ∀ sp, tgt ≠ .inputSurf ins[inIdx].sect.addr sp) :
    d.base.prog.readBuf tgt = m.prog.readBuf tgt := by
  cases tgt with
  | l2 => simp only [ProgState.readBuf, hSim.l2Eq]
  | scratch _ => simp only [ProgState.readBuf, hSim.scratchEq]
  | outputSurf a sp => exact False.elim (hNotOut a sp rfl)
  | inputSurf addr sp =>
    simp only [ProgState.readBuf]
    cases hW : outWritten with
    | false => rw [hSim.inAgreeBefore hW]
    | true =>
      have hNe : addr ≠ ins[inIdx].sect.addr := fun hc => hGuard hW sp (by rw [hc])
      rw [array_find?_eq_of_agree_except hin hNe hSim.inSzD hSim.inSzM
            hSim.inSurfD hSim.inSurfM hSim.inAgreeNe]

private theorem syncDonatedInputs_inputs_size (dons : List (Nat × Nat)) (prog : ProgState) :
    (syncDonatedInputs dons prog).inputs.size = prog.inputs.size :=
  Array.size_ofFn

private theorem syncDonatedInputs_single_getElem {prog : ProgState} {inIdx : Nat}
    {out0 : ValidatedSurface} {yD : Surface UInt16}
    (hOut : prog.outputs = #[(out0, yD)]) {j : Nat} (hj : j < prog.inputs.size) :
    (syncDonatedInputs [(inIdx, 0)] prog).inputs[j]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hj) =
      if j = inIdx then (prog.inputs[j].1, yD) else prog.inputs[j] := by
  unfold syncDonatedInputs
  rw [Array.getElem_ofFn]
  dsimp only [List.find?]
  by_cases hEq : j = inIdx
  · subst hEq
    have hOutSz : prog.outputs.size = 1 := by rw [hOut]; rfl
    simp only [BEq.refl, hOutSz, Nat.zero_lt_one, decide_true, Bool.true_and, ↓reduceDIte, ↓reduceIte]
    simp only [hOut]; rfl
  · simp only [hEq, beq_false_of_ne (Ne.symm hEq), Bool.false_and, ↓reduceIte]; rfl

private theorem syncDonatedInputs_single_props
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yD : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yD)]) :
    let prog' := syncDonatedInputs [(inIdx, 0)] prog
    prog'.outputs = prog.outputs ∧
    prog'.l2 = prog.l2 ∧
    prog'.scratch = prog.scratch ∧
    prog'.inputs.size = ins.size ∧
    (∀ j (hj : j < ins.size),
      (prog'.inputs[j]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hSz ▸ hj)).1 =
      (prog.inputs[j]'(hSz ▸ hj)).1) ∧
    (∀ j (hj : j < ins.size), j ≠ inIdx →
      prog'.inputs[j]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hSz ▸ hj) =
      prog.inputs[j]'(hSz ▸ hj)) ∧
    (prog'.inputs[inIdx]'(syncDonatedInputs_inputs_size [(inIdx, 0)] prog ▸ hSz ▸ hin) =
      ((prog.inputs[inIdx]'(hSz ▸ hin)).1, yD)) := by
  have hSz' : (syncDonatedInputs [(inIdx, 0)] prog).inputs.size = ins.size :=
    (syncDonatedInputs_inputs_size [(inIdx, 0)] prog).trans hSz
  refine ⟨rfl, rfl, rfl, hSz', ?_, ?_, ?_⟩
  · intro j hj
    rw [syncDonatedInputs_single_getElem hOut (hSz ▸ hj)]
    by_cases hEq : j = inIdx <;> simp only [hEq, ↓reduceIte]
  · intro j hj hNe
    rw [syncDonatedInputs_single_getElem hOut (hSz ▸ hj), ite_false_eq hNe]
  · rw [syncDonatedInputs_single_getElem hOut (hSz ▸ hin)]; simp only [↓reduceIte]

private theorem syncDonatedInputs_single_noop
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yInit)])
    (hInVal : (prog.inputs[inIdx]'(hSz ▸ hin)).2 = yInit) :
    syncDonatedInputs [(inIdx, 0)] prog = prog := by
  have hP := syncDonatedInputs_single_props hin hSz hOut
  cases prog with
  | mk inputs outputs l2 scratch =>
    unfold syncDonatedInputs; dsimp only; congr 1
    apply Array.ext Array.size_ofFn
    intro j hj1 _
    have hj : j < ins.size := hSz ▸ Array.size_ofFn (n := inputs.size) ▸ hj1
    by_cases hEq : j = inIdx
    · subst hEq
      exact hP.2.2.2.2.2.2.trans (Prod.ext rfl hInVal.symm)
    · exact hP.2.2.2.2.2.1 j hj hEq

/-- Syncing `[(inIdx, 0)]` after an update that preserves `outputs` (e.g. `l2`, `scratch`, or no-op)
    preserves `DonSimRel` with the same `outWritten` and `W`. -/
private theorem donSim_sync_sameOut
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (scratch' : Surface UInt16) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := syncDonatedInputs d.donations { d.base.prog with scratch := scratch' },
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations }
      { prog := { m.prog with scratch := scratch' },
        src1Buf := m.src1Buf, src2Buf := m.src2Buf, resBuf := m.resBuf } := by
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
  let progD1 : ProgState := { d.base.prog with scratch := scratch' }
  have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD hOutD
  rw [hSim.donEq]
  exact
    { donEq := rfl
      l2Eq := hSP.2.1.trans hSim.l2Eq
      scratchEq := hSP.2.2.1
      src1Eq := hSim.src1Eq
      src2Eq := hSim.src2Eq
      resEq := hSim.resEq
      inSzM := hSim.inSzM
      inSzD := hSP.2.2.2.1
      inSurfM := hSim.inSurfM
      inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
      inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
      inAgreeBefore := fun hF => by
        have hInEq := hSim.inAgreeBefore hF
        have hNoop : syncDonatedInputs [(inIdx, 0)] progD1 = progD1 :=
          syncDonatedInputs_single_noop (prog := progD1) hin hSim.inSzD (hYBefore hF ▸ hOutD)
            (by simp only [progD1, hInEq]; exact hSim.inInitVal hin)
        rw [hNoop]; exact hInEq
      inInitVal := hSim.inInitVal
      outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }

/-- Syncing `[(inIdx, 0)]` on an unmodified `d.base.prog` preserves `DonSimRel`. -/
private theorem donSim_sync_noop
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := syncDonatedInputs d.donations d.base.prog,
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations } m := by
  have h := donSim_sync_sameOut hin hSim d.base.prog.scratch
  have hM : MicroProgState.mk { m.prog with scratch := d.base.prog.scratch }
      m.src1Buf m.src2Buf m.resBuf = m := by rw [hSim.scratchEq]
  exact hM ▸ h

/-- Syncing `[(inIdx, 0)]` after an output-surface write producing `(yD', yM')` yields
    `DonSimRel` with `outWritten = true` and updated written-cell predicate `W'`. -/
private theorem donSim_sync_newOut
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit yD' yM' : Surface UInt16} {outWritten : Bool} {W W' : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hSz' : yD'.size = yM'.size)
    (hLe' : yInit.size ≤ yM'.size)
    (hCells' : ∀ idx, (W' idx → yD'.getD idx none = yM'.getD idx none) ∧
                      (¬ W' idx → yM'.getD idx none = none ∧ yD'.getD idx none = yInit.getD idx none)) :
    DonSimRel ins inIdx out0 yInit true W'
      { base := { prog := syncDonatedInputs d.donations { d.base.prog with outputs := #[(out0, yD')] },
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations }
      { prog := { m.prog with outputs := #[(out0, yM')] },
        src1Buf := m.src1Buf, src2Buf := m.src2Buf, resBuf := m.resBuf } := by
  let progD1 : ProgState := { d.base.prog with outputs := #[(out0, yD')] }
  have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD rfl
  rw [hSim.donEq]
  exact
    { donEq := rfl
      l2Eq := hSP.2.1.trans hSim.l2Eq
      scratchEq := hSP.2.2.1.trans hSim.scratchEq
      src1Eq := hSim.src1Eq
      src2Eq := hSim.src2Eq
      resEq := hSim.resEq
      inSzM := hSim.inSzM
      inSzD := hSP.2.2.2.1
      inSurfM := hSim.inSurfM
      inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
      inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
      inAgreeBefore := fun hF => by cases hF
      inInitVal := hSim.inInitVal
      outShape := ⟨yD', yM', hSP.1, rfl, hSz', hLe', (fun hF => by cases hF), hCells'⟩ }

/-- Generic cell-invariant preservation for all four `write*Region` surface updaters. -/
private theorem array_ofFn_write_donSim_step {α : Type}
    {yD yM yInit : Surface UInt16} {endCell : Nat}
    {coord : Nat → Option α} {inRow : Nat → Bool} {outVal : α → Option UInt16} {W : Nat → Prop}
    (hSzEq : yD.size = yM.size)
    (hInitLe : yInit.size ≤ yM.size)
    (hCells : ∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
                     (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none)) :
    let upd (buf : Surface UInt16) : Surface UInt16 :=
      Array.ofFn (n := max buf.size endCell) fun i =>
        match coord i.val with
        | some c => outVal c
        | none => if inRow i.val then none else buf.getD i.val none
    let W' : Nat → Prop := fun idx => W idx ∨ (coord idx).isSome = true ∨ inRow idx = true
    (upd yD).size = (upd yM).size ∧
    yInit.size ≤ (upd yM).size ∧
    (∀ idx, (W' idx → (upd yD).getD idx none = (upd yM).getD idx none) ∧
            (¬ W' idx → (upd yM).getD idx none = none ∧ (upd yD).getD idx none = yInit.getD idx none)) := by
  intro upd W'
  refine ⟨by simp only [upd, Array.size_ofFn, hSzEq],
    by rw [Array.size_ofFn]; exact Nat.le_trans hInitLe (Nat.le_max_left _ _), fun idx => ?_⟩
  have hGet (buf : Surface UInt16) (hB : buf.size = yM.size) :
      (upd buf).getD idx none =
        if idx < max yM.size endCell then
          match coord idx with
          | some c => outVal c
          | none => if inRow idx then none else buf.getD idx none
        else none := by
    dsimp only [upd]
    rw [hB, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    by_cases hlt : idx < max yM.size endCell
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, Option.getD_some]
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, Option.getD_none]
  rw [hGet yD hSzEq, hGet yM rfl]
  constructor
  · intro hW'
    by_cases hlt : idx < max yM.size endCell
    · simp only [hlt, ↓reduceIte]
      cases hc : coord idx with
      | some _ => rfl
      | none =>
        cases hr : inRow idx with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hW' with hW | hSome | hRow
          · exact (hCells idx).1 hW
          · simp only [hc, Option.isSome_none, Bool.false_eq_true] at hSome
          · simp only [hr, Bool.false_eq_true] at hRow
    · simp only [hlt, ↓reduceIte]
  · intro hNotW'
    have hNotW : ¬ W idx := fun h => hNotW' (.inl h)
    have hCoordNone : coord idx = none := by
      cases hc : coord idx with
      | none => rfl
      | some _ => exact False.elim (hNotW' (.inr (.inl (by simp only [hc, Option.isSome_some]))))
    have hRowFalse : inRow idx = false := by
      cases hr : inRow idx with
      | false => rfl
      | true => exact False.elim (hNotW' (.inr (.inr hr)))
    by_cases hlt : idx < max yM.size endCell
    · simp only [hlt, ↓reduceIte, hCoordNone, hRowFalse, Bool.false_eq_true]
      exact (hCells idx).2 hNotW
    · simp only [hlt, ↓reduceIte]
      have hNotLtInit : ¬ idx < yInit.size :=
        fun h => hlt (Nat.lt_of_lt_of_le h (Nat.le_trans hInitLe (Nat.le_max_left _ _)))
      have hInitNone : yInit.getD idx none = none := by
        simp only [Array.getD, hNotLtInit, ↓reduceDIte]
      exact ⟨trivial, hInitNone.symm⟩

/-- Unified `.r t` simulation step shared across all four `ProgState.write*Buf` variants
    (`writeBuf`, `writePeRedBuf`, `writeNeViewBuf`, `writeNeMatmulBuf`). -/
private theorem donSim_r_generic {α : Type}
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t : Nat} {tgt : MemTarget} {Q : Prop}
    (writeProg : ProgState → MemTarget → (Nat → Nat → Nat → Option UInt16) → Except String ProgState)
    (upd : (Nat → Nat → Nat → Option UInt16) → Surface UInt16 → Surface UInt16)
    (endCell : Nat)
    (coord : Nat → Option α)
    (inRow : Nat → Bool)
    (mkVal : (Nat → Nat → Nat → Option UInt16) → α → Option UInt16)
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hUpd : ∀ outVal buf, upd outVal buf =
      Array.ofFn (n := max buf.size endCell) fun i =>
        match coord i.val with
        | some c => mkVal outVal c
        | none => if inRow i.val then none else buf.getD i.val none)
    (hWriteSpec : ∀ (st : ProgState) (outVal : Nat → Nat → Nat → Option UInt16),
      writeProg st tgt outVal =
        match tgt with
        | .inputSurf _ _ => .error "cannot write to an input surface"
        | .outputSurf addr _ =>
          if st.outputs.any (fun q => q.1.sect.addr == addr) then
            .ok { st with outputs := st.outputs.map fun q => if q.1.sect.addr == addr then (q.1, upd outVal q.2) else q }
          else .error s!"output surface at {toHex addr.toNat} not found in machine state"
        | .l2 => .ok { st with l2 := upd outVal st.l2 }
        | .scratch _ => .ok { st with scratch := upd outVal st.scratch })
    (hQ : (∃ sp, tgt = .outputSurf out0.sect.addr sp) → Q) :
    let stepM : Except String MicroProgState :=
      match (generalizing := false) tgt with
      | .l2 => .ok m
      | tgt' =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match writeProg m.prog tgt' outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match (generalizing := false) tgt with
        | .l2 => .ok d.base
        | tgt' =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal =>
            match writeProg d.base.prog tgt' outVal with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  dsimp only
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, _, hYCells⟩ := hSim.outShape
  have hResAt : d.base.resBuf t = m.resBuf t := congrFun hSim.resEq t
  cases tgt with
  | l2 =>
    simp only [bind, Except.bind, pure, Except.pure]
    exact ⟨_, outWritten, W, rfl, donSim_sync_noop hin hSim, fun h => .inl h⟩
  | inputSurf a sp =>
    rw [hResAt]
    cases m.resBuf t with
    | none => rfl
    | some outVal => simp only [hWriteSpec m.prog outVal, hWriteSpec d.base.prog outVal, bind, Except.bind]
  | scratch sp =>
    rw [hResAt]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      simp only [hWriteSpec m.prog outVal, hWriteSpec d.base.prog outVal, bind, Except.bind, pure, Except.pure, hSim.scratchEq]
      exact ⟨_, outWritten, W, rfl, donSim_sync_sameOut hin hSim _, fun h => .inl h⟩
  | outputSurf addr sp =>
    rw [hResAt]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      have hSpecM := hWriteSpec m.prog outVal; have hSpecD := hWriteSpec d.base.prog outVal
      dsimp only at hSpecM hSpecD; rw [hOutM] at hSpecM; rw [hOutD] at hSpecD
      have hAny (y : Surface UInt16) : (#[(out0, y)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by
        rw [← Array.any_toList]; simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [hAny yM] at hSpecM; rw [hAny yD] at hSpecD
      by_cases hAddr : (out0.sect.addr == addr) = true
      · simp only [hAddr, ↓reduceIte] at hSpecM hSpecD
        have hAddrEq : addr = out0.sect.addr := (beq_iff_eq.mp hAddr).symm
        have hMap (y : Surface UInt16) :
            (#[(out0, y)].map fun q => if (q.1.sect.addr == addr) = true then (q.1, upd outVal q.2) else q) =
              #[(out0, upd outVal y)] := by
          rw [List.map_toArray]; simp only [List.map_cons, List.map_nil, hAddrEq, BEq.refl, ↓reduceIte]
        rw [hMap yM] at hSpecM; rw [hMap yD] at hSpecD
        simp only [hSpecM, hSpecD, bind, Except.bind, pure, Except.pure]
        have hWR := array_ofFn_write_donSim_step (endCell := endCell) (coord := coord)
          (inRow := inRow) (outVal := mkVal outVal) hYSz hYInitLe hYCells
        dsimp only at hWR; rw [← hUpd outVal yD, ← hUpd outVal yM] at hWR
        exact ⟨_, true, _, rfl, donSim_sync_newOut hin hSim hWR.1 hWR.2.1 hWR.2.2,
          fun _ => .inr (hQ ⟨sp, hAddrEq ▸ rfl⟩)⟩
      · simp only [hAddr, Bool.false_eq_true, ↓reduceIte] at hSpecM hSpecD
        simp only [hSpecM, hSpecD, bind, Except.bind]

private theorem donSim_preserve_raw
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {dIns dOuts mIns mOuts : Array (ValidatedSurface × Surface UInt16)}
    {mL2 mScr : Surface UInt16}
    {mS1 mS2 mR : Nat → Option (Nat → Nat → Nat → Option UInt16)}
    {dDon : List (Nat × Nat)}
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := { inputs := dIns, outputs := dOuts, l2 := mL2, scratch := mScr }, src1Buf := mS1, src2Buf := mS2, resBuf := mR }, donations := dDon }
      { prog := { inputs := mIns, outputs := mOuts, l2 := mL2, scratch := mScr }, src1Buf := mS1, src2Buf := mS2, resBuf := mR })
    (l2' : Surface UInt16)
    (s1' s2' r' : Nat → Option (Nat → Nat → Nat → Option UInt16)) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := { inputs := dIns, outputs := dOuts, l2 := l2', scratch := mScr }, src1Buf := s1', src2Buf := s2', resBuf := r' }, donations := dDon }
      { prog := { inputs := mIns, outputs := mOuts, l2 := l2', scratch := mScr }, src1Buf := s1', src2Buf := s2', resBuf := r' } :=
  { donEq := hSim.donEq, l2Eq := rfl, scratchEq := rfl
    src1Eq := rfl, src2Eq := rfl, resEq := rfl
    inSzM := hSim.inSzM, inSzD := hSim.inSzD
    inSurfM := hSim.inSurfM, inSurfD := hSim.inSurfD
    inAgreeNe := hSim.inAgreeNe, inAgreeBefore := hSim.inAgreeBefore
    inInitVal := hSim.inInitVal, outShape := hSim.outShape }

private theorem donSim_ite_raw
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop} {Q : Prop}
    {dIns dOuts mIns mOuts : Array (ValidatedSurface × Surface UInt16)}
    {mL2 mScr : Surface UInt16}
    {mS1 mS2 mR : Nat → Option (Nat → Nat → Nat → Option UInt16)}
    {dDon : List (Nat × Nat)}
    {c : Bool} {l2' : Surface UInt16}
    {s1' s2' r' : Nat → Option (Nat → Nat → Nat → Option UInt16)}
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := { inputs := dIns, outputs := dOuts, l2 := mL2, scratch := mScr }, src1Buf := mS1, src2Buf := mS2, resBuf := mR }, donations := dDon }
      { prog := { inputs := mIns, outputs := mOuts, l2 := mL2, scratch := mScr }, src1Buf := mS1, src2Buf := mS2, resBuf := mR }) :
    match (if c = true then (Except.error microOpErr : Except String MicroProgState)
           else Except.ok { prog := { inputs := mIns, outputs := mOuts, l2 := l2', scratch := mScr }, src1Buf := s1', src2Buf := s2', resBuf := r' }) with
    | .error e =>
      ((if c = true then (Except.error microOpErr : Except String MicroProgState)
        else Except.ok { prog := { inputs := dIns, outputs := dOuts, l2 := l2', scratch := mScr }, src1Buf := s1', src2Buf := s2', resBuf := r' }) >>= fun base' =>
        pure ({ base := base', donations := dDon } : DonatedMicroState)) = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        ((if c = true then (Except.error microOpErr : Except String MicroProgState)
          else Except.ok { prog := { inputs := dIns, outputs := dOuts, l2 := l2', scratch := mScr }, src1Buf := s1', src2Buf := s2', resBuf := r' }) >>= fun base' =>
          pure ({ base := base', donations := dDon } : DonatedMicroState)) = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  cases c with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    exact ⟨_, outWritten, W, rfl, donSim_preserve_raw hSim _ _ _ _, fun h => .inl h⟩

private theorem donSim_ok_raw
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop} {Q : Prop}
    {dIns dOuts mIns mOuts : Array (ValidatedSurface × Surface UInt16)}
    {mL2 mScr : Surface UInt16}
    {mS1 mS2 mR : Nat → Option (Nat → Nat → Nat → Option UInt16)}
    {dDon : List (Nat × Nat)}
    {l2' : Surface UInt16}
    {s1' s2' r' : Nat → Option (Nat → Nat → Nat → Option UInt16)}
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := { inputs := dIns, outputs := dOuts, l2 := mL2, scratch := mScr }, src1Buf := mS1, src2Buf := mS2, resBuf := mR }, donations := dDon }
      { prog := { inputs := mIns, outputs := mOuts, l2 := mL2, scratch := mScr }, src1Buf := mS1, src2Buf := mS2, resBuf := mR }) :
    ∃ d' outWritten' W',
      ((Except.ok { prog := { inputs := dIns, outputs := dOuts, l2 := l2', scratch := mScr }, src1Buf := s1', src2Buf := s2', resBuf := r' } : Except String MicroProgState) >>= fun base' =>
        pure ({ base := base', donations := dDon } : DonatedMicroState)) = .ok d' ∧
      DonSimRel ins inIdx out0 yInit outWritten' W' d'
        { prog := { inputs := mIns, outputs := mOuts, l2 := l2', scratch := mScr }, src1Buf := s1', src2Buf := s2', resBuf := r' } ∧
      (outWritten' = true → outWritten = true ∨ Q) :=
  ⟨_, outWritten, W, rfl, donSim_preserve_raw hSim _ _ _ _, fun h => .inl h⟩

private theorem donSim_read_s1_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {t : Nat}
    {op : DecodedTaskOp} (tgt : MemTarget)
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hOp : ops[(MicroOp.s1 t).task]? = some op)
    (hTgt : opSrc1Target op = tgt)
    (hNotOut : ∀ a sp, tgt ≠ .outputSurf a sp)
    (hNoRead : outWritten = true → ¬ microReadsInputAddr ops ins[inIdx].sect.addr (.s1 t)) :
    d.base.prog.readBuf tgt = m.prog.readBuf tgt :=
  donSim_readBuf_eq hin hSim hNotOut fun hW sp hEq =>
    hNoRead hW (by unfold microReadsInputAddr; rw [hOp]; exact Or.inl ⟨sp, hTgt.trans hEq⟩)

/-- Specialization of `donSim_r_generic` for `ProgState.writeBuf` (shared across 6 `DecodedTaskOp` kinds). -/
private theorem donSim_r_writeBuf_of_op
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t c h w : Nat} {op : DecodedTaskOp} {dst : MemRegion}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hOp : ops[(MicroOp.r t).task]? = some op)
    (hDst : opDstTarget op = dst.target) :
    let stepM : Except String MicroProgState :=
      match dst.target with
      | .l2 => .ok m
      | tgt =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match m.prog.writeBuf tgt dst.port c h w outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match dst.target with
        | .l2 => .ok d.base
        | tgt =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal =>
            match d.base.prog.writeBuf tgt dst.port c h w outVal with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ microWritesOutputAddr ops out0.sect.addr (.r t)) :=
  donSim_r_generic (t := t) (tgt := dst.target)
    (Q := microWritesOutputAddr ops out0.sect.addr (.r t))
    (fun st tgt' v => st.writeBuf tgt' dst.port c h w v)
    (fun v buf => writeRegion buf dst.port c h w (dst.port.extent c h w) v)
    ((dst.port.base + dst.port.extent c h w) / 2)
    (fun i => dst.port.coordOf c h w (2 * i))
    (fun i => dst.port.inWrittenRow c h w (dst.port.extent c h w) (2 * i))
    (fun v x => v x.1 x.2.1 x.2.2)
    hin hSim
    (fun outVal buf => by unfold writeRegion; congr 1; funext i; cases dst.port.coordOf c h w (2 * i.val) <;> rfl)
    (fun _ _ => rfl)
    fun ⟨sp, hEq⟩ => by unfold microWritesOutputAddr; rw [hOp]; exact ⟨sp, hDst.trans hEq⟩

private theorem opWf_src1_noOut : ∀ {op : DecodedTaskOp}, DecodedTaskOpWf op →
    ∀ a sp, opSrc1Target op ≠ .outputSurf a sp
  | .oneSrc .., hWf => hWf.2.2.2.2.2.2.2.2.2.2.2.1
  | .twoSrc .., hWf => hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | .neConv .., hWf | .pePool .., hWf | .nePool .., hWf => hWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  | .peReduce .., hWf => hWf.2.2.2.2.2.2.2.2.2.2.2.1
  | .neChannelReduce .., hWf => hWf.2.2.2.2.2.2.2.2.2.1
  | .neView .., hWf => hWf.2.2.2.2.2.2.2.2.2.2.1
  | .neMatmul .., hWf => hWf.2.2.2.2.2.2.2.2.2.2.2.2.1

private def donSingleSrcStep (cin hin win cout hout wout : Nat)
    (src dst : MemRegion) (srcStage? dstStage? : Option L2Range)
    (mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)) :
    MicroOp → MicroProgState → Except String MicroProgState
  | .s1 t, s => match s.prog.readBuf src.target with
    | .error _ => .error microOpErr
    | .ok srcBuf =>
      let read ch y x := if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none
      if !allCoords cin hin win (fun ch y x => (read ch y x).isSome) then .error microOpErr
      else .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }, src1Buf := fun k => if k == t then some read else s.src1Buf k }
  | .s2 _, s => .ok s
  | .c t, s => match s.src1Buf t with
    | none => .error microOpErr
    | some read => match dst.target with
      | .l2 => .ok { s with prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port cout hout wout (dst.port.extent cout hout wout) (mkOut read) } }
      | _ => .ok { s with prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }, resBuf := fun k => if k == t then some (mkOut read) else s.resBuf k }
  | .r t, s => match dst.target with
    | .l2 => .ok s
    | tgt => match s.resBuf t with
      | none => .error microOpErr
      | some outVal => match s.prog.writeBuf tgt dst.port cout hout wout outVal with
        | .error _ => .error microOpErr | .ok prog' => .ok { s with prog := prog' }

private theorem donSim_step_singleSrc
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {op : DecodedTaskOp} {opM : MicroOp}
    (cin hin' win cout hout wout : Nat) {src dst : MemRegion} (srcStage? dstStage? : Option L2Range)
    {mkOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16)}
    {dIns dOuts mIns mOuts : Array (ValidatedSurface × Surface UInt16)} {dL2 dScr : Surface UInt16}
    {dS1 dS2 dR : Nat → Option (Nat → Nat → Nat → Option UInt16)} {dDon : List (Nat × Nat)}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := { inputs := dIns, outputs := dOuts, l2 := dL2, scratch := dScr }, src1Buf := dS1, src2Buf := dS2, resBuf := dR }, donations := dDon }
      { prog := { inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr }, src1Buf := dS1, src2Buf := dS2, resBuf := dR })
    (hOp : ops[opM.task]? = some op) (hSrcTgt : opSrc1Target op = src.target) (hDstTgt : opDstTarget op = dst.target)
    (hSrcNoOut : ∀ a sp, src.target ≠ .outputSurf a sp)
    (hNoRead : outWritten = true → ¬ microReadsInputAddr ops ins[inIdx].sect.addr opM)
    (hEq : ∀ s, machineMicroStep ops opM s = donSingleSrcStep cin hin' win cout hout wout src dst srcStage? dstStage? mkOut opM s) :
    match machineMicroStep ops opM { prog := { inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr }, src1Buf := dS1, src2Buf := dS2, resBuf := dR } with
    | .error e => donatedMicroStep ops opM { base := { prog := { inputs := dIns, outputs := dOuts, l2 := dL2, scratch := dScr }, src1Buf := dS1, src2Buf := dS2, resBuf := dR }, donations := dDon } = .error e
    | .ok m' =>
      ∃ d' outWritten' W', donatedMicroStep ops opM { base := { prog := { inputs := dIns, outputs := dOuts, l2 := dL2, scratch := dScr }, src1Buf := dS1, src2Buf := dS2, resBuf := dR }, donations := dDon } = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧ (outWritten' = true → outWritten = true ∨ microWritesOutputAddr ops out0.sect.addr opM) := by
  unfold donatedMicroStep; rw [hEq, hEq]
  cases opM with
  | s1 t =>
    dsimp only [donSingleSrcStep]; rw [donSim_read_s1_step src.target hin hSim hOp hSrcTgt hSrcNoOut hNoRead]
    cases ({ inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr } : ProgState).readBuf src.target with
    | error _ => rfl | ok _ => exact donSim_ite_raw hSim
  | s2 _ => exact ⟨_, outWritten, W, rfl, hSim, fun h => .inl h⟩
  | c t => dsimp only [donSingleSrcStep]; cases dS1 t with | none => rfl | some _ => cases dst.target <;> exact donSim_ok_raw hSim
  | r t => exact donSim_r_writeBuf_of_op hin hSim hOp hDstTgt

/-- Single micro-op simulation step between `donatedMicroStep` and `machineMicroStep`. -/
private theorem donSim_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {opM : MicroOp}
    (hin : inIdx < ins.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNoRead : outWritten = true → ¬ microReadsInputAddr ops ins[inIdx].sect.addr opM) :
    match machineMicroStep ops opM m with
    | .error e => donatedMicroStep ops opM d = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        donatedMicroStep ops opM d = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ microWritesOutputAddr ops out0.sect.addr opM) := by
  rcases d with ⟨⟨⟨dIns, dOuts, dL2, dScr⟩, dS1, dS2, dR⟩, dDon⟩
  rcases m with ⟨⟨mIns, mOuts, mL2, mScr⟩, mS1, mS2, mR⟩
  have hL2 := hSim.l2Eq; have hScr := hSim.scratchEq
  have hS1 := hSim.src1Eq; have hS2 := hSim.src2Eq; have hRes := hSim.resEq
  dsimp only at hL2 hScr hS1 hS2 hRes
  subst hL2 hScr hS1 hS2 hRes
  cases hOp : ops[opM.task]? with
  | none =>
    unfold donatedMicroStep machineMicroStep; rw [hOp]
    simp only [bind, Except.bind, pure, Except.pure]
    cases opM with
    | s1 _ | s2 _ | c _ => exact ⟨_, outWritten, W, rfl, hSim, fun h => .inl h⟩
    | r _ => exact ⟨_, outWritten, W, rfl, donSim_sync_noop hin hSim, fun h => .inl h⟩
  | some op =>
    obtain ⟨hLt, hOpEq⟩ := Array.getElem?_eq_some_iff.mp hOp
    have hOpWf : DecodedTaskOpWf op := hOpEq ▸ hWf opM.task hLt
    have hSrc1NoOut := opWf_src1_noOut hOpWf
    cases op with
    | oneSrc c h w src dst srcStage? dstStage? f =>
      exact donSim_step_singleSrc c h w c h w srcStage? dstStage?
        (mkOut := fun read ch y x => if ch < c ∧ y < h ∧ x < w then (read ch y x).map f else none)
        hin hSim hOp rfl rfl hSrc1NoOut hNoRead (fun s => by unfold machineMicroStep; rw [hOp]; cases opM <;> rfl)
    | neConv cin hin' win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? hx vy =>
      exact donSim_step_singleSrc cin hin' win cout hout wout srcStage? dstStage?
        (mkOut := fun readOpt oc oy ox => if oc < cout ∧ oy < hout ∧ ox < wout then
          some (evalNeConvKernelPixel hin' win (if isDw then 1 else cin) kh kw sy sx pt pl isDw kern
            (fun ch y x => (readOpt ch y x).getD 0x0000) oc oy ox hx vy) else none)
        hin hSim hOp rfl rfl hSrc1NoOut hNoRead (fun s => by unfold machineMicroStep; rw [hOp]; cases opM <;> rfl)
    | pePool cin hin' win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
      exact donSim_step_singleSrc cin hin' win cout hout wout srcStage? dstStage?
        (mkOut := fun readOpt ch oy ox => if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalPePoolPixel hin' win kh kw sy sx pt pl kind (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox) else none)
        hin hSim hOp rfl rfl hSrc1NoOut hNoRead (fun s => by unfold machineMicroStep; rw [hOp]; cases opM <;> rfl)
    | nePool cin hin' win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
      exact donSim_step_singleSrc cin hin' win cout hout wout srcStage? dstStage?
        (mkOut := fun readOpt ch oy ox => if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalNePoolPixel hin' win kh kw sy sx pt pl kind (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox) else none)
        hin hSim hOp rfl rfl hSrc1NoOut hNoRead (fun s => by unfold machineMicroStep; rw [hOp]; cases opM <;> rfl)
    | neChannelReduce cin h w kind src dst srcStage? dstStage? =>
      exact donSim_step_singleSrc cin h w 1 h w srcStage? dstStage?
        (mkOut := fun readOpt ch oy ox => if ch < 1 ∧ oy < h ∧ ox < w then
          some (evalNeChannelReducePixel cin kind (fun c y x => (readOpt c y x).getD 0x0000) oy ox) else none)
        hin hSim hOp rfl rfl hSrc1NoOut hNoRead (fun s => by unfold machineMicroStep; rw [hOp]; cases opM <;> rfl)
    | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop =>
      unfold donatedMicroStep machineMicroStep; rw [hOp]
      cases opM with
      | s1 t =>
        dsimp only; rw [donSim_read_s1_step src1.target hin hSim hOp rfl hSrc1NoOut hNoRead]
        cases ({ inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr } : ProgState).readBuf src1.target with
        | error _ => rfl | ok _ => exact donSim_ite_raw hSim
      | s2 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by unfold microReadsInputAddr; rw [hOp]; exact ⟨sp, by rw [opSrc2Target?, hEq]⟩)]
        cases ({ inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr } : ProgState).readBuf src2.target with
        | error _ => rfl | ok _ => exact donSim_ite_raw hSim
      | c t =>
        dsimp only
        cases dS1 t with | none => rfl | some _ => cases dS2 t with | none => rfl | some _ => cases dst.target <;> exact donSim_ok_raw hSim
      | r t => exact donSim_r_writeBuf_of_op hin hSim hOp rfl
    | peReduce sN sC sH sD w kind src dst srcStage? dstStage? =>
      unfold donatedMicroStep machineMicroStep; rw [hOp]
      cases opM with
      | s1 t =>
        dsimp only; rw [donSim_read_s1_step src.target hin hSim hOp rfl hSrc1NoOut hNoRead]
        cases ({ inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr } : ProgState).readBuf src.target with
        | error _ => rfl | ok _ => exact donSim_ite_raw hSim
      | s2 _ => exact ⟨_, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t => dsimp only; cases dS1 t with | none => rfl | some _ => cases dst.target <;> exact donSim_ok_raw hSim
      | r t =>
        exact donSim_r_generic (t := t) (tgt := dst.target) (Q := microWritesOutputAddr ops out0.sect.addr (.r t))
          (fun st _ v => st.writePeRedBuf dst sN sC (fun n c => v n c 0))
          (fun v buf => writePeRedDstRegion buf dst sN sC (dst.extent sN sC) (fun n c => v n c 0))
          ((dst.base + dst.extent sN sC) / 2) (fun i => dst.coordOf sN sC (2 * i)) (fun i => dst.inWrittenRow sN sC (2 * i))
          (fun v (n, c) => v n c 0) hin hSim
          (fun _ _ => by unfold writePeRedDstRegion; congr 1; funext i; cases dst.coordOf sN sC (2 * i.val) <;> rfl)
          (fun _ _ => rfl) (fun ⟨sp, hEq⟩ => by unfold microWritesOutputAddr; rw [hOp]; exact ⟨sp, hEq⟩)
    | neView batchN c h w transposeCW src dst srcStage? dstStage? =>
      unfold donatedMicroStep machineMicroStep; rw [hOp]
      cases opM with
      | s1 t =>
        dsimp only; rw [donSim_read_s1_step src.target hin hSim hOp rfl hSrc1NoOut hNoRead]
        cases ({ inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr } : ProgState).readBuf src.target with
        | error _ => rfl | ok _ => exact donSim_ite_raw hSim
      | s2 _ => exact ⟨_, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t => dsimp only; cases dS1 t with | none => rfl | some _ => cases dst.target <;> exact donSim_ok_raw hSim
      | r t =>
        let outC := (if transposeCW = true then (w, c) else (c, w)).1
        let outW := (if transposeCW = true then (w, c) else (c, w)).2
        exact donSim_r_generic (t := t) (tgt := dst.target) (Q := microWritesOutputAddr ops out0.sect.addr (.r t))
          (fun st _ v => st.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => v (ni * outC + oc) y ox))
          (fun v buf => writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW) (fun ni oc y ox => v (ni * outC + oc) y ox))
          ((dst.base + dst.extent batchN outC h outW) / 2) (fun i => dst.coordOf batchN outC h outW (2 * i))
          (fun i => dst.inWrittenRow batchN outC h outW (2 * i)) (fun v (ni, oc, y, ox) => v (ni * outC + oc) y ox) hin hSim
          (fun _ _ => by unfold writeNeViewDstRegion; congr 1; funext i; cases dst.coordOf batchN outC h outW (2 * i.val) <;> rfl)
          (fun _ _ => rfl) (fun ⟨sp, hEq⟩ => by unfold microWritesOutputAddr; rw [hOp]; exact ⟨sp, hEq⟩)
    | neMatmul b mm k n scaleBits kern src dst srcStage? dstStage? =>
      unfold donatedMicroStep machineMicroStep; rw [hOp]
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.1 (fun hW sp hEq =>
              hNoRead hW (by unfold microReadsInputAddr; rw [hOp]; exact Or.inr ⟨sp, by rw [opKernTarget?, hEq]⟩)),
            donSim_read_s1_step src.target hin hSim hOp rfl hSrc1NoOut hNoRead]
        cases ({ inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr } : ProgState).readBuf kern.target with
        | error _ => rfl
        | ok kernBuf =>
          by_cases hAllA : (!allCoords b mm k fun bi mi ki => (if bi < b ∧ mi < mm ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).isSome) = true
          · simp only [hAllA, ↓reduceIte, bind, Except.bind]
          · simp only [hAllA]
            cases ({ inputs := mIns, outputs := mOuts, l2 := dL2, scratch := dScr } : ProgState).readBuf src.target with
            | error _ => rfl | ok _ => exact donSim_ite_raw hSim
      | s2 _ => exact ⟨_, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t => dsimp only; cases dS1 t with | none => rfl | some _ => cases dS2 t with | none => rfl | some _ => cases dst.target <;> exact donSim_ok_raw hSim
      | r t =>
        exact donSim_r_generic (t := t) (tgt := dst.target) (Q := microWritesOutputAddr ops out0.sect.addr (.r t))
          (fun st _ v => st.writeNeMatmulBuf dst b mm n v) (fun v buf => writeNeMatmulDstRegion buf dst b mm n (dst.extent b mm n) v)
          ((dst.base + dst.extent b mm n) / 2) (fun i => dst.coordOf b mm n (2 * i)) (fun i => dst.inWrittenRow b mm n (2 * i))
          (fun v (bi, mi, ni) => v bi mi ni) hin hSim
          (fun _ _ => by unfold writeNeMatmulDstRegion; congr 1; funext i; cases dst.coordOf b mm n (2 * i.val) <;> rfl)
          (fun _ _ => rfl) (fun ⟨sp, hEq⟩ => by unfold microWritesOutputAddr; rw [hOp]; exact ⟨sp, hEq⟩)

/-- Multi-step lockstep simulation along any trace `tr` satisfying `NoReadAfterWrite`. -/
private theorem donSim_trace
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    (hin : inIdx < ins.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t]) :
    ∀ (tr : List MicroOp) {outWritten : Bool} {W : Nat → Prop}
      {d : DonatedMicroState} {m mEnd : MicroProgState},
      DonSimRel ins inIdx out0 yInit outWritten W d m →
      NoReadAfterWrite ops ins[inIdx].sect.addr out0.sect.addr tr →
      (outWritten = true → ∀ mR ∈ tr, ¬ microReadsInputAddr ops ins[inIdx].sect.addr mR) →
      evalMicroTrace (machineMicroStep ops) tr m = .ok mEnd →
      ∃ dEnd outWrittenEnd WEnd,
        evalMicroTrace (donatedMicroStep ops) tr d = .ok dEnd ∧
        DonSimRel ins inIdx out0 yInit outWrittenEnd WEnd dEnd mEnd := by
  intro tr
  induction tr with
  | nil =>
    intro outWritten W d _ _ hSim _ _ hEval
    cases hEval; exact ⟨d, outWritten, W, rfl, hSim⟩
  | cons opM rest ih =>
    intro _ _ d m _ hSim hNRAW hNoRem hEval
    simp only [evalMicroTrace, bind, Except.bind] at hEval ⊢
    have hStep := donSim_step hin hWf hSim (fun hW => hNoRem hW opM (List.mem_cons_self ..))
    cases hM1 : machineMicroStep ops opM m with
    | error _ => rw [hM1] at hEval; cases hEval
    | ok m1 =>
      rw [hM1] at hEval hStep
      rcases hStep with ⟨d1, outWritten1, W1, hD1, hSim1, hImp1⟩
      rw [hD1]
      have hNRAWRest : NoReadAfterWrite ops ins[inIdx].sect.addr out0.sect.addr rest :=
        fun trPre trSuf mW hEq => hNRAW (opM :: trPre) trSuf mW (by rw [List.cons_append, hEq])
      have hNoRem1 : outWritten1 = true → ∀ mR ∈ rest, ¬ microReadsInputAddr ops ins[inIdx].sect.addr mR := by
        intro hW1 mR hInRest
        rcases hImp1 hW1 with hW0 | hWriteOp
        · exact hNoRem hW0 mR (List.mem_cons_of_mem _ hInRest)
        · exact hNRAW [] rest opM rfl hWriteOp mR hInRest
      exact ih hSim1 hNRAWRest hNoRem1 hEval

-- ============================================================================
-- 7. Helper: `surfaceOf` Is `none` Outside Valid Coordinates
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
      have hNRAW := donated_no_read_after_write hOpsFpsSz hWf hFp hAllHB hTr
      obtain ⟨dEnd, _, WEnd, hEvalD, hSimEnd⟩ :=
        donSim_trace hin hWf tr hSim0 hNRAW (fun hF => by cases hF) hEvalM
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
      ∀ (ii : Fin desc.inputs.size)
        (ch : Fin desc.inputs[ii].dims.c) (r : Fin desc.inputs[ii].dims.h)
        (col : Fin desc.inputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col)
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    ∃ yHwx,
      Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[yHwx] ∧
      runProgramConcurrent hwx info (desc.inputSurfaces xs) tr = .ok #[yHwx] ∧
      runProgramConcurrentDonated hwx info aneIn.donations.toList (desc.inputSurfaces xs) tr = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  obtain ⟨yHwx, hRun, hElems⟩ := validateMultiDagHwx_sound aneIn hwx info true desc hDesc hMulti xs hInputsNorm
  have hCellNone : ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.inputSurfaces xs)[inIdx]!.getD idx none = none := by
    intro inIdx outIdx hMem idx hNone
    rcases validateDonationsHwxRaw_elim hDon hVer with ⟨hEmpty, _⟩ | hSingle
    · rw [hEmpty] at hMem; cases hMem
    · rcases hSingle with ⟨desc', inIdx', hDesc', _, hDonList, _, _, _,
        _, hinD', _, houtD', _, hDimsEq, _⟩
      rw [hDesc] at hDesc'; cases hDesc'
      rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      have hSurfAt : (desc.inputSurfaces xs)[inIdx]! = surfaceOf desc.inputs[inIdx].dims (xs ⟨inIdx, hinD'⟩) := by
        rw [getElem!_pos _ _ (by rw [MultiDagAneDesc.inputSurfaces, Array.size_ofFn]; exact hinD')]
        unfold MultiDagAneDesc.inputSurfaces
        exact Array.getElem_ofFn _
      rw [hSurfAt]
      have hDef : ∀ (ch : Fin desc.outputs[0].dims.c) (r : Fin desc.outputs[0].dims.h)
          (col : Fin desc.outputs[0].dims.w), (elem desc.outputs[0].dims yHwx ch r col).isSome = true := by
        intro ch r col
        have hE := hElems ⟨0, houtD'⟩ ch r col
        rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
        exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
      have hDefIn : ∀ (ch : Fin desc.inputs[inIdx].dims.c) (r : Fin desc.inputs[inIdx].dims.h)
          (col : Fin desc.inputs[inIdx].dims.w),
          (elem desc.inputs[inIdx].dims yHwx ch r col).isSome = true := by
        rw [hDimsEq]; exact hDef
      exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone
  obtain ⟨hConc, hDonRun⟩ :=
    runProgramConcurrentDonated_eq_runProgram hDon hVer hRun hCellNone hTr hDone
  exact ⟨yHwx, hRun, hConc, hDonRun, hElems⟩

end Vane.Proofs
