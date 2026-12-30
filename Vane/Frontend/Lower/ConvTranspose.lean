module

public import Vane.Frontend.Lower.Views

@[expose] public section

/-!
# Pure CoreIR ConvTranspose 1D/2D, Deinterleave1D, and Dilated Conv1D builders.
-/

namespace Vane.Frontend.Lower

open Vane.IR
open Vane.Spec

/-- Validate 2D `ConvTranspose` attributes and extract `(sy, sx, opY, opX, padY?, padX?,
    outShapeY?, outShapeX?)`. -/
def validateConvTranspose2DAttrs (attrs : OnnxConvTransposeAttrs)
    (cin cout kH kW groups : Nat) (bTv? : Option (TensorVal UInt16)) :
    Except String (Nat × Nat × Nat × Nat × Option (Nat × Nat) × Option (Nat × Nat) ×
      Option Nat × Option Nat) :=
  (match attrs.kernelShape? with
   | none => Except.ok ()
   | some ks =>
     match ks.toList with
     | [khA, kwA] =>
       if khA != (kH : Int) || kwA != (kW : Int) then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D kernel_shape [{khA}, {kwA}] != [{kH}, {kW}]"
       else Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D kernel_shape expected 2 ints, got {ks.size}") >>= fun () =>
  (match attrs.dilations? with
   | none => Except.ok ()
   | some ds =>
     match ds.toList with
     | [1, 1] => Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D unsupported dilations {ds.toList} (only [1, 1] supported)") >>= fun () =>
  (if cout == 0 || cout > 65535 then
     Except.error s!"lowerOnnxToCore: ConvTranspose 2D output channels {cout} out of range 1..65535"
   else Except.ok ()) >>= fun () =>
  (if !(groups == 1 || (groups == cin && cout == cin)) then
     Except.error s!"lowerOnnxToCore: ConvTranspose 2D unsupported group={groups} for cin={cin} cout={cout}"
   else Except.ok ()) >>= fun () =>
  (match bTv? with
   | none => Except.ok ()
   | some b =>
     if b.shape != [cout] then
       Except.error s!"lowerOnnxToCore: ConvTranspose 2D bias shape {b.shape} != [{cout}]"
     else Except.ok ()) >>= fun () =>
  (match attrs.strides? with
   | none => Except.ok (1, 1)
   | some st =>
     match st.toList with
     | [s0, s1] =>
       if (s0 != 1 && s0 != 2) || (s1 != 1 && s1 != 2) then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D unsupported strides [{s0}, {s1}] (only 1 or 2 supported)"
       else Except.ok (s0.toNat, s1.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D strides expected 2 ints, got {st.size}") >>= fun (sy, sx) =>
  (match attrs.outputPadding? with
   | none => Except.ok (0, 0)
   | some op =>
     match op.toList with
     | [o0, o1] =>
       if o0 < 0 || o1 < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D negative output_padding [{o0}, {o1}]"
       else Except.ok (o0.toNat, o1.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D output_padding expected 2 ints, got {op.size}") >>= fun (opY, opX) =>
  (match attrs.pads? with
   | none => Except.ok (none, none)
   | some ps =>
     match ps.toList with
     | [pt, pl, pb, pr] =>
       if pt < 0 || pl < 0 || pb < 0 || pr < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D negative pads [{pt}, {pl}, {pb}, {pr}]"
       else Except.ok (some (pt.toNat, pb.toNat), some (pl.toNat, pr.toNat))
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D pads expected 4 ints, got {ps.size}") >>= fun (padY?, padX?) =>
  (match attrs.outputShape? with
   | none => Except.ok (none, none)
   | some os =>
     match os.toList with
     | [oh, ow] =>
       if oh <= 0 || ow <= 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 2D non-positive output_shape [{oh}, {ow}]"
       else Except.ok (some oh.toNat, some ow.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 2D output_shape expected 2 ints, got {os.size}") >>= fun (outShapeY?, outShapeX?) =>
  Except.ok (sy, sx, opY, opX, padY?, padX?, outShapeY?, outShapeX?)

/-- Lower ONNX 2D `ConvTranspose` (`[1, Cin, Hin, Win]`, weight `[Cin, Cout/g, kH, kW]`, optional
    bias `[Cout]`) into exact polyphase `CoreOp.phaseConv` (+ optional trailing `.slice`),
    matching `evalOnnxConvTranspose2D` bit-for-bit. -/
def lowerConvTranspose2D (baseName : String) (attrs : OnnxConvTransposeAttrs)
    (xVid : ValueId) (xShape : List Nat) (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16))
    (nextVid : Nat) : Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  match xShape, wTv.shape with
  | [1, cin, hin, win], [cinW, coutPerG, kH, kW] =>
    if cin == 0 || hin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kH == 0 || kW == 0 then
      throw s!"lowerOnnxToCore: ConvTranspose 2D non-positive dims x={xShape} w={wTv.shape}"
    if cin > 65535 || hin > 65535 || win > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 2D input dims exceed 65535 x={xShape}"
    if cinW != cin then
      throw s!"lowerOnnxToCore: ConvTranspose 2D weight dim 0 ({cinW}) != input channels ({cin})"
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    let (sy, sx, opY, opX, padY?, padX?, outShapeY?, outShapeX?) ←
      validateConvTranspose2DAttrs attrs cin cout kH kW groups bTv?
    let (outH, pT_orig, _) ← resolveOnnxConvTransposeAxisGeom "H" attrs.autoPad hin kH sy opY padY? outShapeY?
    let (outW, pL_orig, _) ← resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? outShapeX?
    if outH > 65535 || outW > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 2D output dims ({outH}, {outW}) exceed 65535"
    let (kFy, pTF, pBF, qConvY) ← resolveConvTransposePolyphaseAxis "H" hin kH sy pT_orig outH 16
    let (kFx0, pLF0, pRF0, qConvX) ← resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 8
    let isDw := groups == cin && cout == cin && cin > 1
    let (kFx, pLF, pRF) :=
      if isDw && kFy == 1 && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
    let cinWPhase := if isDw then 1 else cin
    let wPhase := mkConvTranspose2DPhaseWeight cout cinWPhase kH kW sy sx pT_orig pL_orig kFy kFx pTF pLF isDw wTv
    let bPhase? := bTv?.map (expandConvTransposeBias cout (sy * sx))
    let phaseH := qConvY * sy
    let phaseW := qConvX * sx
    let wVid := nextVid
    let wNd : IRNode CoreOp := {
      name := s!"{baseName}_w"
      op := .const (.fp16 (tensorValToFp16Bytes wPhase))
      inputs := #[]
      outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
    }
    let (nv1, pcIns, wbNds) :=
      match bPhase? with
      | none => (nextVid + 1, #[xVid, wVid], [wNd])
      | some bPhase =>
        let bVid := nextVid + 1
        let bNd : IRNode CoreOp := {
          name := s!"{baseName}_b"
          op := .const (.fp16 (tensorValToFp16Bytes bPhase))
          inputs := #[]
          outputs := #[(bVid, { shape := bPhase.shape.toArray, dtype := .fp16 })]
        }
        (nextVid + 2, #[xVid, wVid, bVid], [wNd, bNd])
    let fullVid := nv1
    let pcNd : IRNode CoreOp := {
      name := if phaseH == outH && phaseW == outW then baseName else s!"{baseName}_pc"
      op := .phaseConv kFy kFx 1 1 #[pTF, pLF, pBF, pRF] groups sx sy false bPhase?.isSome .none
      inputs := pcIns
      outputs := #[(fullVid, { shape := #[1, cout, phaseH, phaseW], dtype := .fp16 })]
    }
    if phaseH == outH && phaseW == outW then
      pure (nv1 + 1, fullVid, [1, cout, outH, outW], wbNds ++ [pcNd])
    else
      let outVid := nv1 + 1
      let slNd : IRNode CoreOp := {
        name := baseName
        op := .slice #[0, 0, 0, 0] #[1, cout, outH, outW] #[1, 1, 1, 1]
        inputs := #[fullVid]
        outputs := #[(outVid, { shape := #[1, cout, outH, outW], dtype := .fp16 })]
      }
      pure (nv1 + 2, outVid, [1, cout, outH, outW], wbNds ++ [pcNd, slNd])
  | _, _ =>
    throw s!"lowerOnnxToCore: ConvTranspose 2D expects 4D input and weight, got x={xShape} w={wTv.shape}"

/-- Validate 1D `ConvTranspose` attributes and extract `(sx, opX, padX?, outShapeX?)`. -/
def validateConvTranspose1DAttrs (attrs : OnnxConvTransposeAttrs)
    (cin cout kW groups : Nat) (bTv? : Option (TensorVal UInt16)) :
    Except String (Nat × Nat × Option (Nat × Nat) × Option Nat) :=
  (match attrs.kernelShape? with
   | none => Except.ok ()
   | some ks =>
     match ks.toList with
     | [kwA] =>
       if kwA != (kW : Int) then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D kernel_shape [{kwA}] != [{kW}]"
       else Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D kernel_shape expected 1 int, got {ks.size}") >>= fun () =>
  (match attrs.dilations? with
   | none => Except.ok ()
   | some ds =>
     match ds.toList with
     | [1] => Except.ok ()
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D unsupported dilations {ds.toList} (only [1] supported)") >>= fun () =>
  (if cout == 0 || cout > 65535 then
     Except.error s!"lowerOnnxToCore: ConvTranspose 1D output channels {cout} out of range 1..65535"
   else Except.ok ()) >>= fun () =>
  (if !(groups == 1 || (groups == cin && cout == cin)) then
     Except.error s!"lowerOnnxToCore: ConvTranspose 1D unsupported group={groups} for cin={cin} cout={cout}"
   else Except.ok ()) >>= fun () =>
  (match bTv? with
   | none => Except.ok ()
   | some b =>
     if b.shape != [cout] then
       Except.error s!"lowerOnnxToCore: ConvTranspose 1D bias shape {b.shape} != [{cout}]"
     else Except.ok ()) >>= fun () =>
  (match attrs.strides? with
   | none => Except.ok 1
   | some st =>
     match st.toList with
     | [s0] =>
       if s0 <= 0 || s0 > 128 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D unsupported stride [{s0}] (expected 1..128)"
       else Except.ok s0.toNat
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D strides expected 1 int, got {st.size}") >>= fun sx =>
  (match attrs.outputPadding? with
   | none => Except.ok 0
   | some op =>
     match op.toList with
     | [o0] =>
       if o0 < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D negative output_padding [{o0}]"
       else Except.ok o0.toNat
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D output_padding expected 1 int, got {op.size}") >>= fun opX =>
  (match attrs.pads? with
   | none => Except.ok none
   | some ps =>
     match ps.toList with
     | [pl, pr] =>
       if pl < 0 || pr < 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D negative pads [{pl}, {pr}]"
       else Except.ok (some (pl.toNat, pr.toNat))
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D pads expected 2 ints, got {ps.size}") >>= fun padX? =>
  (match attrs.outputShape? with
   | none => Except.ok none
   | some os =>
     match os.toList with
     | [ow] =>
       if ow <= 0 then
         Except.error s!"lowerOnnxToCore: ConvTranspose 1D non-positive output_shape [{ow}]"
       else Except.ok (some ow.toNat)
     | _ => Except.error s!"lowerOnnxToCore: ConvTranspose 1D output_shape expected 1 int, got {os.size}") >>= fun outShapeX? =>
  Except.ok (sx, opX, padX?, outShapeX?)

/-- C-as-W contiguous phase interleave `[1, cout, sx, qConvX] → [1, cout, outW]` (`outW ≤ qConvX * sx`)
    when `cout % 32 == 0`, `cout ≤ 512`, and `qConvX * sx ≤ 32000`:
    `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, qConvX, sx, cout]`, exact `rowStride = 2 * cout`)
    → single-task `.reshape #[1, qConvX * sx, 1, cout]`
    → optional aliasable C-slice `[0, outW)`
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, cout, 1, outW]`)
    → zero-copy `.reshape #[1, cout, outW]`. -/
def emitPhaseInterleaveCasW (baseName : String) (inVid : ValueId)
    (cout sx qConvX outW nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let phaseW := qConvX * sx
  let (nv1, vTr1, tr1Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw1" inVid cout sx qConvX qConvX sx #[0, 3, 2, 1] nextVid
  let vFlat := nv1
  let rFlatNd : IRNode CoreOp := {
    name := s!"{baseName}_cwf"
    op := .reshape #[1, phaseW, 1, cout]
    inputs := #[vTr1]
    outputs := #[(vFlat, { shape := #[1, phaseW, 1, cout], dtype := .fp16 })]
  }
  let (nv2, vTrim, trimNds) :=
    if phaseW == outW then
      (nv1 + 1, vFlat, [])
    else
      let slVid := nv1 + 1
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_cwsl"
        op := .slice #[0, 0, 0, 0] #[1, outW, 1, cout] #[1, 1, 1, 1]
        inputs := #[vFlat]
        outputs := #[(slVid, { shape := #[1, outW, 1, cout], dtype := .fp16 })]
      }
      (nv1 + 2, slVid, [slNd])
  let (nv3, v4d, tr2Nds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw2" vTrim outW 1 cout cout 1 #[0, 3, 2, 1] nv2
  let outVid := nv3
  let rOutNd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, cout, outW]
    inputs := #[v4d]
    outputs := #[(outVid, { shape := #[1, cout, outW], dtype := .fp16 })]
  }
  (nv3 + 1, outVid, tr1Nds ++ [rFlatNd] ++ trimNds ++ tr2Nds ++ [rOutNd])

/-- Lower ONNX 1D `ConvTranspose` (`[1, Cin, Win]`, weight `[Cin, Cout/g, kW]`, optional bias
    `[Cout]`) across all 3 polyphase branches (`sx ∈ {1, 2}` with `kFx ≤ 8`, `sx ∈ {1, 2}` with
    `9 ≤ kFx ≤ 16`, and dense `3 ≤ sx ≤ 128`), matching `evalOnnxConvTranspose1D` bit-for-bit. -/
def lowerConvTranspose1D (baseName : String) (attrs : OnnxConvTransposeAttrs)
    (xVid : ValueId) (xShape : List Nat) (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16))
    (nextVid : Nat) : Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  match xShape, wTv.shape with
  | [1, cin, win], [cinW, coutPerG, kW] =>
    if cin == 0 || win == 0 || cinW == 0 || coutPerG == 0 || kW == 0 then
      throw s!"lowerOnnxToCore: ConvTranspose 1D non-positive dims x={xShape} w={wTv.shape}"
    if cin > 65535 || win > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 1D input dims exceed 65535 x={xShape}"
    if cinW != cin then
      throw s!"lowerOnnxToCore: ConvTranspose 1D weight dim 0 ({cinW}) != input channels ({cin})"
    let groups := attrs.group?.getD 1
    let cout := coutPerG * groups
    let (sx, opX, padX?, outShapeX?) ←
      validateConvTranspose1DAttrs attrs cin cout kW groups bTv?
    let (outW, pL_orig, _) ← resolveOnnxConvTransposeAxisGeom "W" attrs.autoPad win kW sx opX padX? outShapeX?
    if outW > 65535 then
      throw s!"lowerOnnxToCore: ConvTranspose 1D output width {outW} exceeds 65535"
    let (kFx0, pLF0, pRF0, qConvX) ← resolveConvTransposePolyphaseAxis "W" win kW sx pL_orig outW 16
    let isDw := groups == cin && cout == cin && cin > 1
    if sx == 1 || sx == 2 then
      let (kFx, pLF, pRF) := if isDw && kFx0 == 1 then (3, 1, 1) else (kFx0, pLF0, pRF0)
      let cinWPhase := if isDw then 1 else cin
      let bPhase? := bTv?.map (expandConvTransposeBias cout sx)
      let phaseW := qConvX * sx
      if kFx <= 8 then
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw false wTv
        let wVid := nextVid
        let wNd : IRNode CoreOp := {
          name := s!"{baseName}_w"
          op := .const (.fp16 (tensorValToFp16Bytes wPhase))
          inputs := #[]
          outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
        }
        let (nv1, pcIns, wbNds) :=
          match bPhase? with
          | none => (nextVid + 1, #[xVid, wVid], [wNd])
          | some bPhase =>
            let bVid := nextVid + 1
            let bNd : IRNode CoreOp := {
              name := s!"{baseName}_b"
              op := .const (.fp16 (tensorValToFp16Bytes bPhase))
              inputs := #[]
              outputs := #[(bVid, { shape := bPhase.shape.toArray, dtype := .fp16 })]
            }
            (nextVid + 2, #[xVid, wVid, bVid], [wNd, bNd])
        let fullVid := nv1
        let pcNd : IRNode CoreOp := {
          name := if phaseW == outW then baseName else s!"{baseName}_pc"
          op := .phaseConv 1 kFx 1 1 #[0, pLF, 0, pRF] groups sx 1 false bPhase?.isSome .none
          inputs := pcIns
          outputs := #[(fullVid, { shape := #[1, cout, phaseW], dtype := .fp16 })]
        }
        if phaseW == outW then
          pure (nv1 + 1, fullVid, [1, cout, outW], wbNds ++ [pcNd])
        else
          let outVid := nv1 + 1
          let slNd : IRNode CoreOp := {
            name := baseName
            op := .slice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1]
            inputs := #[fullVid]
            outputs := #[(outVid, { shape := #[1, cout, outW], dtype := .fp16 })]
          }
          pure (nv1 + 2, outVid, [1, cout, outW], wbNds ++ [pcNd, slNd])
      else
        let x4Vid := nextVid
        let xTVid := nextVid + 1
        let x4Nd : IRNode CoreOp := {
          name := s!"{baseName}_x4"
          op := .reshape #[1, cin, 1, win]
          inputs := #[xVid]
          outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
        }
        let xTNd : IRNode CoreOp := {
          name := s!"{baseName}_xt"
          op := .transpose #[0, 1, 3, 2]
          inputs := #[x4Vid]
          outputs := #[(xTVid, { shape := #[1, cin, win, 1], dtype := .fp16 })]
        }
        let wPhase := mkConvTranspose1DPhaseWeight cout cinWPhase kW sx pL_orig kFx pLF isDw true wTv
        let wVid := nextVid + 2
        let wNd : IRNode CoreOp := {
          name := s!"{baseName}_w"
          op := .const (.fp16 (tensorValToFp16Bytes wPhase))
          inputs := #[]
          outputs := #[(wVid, { shape := wPhase.shape.toArray, dtype := .fp16 })]
        }
        let (nv1, pcIns, wbNds) :=
          match bPhase? with
          | none => (nextVid + 3, #[xTVid, wVid], [x4Nd, xTNd, wNd])
          | some bPhase =>
            let bVid := nextVid + 3
            let bNd : IRNode CoreOp := {
              name := s!"{baseName}_b"
              op := .const (.fp16 (tensorValToFp16Bytes bPhase))
              inputs := #[]
              outputs := #[(bVid, { shape := bPhase.shape.toArray, dtype := .fp16 })]
            }
            (nextVid + 4, #[xTVid, wVid, bVid], [x4Nd, xTNd, wNd, bNd])
        let yTFullVid := nv1
        let pcNd : IRNode CoreOp := {
          name := s!"{baseName}_pc"
          op := .phaseConv kFx 1 1 1 #[pLF, 0, pRF, 0] groups 1 sx false bPhase?.isSome .none
          inputs := pcIns
          outputs := #[(yTFullVid, { shape := #[1, cout, phaseW, 1], dtype := .fp16 })]
        }
        let (nv2, yTSlVid, slNds) :=
          if phaseW == outW then
            (nv1 + 1, yTFullVid, [])
          else
            let sVid := nv1 + 1
            let sNd : IRNode CoreOp := {
              name := s!"{baseName}_hsl"
              op := .slice #[0, 0, 0, 0] #[1, cout, outW, 1] #[1, 1, 1, 1]
              inputs := #[yTFullVid]
              outputs := #[(sVid, { shape := #[1, cout, outW, 1], dtype := .fp16 })]
            }
            (nv1 + 2, sVid, [sNd])
        let (nv3, y4Vid, y4Nds) :=
          emitChunkedTransposeHW s!"{baseName}_yt" yTSlVid cout outW 1 nv2
        let y3Vid := nv3
        let y3Nd : IRNode CoreOp := {
          name := baseName
          op := .reshape #[1, cout, outW]
          inputs := #[y4Vid]
          outputs := #[(y3Vid, { shape := #[1, cout, outW], dtype := .fp16 })]
        }
        pure (nv3 + 1, y3Vid, [1, cout, outW], wbNds ++ [pcNd] ++ slNds ++ y4Nds ++ [y3Nd])
    else
      if groups != 1 then
        throw s!"lowerOnnxToCore: ConvTranspose 1D stride={sx} > 2 requires group=1, got {groups}"
      let coutExp := cout * sx
      if coutExp > 65535 then
        throw s!"lowerOnnxToCore: ConvTranspose 1D expanded channels {coutExp} exceed 65535"
      let x4Vid := nextVid
      let x4Nd : IRNode CoreOp := {
        name := s!"{baseName}_x4"
        op := .reshape #[1, cin, 1, win]
        inputs := #[xVid]
        outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
      }
      let bExp? := bTv?.map (expandConvTransposeBias cout sx)
      let (nvConv, yConv4Vid, convNds) :=
        if kFx0 <= 8 then
          let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false false wTv
          let wVid := nextVid + 1
          let wNd : IRNode CoreOp := {
            name := s!"{baseName}_w"
            op := .const (.fp16 (tensorValToFp16Bytes wExp))
            inputs := #[]
            outputs := #[(wVid, { shape := wExp.shape.toArray, dtype := .fp16 })]
          }
          let (nvW, cIns, wbNds) :=
            match bExp? with
            | none => (nextVid + 2, #[x4Vid, wVid], [x4Nd, wNd])
            | some bExp =>
              let bVid := nextVid + 2
              let bNd : IRNode CoreOp := {
                name := s!"{baseName}_b"
                op := .const (.fp16 (tensorValToFp16Bytes bExp))
                inputs := #[]
                outputs := #[(bVid, { shape := bExp.shape.toArray, dtype := .fp16 })]
              }
              (nextVid + 3, #[x4Vid, wVid, bVid], [x4Nd, wNd, bNd])
          let cVid := nvW
          let cNd : IRNode CoreOp := {
            name := s!"{baseName}_conv"
            op := .conv 1 kFx0 1 1 #[0, pLF0, 0, pRF0] 1 bExp?.isSome .none
            inputs := cIns
            outputs := #[(cVid, { shape := #[1, coutExp, 1, qConvX], dtype := .fp16 })]
          }
          (nvW + 1, cVid, wbNds ++ [cNd])
        else
          let xTVid := nextVid + 1
          let xTNd : IRNode CoreOp := {
            name := s!"{baseName}_xt"
            op := .transpose #[0, 1, 3, 2]
            inputs := #[x4Vid]
            outputs := #[(xTVid, { shape := #[1, cin, win, 1], dtype := .fp16 })]
          }
          let wExp := mkConvTranspose1DPhaseWeight cout cin kW sx pL_orig kFx0 pLF0 false true wTv
          let wVid := nextVid + 2
          let wNd : IRNode CoreOp := {
            name := s!"{baseName}_w"
            op := .const (.fp16 (tensorValToFp16Bytes wExp))
            inputs := #[]
            outputs := #[(wVid, { shape := wExp.shape.toArray, dtype := .fp16 })]
          }
          let (nvW, cIns, wbNds) :=
            match bExp? with
            | none => (nextVid + 3, #[xTVid, wVid], [x4Nd, xTNd, wNd])
            | some bExp =>
              let bVid := nextVid + 3
              let bNd : IRNode CoreOp := {
                name := s!"{baseName}_b"
                op := .const (.fp16 (tensorValToFp16Bytes bExp))
                inputs := #[]
                outputs := #[(bVid, { shape := bExp.shape.toArray, dtype := .fp16 })]
              }
              (nextVid + 4, #[xTVid, wVid, bVid], [x4Nd, xTNd, wNd, bNd])
          let yTVid := nvW
          let cNd : IRNode CoreOp := {
            name := s!"{baseName}_conv"
            op := .conv kFx0 1 1 1 #[pLF0, 0, pRF0, 0] 1 bExp?.isSome .none
            inputs := cIns
            outputs := #[(yTVid, { shape := #[1, coutExp, qConvX, 1], dtype := .fp16 })]
          }
          let (nvTr, ycVid, trBackNds) :=
            emitChunkedTransposeHW s!"{baseName}_ct" yTVid coutExp qConvX 1 (nvW + 1)
          (nvTr, ycVid, wbNds ++ [cNd] ++ trBackNds)
      let phaseW := qConvX * sx
      let y4PhVid := nvConv
      let y4PhNd : IRNode CoreOp := {
        name := s!"{baseName}_ph_r"
        op := .reshape #[1, cout, sx, qConvX]
        inputs := #[yConv4Vid]
        outputs := #[(y4PhVid, { shape := #[1, cout, sx, qConvX], dtype := .fp16 })]
      }
      if cout % 32 == 0 && cout <= 512 && phaseW <= 32000 then
        let (nvOut, outVid, interNds) :=
          emitPhaseInterleaveCasW baseName y4PhVid cout sx qConvX outW (nvConv + 1)
        pure (nvOut, outVid, [1, cout, outW], convNds ++ [y4PhNd] ++ interNds)
      else
        let y4TrVid := nvConv + 1
        let y4TrNd : IRNode CoreOp := {
          name := s!"{baseName}_ph_t"
          op := .transpose #[0, 1, 3, 2]
          inputs := #[y4PhVid]
          outputs := #[(y4TrVid, { shape := #[1, cout, qConvX, sx], dtype := .fp16 })]
        }
        let flatName := if phaseW == outW then baseName else s!"{baseName}_ph_u"
        let (nvFlat, y3FullVid, flatNds) :=
          emitFlattenHWScalable flatName y4TrVid cout qConvX sx [1, cout, phaseW] (nvConv + 2)
        if phaseW == outW then
          pure (nvFlat, y3FullVid, [1, cout, outW], convNds ++ [y4PhNd, y4TrNd] ++ flatNds)
        else
          let outVid := nvFlat
          let slNd : IRNode CoreOp := {
            name := baseName
            op := .slice #[0, 0, 0] #[1, cout, outW] #[1, 1, 1]
            inputs := #[y3FullVid]
            outputs := #[(outVid, { shape := #[1, cout, outW], dtype := .fp16 })]
          }
          pure (nvFlat + 1, outVid, [1, cout, outW], convNds ++ [y4PhNd, y4TrNd] ++ flatNds ++ [slNd])
  | _, _ =>
    throw s!"lowerOnnxToCore: ConvTranspose 1D expects 3D input and weight, got x={xShape} w={wTv.shape}"

/-- Look up optional static FP16 bias tensor for `ConvTranspose`. -/
def lookupConvTransposeBias (st : LowerState) (bName? : Option String) :
    Except String (Option (TensorVal UInt16)) :=
  match bName? with
  | none => pure none
  | some bn =>
    match lookupStaticFp16TensorVal? st bn with
    | some b => pure (some b)
    | none => throw s!"lowerOnnxToCore: ConvTranspose bias '{bn}' must be a static FP16 tensor"

/-- Dispatch `ConvTranspose` lowering to 2D or 1D based on input rank. -/
def dispatchConvTranspose (baseName : String) (attrs : OnnxConvTransposeAttrs)
    (xVid : ValueId) (xShape : List Nat) (wTv : TensorVal UInt16) (bTv? : Option (TensorVal UInt16))
    (nextVid : Nat) : Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) :=
  if xShape.length == 4 then
    lowerConvTranspose2D baseName attrs xVid xShape wTv bTv? nextVid
  else if xShape.length == 3 then
    lowerConvTranspose1D baseName attrs xVid xShape wTv bTv? nextVid
  else
    throw s!"lowerOnnxToCore: ConvTranspose expects 4D [1, C, H, W] or 3D [1, C, W] input, got {xShape}"

/-- Emit `d` strided H-slices (step `d`, starting at `r = 0..d-1`) + `emitChunkedTransposeHW`
    from `[1, cin, q * d, 1]` to `d` tensors `[1, cin, 1, q]`. -/
def emitDeinterleaveGeneralResidues (baseName : String) (tr0Vid : ValueId) (cin q d : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, r, nextVid =>
    if r >= d then (nextVid, [], [])
    else
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_rsl_{r}"
        op := .slice #[0, 0, r, 0] #[1, cin, q * d, 1] #[1, 1, d, 1]
        inputs := #[tr0Vid]
        outputs := #[(slVid, { shape := #[1, cin, q, 1], dtype := .fp16 })]
      }
      let (nv1, trVid, trNds) := emitChunkedTransposeHW s!"{baseName}_rtr_{r}" slVid cin q 1 (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitDeinterleaveGeneralResidues baseName tr0Vid cin q d fuel (r + 1) nv1
      (nv2, trVid :: vidsRest, slNd :: trNds ++ ndsRest)

/-- General pure-view 1D space-to-batch de-interleave `[1, cin, 1, q * d] → [1, cin, d, q]`
    (`out[0, ci, r, j] = in[0, ci, 0, j * d + r]`). -/
def emitDeinterleaveGeneral (baseName : String) (inVid : ValueId) (cin q d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let tr0Vid := nextVid
  let tr0Nd : IRNode CoreOp := {
    name := s!"{baseName}_t0"
    op := .transpose #[0, 1, 3, 2]
    inputs := #[inVid]
    outputs := #[(tr0Vid, { shape := #[1, cin, q * d, 1], dtype := .fp16 })]
  }
  let (nv1, resVids, resNds) :=
    emitDeinterleaveGeneralResidues baseName tr0Vid cin q d d 0 (nextVid + 1)
  let outVid := nv1
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 2
    inputs := resVids.toArray
    outputs := #[(outVid, { shape := #[1, cin, d, q], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, tr0Nd :: resNds ++ [catNd])

/-- Emit `d` strided H-slices (step `d`, `H = 32`) + `.transpose #[0, 1, 3, 2]` + `.reshape`
    from `[1, cin * m, 32 * d, 1]` to `d` tensors `[1, cin, 1, 32 * m]`. -/
def emitDeinterleaveBlock32Residues (baseName : String) (tr0Vid : ValueId) (cin m d : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, r, nextVid =>
    if r >= d then (nextVid, [], [])
    else
      let cm := cin * m
      let slVid := nextVid
      let trVid := nextVid + 1
      let r1Vid := nextVid + 2
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_bsl_{r}"
        op := .slice #[0, 0, r, 0] #[1, cm, 32 * d, 1] #[1, 1, d, 1]
        inputs := #[tr0Vid]
        outputs := #[(slVid, { shape := #[1, cm, 32, 1], dtype := .fp16 })]
      }
      let trNd : IRNode CoreOp := {
        name := s!"{baseName}_btr_{r}"
        op := .transpose #[0, 1, 3, 2]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, cm, 1, 32], dtype := .fp16 })]
      }
      let r1Nd : IRNode CoreOp := {
        name := s!"{baseName}_br1_{r}"
        op := .reshape #[1, cin, 1, 32 * m]
        inputs := #[trVid]
        outputs := #[(r1Vid, { shape := #[1, cin, 1, 32 * m], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitDeinterleaveBlock32Residues baseName tr0Vid cin m d fuel (r + 1) (nextVid + 3)
      (nv', r1Vid :: vidsRest, slNd :: trNd :: r1Nd :: ndsRest)

/-- Fast constant-32 blocked de-interleave `[1, cin, 1, 32 * m * d] → [1, cin, d, 32 * m]`
    when `cin * m ≤ 512` (emits only `3 * d + 3` pure-view nodes regardless of `m`). -/
def emitDeinterleaveBlock32Fast (baseName : String) (inVid : ValueId) (cin m d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let cm := cin * m
  let vR0 := nextVid
  let vTr0 := nextVid + 1
  let r0Nd : IRNode CoreOp := {
    name := s!"{baseName}_r0"
    op := .reshape #[1, cm, 1, 32 * d]
    inputs := #[inVid]
    outputs := #[(vR0, { shape := #[1, cm, 1, 32 * d], dtype := .fp16 })]
  }
  let tr0Nd : IRNode CoreOp := {
    name := s!"{baseName}_t0"
    op := .transpose #[0, 1, 3, 2]
    inputs := #[vR0]
    outputs := #[(vTr0, { shape := #[1, cm, 32 * d, 1], dtype := .fp16 })]
  }
  let (nv1, resVids, resNds) :=
    emitDeinterleaveBlock32Residues baseName vTr0 cin m d d 0 (nextVid + 2)
  let outVid := nv1
  let catNd : IRNode CoreOp := {
    name := baseName
    op := .concat 2
    inputs := resVids.toArray
    outputs := #[(outVid, { shape := #[1, cin, d, 32 * m], dtype := .fp16 })]
  }
  (nv1 + 1, outVid, r0Nd :: tr0Nd :: resNds ++ [catNd])

/-- Slice axis 3 (`W = 32 * m * d`) into 64-byte-aligned chunks of `32 * chunk * d`
    (`chunk ≤ chunkM`), de-interleave each chunk via `emitDeinterleaveBlock32Fast`, and return
    `(nextVid', chunkVids, chunkNodes)`. -/
def emitDeinterleaveBlock32ChunkM (baseName : String) (inVid : ValueId) (cin m d chunkM : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offM, nextVid =>
    if offM >= m then (nextVid, [], [])
    else
      let chunk := min chunkM (m - offM)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_msl_{offM}"
        op := .slice #[0, 0, 0, 32 * offM * d] #[1, cin, 1, 32 * (offM + chunk) * d] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, cin, 1, 32 * chunk * d], dtype := .fp16 })]
      }
      let (nv1, dVid, dNds) :=
        emitDeinterleaveBlock32Fast s!"{baseName}_mf_{offM}" slVid cin chunk d (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitDeinterleaveBlock32ChunkM baseName inVid cin m d chunkM fuel (offM + chunk) nv1
      (nv2, dVid :: vidsRest, slNd :: dNds ++ ndsRest)

/-- Blocked-32 de-interleave `[1, cin, 1, 32 * m * d] → [1, cin, d, 32 * m]` for `cin ≤ 512`,
    chunking `m` by `chunkM = max 1 (512 / cin)` joined via 64-byte-aligned `.concat 3`. -/
def emitDeinterleaveBlock32SmallC (baseName : String) (inVid : ValueId) (cin m d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if cin * m <= 512 then
    emitDeinterleaveBlock32Fast baseName inVid cin m d nextVid
  else
    let chunkM := max 1 (512 / cin)
    let (nv1, chunkVids, chunkNds) :=
      emitDeinterleaveBlock32ChunkM baseName inVid cin m d chunkM m 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, cin, d, 32 * m], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- Slice axis 1 (`C`) into chunks of size `≤ 512`, de-interleave each chunk via
    `emitDeinterleaveBlock32SmallC`, and return `(nextVid', chunkVids, chunkNodes)`. -/
def emitDeinterleaveBlock32ChunkC (baseName : String) (inVid : ValueId) (cin m d : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, offC, nextVid =>
    if offC >= cin then (nextVid, [], [])
    else
      let chunk := min 512 (cin - offC)
      let slVid := nextVid
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_csl_{offC}"
        op := .slice #[0, offC, 0, 0] #[1, offC + chunk, 1, 32 * m * d] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, 1, 32 * m * d], dtype := .fp16 })]
      }
      let (nv1, dVid, dNds) :=
        emitDeinterleaveBlock32SmallC s!"{baseName}_cf_{offC}" slVid chunk m d (nextVid + 1)
      let (nv2, vidsRest, ndsRest) :=
        emitDeinterleaveBlock32ChunkC baseName inVid cin m d fuel (offC + chunk) nv1
      (nv2, dVid :: vidsRest, slNd :: dNds ++ ndsRest)

/-- Blocked-32 de-interleave `[1, cin, 1, 32 * m * d] → [1, cin, d, 32 * m]` keeping every
    intermediate channel count `≤ 512`. -/
def emitDeinterleaveBlock32 (baseName : String) (inVid : ValueId) (cin m d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if cin <= 512 then
    emitDeinterleaveBlock32SmallC baseName inVid cin m d nextVid
  else
    let (nv1, chunkVids, chunkNds) :=
      emitDeinterleaveBlock32ChunkC baseName inVid cin m d cin 0 nextVid
    let outVid := nv1
    let catNd : IRNode CoreOp := {
      name := baseName
      op := .concat 1
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, cin, d, 32 * m], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNd])

/-- Pure-view 1D space-to-batch de-interleave `[1, cin, 1, q * d] → [1, cin, d, q]` using the
    constant-32 blocked fast path when `q > 32 && q % 32 == 0` and general strided slicing otherwise. -/
def emitDeinterleave1D (baseName : String) (inVid : ValueId) (cin q d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if q > 32 && q % 32 == 0 then
    emitDeinterleaveBlock32 baseName inVid cin (q / 32) d nextVid
  else
    emitDeinterleaveGeneral baseName inVid cin q d nextVid

/-- Lookup optional static FP16 bias initializer for dilated 1D Conv. -/
def lookupDilatedConv1DBias (fp16Inits : List OnnxInitSpec) (bName? : Option String) :
    Except String (Option OnnxInitSpec) :=
  match bName? with
  | none => pure none
  | some bn =>
    match onnxFp16InitLookup fp16Inits bn with
    | some bs => pure (some bs)
    | none => throw s!"lowerOnnxToCore: dilated Conv1D bias '{bn}' must be a static FP16 initializer"

/-- Resolve `(padL, padR)` for dilated 1D Conv (stride = 1) from `auto_pad` and `pads`. -/
def computeDilatedConv1DPads (attrs : OnnxConv1DAttrs) (win effK : Nat) :
    Except String (Nat × Nat) :=
  if attrs.autoPad == "NOTSET" then
    pure (attrs.pads?.getD (0, 0))
  else if attrs.pads?.isSome then
    throw s!"lowerOnnxToCore: dilated Conv1D cannot specify both auto_pad='{attrs.autoPad}' and explicit pads"
  else if attrs.autoPad == "VALID" then
    pure (0, 0)
  else
    let s := attrs.stride?.getD 1
    let ow := (win + s - 1) / s
    let needed := (ow - 1) * s + effK
    let padW := if needed > win then needed - win else 0
    if attrs.autoPad == "SAME_UPPER" then
      let pl := padW / 2
      pure (pl, padW - pl)
    else
      let pr := padW / 2
      pure (padW - pr, pr)

/-- C-as-W contiguous space-to-batch de-interleave for dilated 1D Conv (with optional native
    right-zero-padding by `r = q * d - win` on the C axis when `win % d ≠ 0`):
    `[1, cin, 1, win]` → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, win, 1, cin]`)
    → optional `emitPadAxis 1` (`[1, q * d, 1, cin]`)
    → single-task `.reshape #[1, q, d, cin]`
    → if `kLe8`: `.transpose #[0, 2, 1, 3]` (`[1, d, q, cin]`) + `emitChunkedTransposeH312` (`[1, cin, d, q]`)
    → else: `emitChunkedTransposeH312` (`[1, cin, q, d]`). -/
def emitDilatedConv1DCasWDeint (baseName : String) (x4Vid : ValueId)
    (cin win q d : Nat) (kLe8 : Bool) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let r := q * d - win
  let (nv1, xCwVid, cwInNds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw_in" x4Vid cin 1 win win 1 #[0, 3, 2, 1] nextVid
  let (nv2, xPadVid, padNds) :=
    if r == 0 then
      (nv1, xCwVid, [])
    else
      emitPadAxis baseName "cw_pad" 1 xCwVid [1, 0, 1, cin] [1, r, 1, cin] [1, q * d, 1, cin]
        0 r 0x0000 nv1
  let xQdVid := nv2
  let rInNd : IRNode CoreOp := {
    name := s!"{baseName}_cw_rqd"
    op := .reshape #[1, q, d, cin]
    inputs := #[xPadVid]
    outputs := #[(xQdVid, { shape := #[1, q, d, cin], dtype := .fp16 })]
  }
  if kLe8 then
    let xDqVid := nv2 + 1
    let trPhaseNd : IRNode CoreOp := {
      name := s!"{baseName}_cw_trp"
      op := .transpose #[0, 2, 1, 3]
      inputs := #[xQdVid]
      outputs := #[(xDqVid, { shape := #[1, d, q, cin], dtype := .fp16 })]
    }
    let (nv3, xDeintVid, deintNds) :=
      emitChunkedTransposeH312 s!"{baseName}_cw_deint" xDqVid d q cin (nv2 + 2)
    (nv3, xDeintVid, cwInNds ++ padNds ++ [rInNd, trPhaseNd] ++ deintNds)
  else
    let (nv3, xDeintVid, deintNds) :=
      emitChunkedTransposeH312 s!"{baseName}_cw_deint" xQdVid q d cin (nv2 + 1)
    (nv3, xDeintVid, cwInNds ++ padNds ++ [rInNd] ++ deintNds)

/-- C-as-W contiguous re-interleave for dilated 1D Conv (with optional aliasable C-slice back to
    `wout` when `wout < qOut * d`):
    - `kLe8`: `[1, cout, d, qOut]` → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, qOut, d, cout]`)
    - `!kLe8`: `[1, cout, qOut, d]` → `emitChunkedTransposeC4D #[0, 2, 3, 1]` (`[1, qOut, d, cout]`)
    → single-task `.reshape #[1, qOut * d, 1, cout]`
    → optional aliasable C-slice `[0, wout)`
    → `emitChunkedTransposeC4D #[0, 3, 2, 1]` (`[1, cout, 1, wout]`)
    → zero-copy `.reshape #[1, cout, wout]`. -/
def emitDilatedConv1DCasWReint (baseName : String) (cVid : ValueId)
    (cout qOut d wout : Nat) (kLe8 : Bool) (nextVid : Nat) : Nat × ValueId × List (IRNode CoreOp) :=
  let fullW := qOut * d
  let (nv1, yQdVid, yTrNds) :=
    if kLe8 then
      emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout d qOut qOut d #[0, 3, 2, 1] nextVid
    else
      emitChunkedTransposeC4D s!"{baseName}_cw_y" cVid cout qOut d qOut d #[0, 2, 3, 1] nextVid
  let yFlatVid := nv1
  let rOutNd : IRNode CoreOp := {
    name := s!"{baseName}_cw_rf"
    op := .reshape #[1, fullW, 1, cout]
    inputs := #[yQdVid]
    outputs := #[(yFlatVid, { shape := #[1, fullW, 1, cout], dtype := .fp16 })]
  }
  let (nv2, yTrimVid, trimNds) :=
    if fullW == wout then
      (nv1 + 1, yFlatVid, [])
    else
      let slVid := nv1 + 1
      let slNd : IRNode CoreOp := {
        name := s!"{baseName}_cw_sl"
        op := .slice #[0, 0, 0, 0] #[1, wout, 1, cout] #[1, 1, 1, 1]
        inputs := #[yFlatVid]
        outputs := #[(slVid, { shape := #[1, wout, 1, cout], dtype := .fp16 })]
      }
      (nv1 + 2, slVid, [slNd])
  let (nv3, y4OutVid, cwOutNds) :=
    emitChunkedTransposeC4D s!"{baseName}_cw_out" yTrimVid wout 1 cout cout 1 #[0, 3, 2, 1] nv2
  let outVid := nv3
  let r3Nd : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, cout, wout]
    inputs := #[y4OutVid]
    outputs := #[(outVid, { shape := #[1, cout, wout], dtype := .fp16 })]
  }
  (nv3 + 1, outVid, yTrNds ++ [rOutNd] ++ trimNds ++ cwOutNds ++ [r3Nd])

end Vane.Frontend.Lower
