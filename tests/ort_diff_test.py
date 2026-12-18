#!/usr/bin/env python3
"""Randomized ONNX Runtime (ORT) differential tests for Vane's v3 E2E pipeline.

Cross-checks Vane's compiled + formally verified HWX execution (`vane compile-onnx`
-> `vane sim-hwx`, which is proved bit-equal to `Vane.Spec.evalOnnxBytes` by
`Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`) against ONNX Runtime
(`CPUExecutionProvider`) on the declared valid FP16 input domain for every
supported v3 operator and real pinned model:
  - Relu (0 ULP bit-exact on all non-NaN FP16 values incl. -0.0, subnormals, +-Inf)
  - Clip (ReLU6 & general bounds, 0 ULP bit-exact on all non-NaN FP16 values)
  - Sub / Add / Mul (same-shape, 4D/2D, & NumPy broadcast incl. SE [1,C,1,1]*[1,C,H,W],
                     <= 1 ULP vs IEEE-754 RNE ORT on finite inputs)
  - Sigmoid, HardSigmoid (alpha=0.2 & 1/6), HardSwish (4D, 2D, and fused/unfused Conv+Act)
  - Concat (2-way & 4-way axis=1, axis=-3, and duplicate Concat(x, x); 0 ULP bit-exact)
  - Conv (dense 1x1, dense 3x3, depthwise 3x3, bias/no-bias, NOTSET/VALID/
          SAME_UPPER/SAME_LOWER, strides (1,1)/(2,2)/(1,2), plus Conv->Relu->Sub & Conv+ReLU6)
  - GlobalAveragePool (small spatial & multi-chunk C > 384), Flatten, Gemm
    (static-weight transB=1 & 2D dynamic transA=0, transB=0, C omitted incl. courtyard
    [12,96]@[96,4096], multi-slice M>16, Gemm->Relu, and N=1)
  - MaxPool (pePool 3x3s2p1 all-negative & -0.0, asymmetric pads [1,0,0,1],
             SAME_UPPER/SAME_LOWER, nePool 6x6s2p1 all-negative, 7x7 global valid,
             ceil_mode=1 even-dim ceil!=floor & trailing-window clamp)
  - AveragePool (pePool 3x3s2p1 count_include_pad=0 & 1, nePool 6x6s2p1
                 count_include_pad=1, 7x7 global valid, ceil_mode=1 count_include_pad=0)
  - Real pinned models: tests/models/relu_fp16.onnx (0 ULP),
    tests/models/dncnn20_fp16.onnx, tests/models/mobilenetv2_compact_fp16.onnx,
    tests/models/resnet18_compact_fp16.onnx, tests/models/mobilenet_v3_compact_fp16.onnx,
    and tests/models/inception_compact_fp16.onnx
  - Views, MatMul & Const-Binary ops: Reshape (4D/3D/2D + row<->channel CLS bridges,
    int64_data & raw_data), Transpose (4D explicit, H>128 chunked, 3D, default reverse perm),
    Slice (opset >= 10, 3D H=1 CLS extraction, negative indices/INT64_MAX/steps, optional
    axes/steps, 2D o0=1), Concat with static-const FP16 operands (3D H=1 axis=1 & 4D axis=3
    W=197), dynamic batched MatMul (2D/3D/4D, fused trA & trB attention patterns, act x FP16
    initializer), and const-operand Add/Sub/Mul/Div (uniform scalar fast path & constants.bin)
    + dynamic Div
  - Normalization, Reduction & Transformer ops: Gelu (opset 20), Reciprocal, Sqrt,
    ReduceMean (opset < 18 attr & opset >= 18 input axes), Softmax (opset >= 13),
    LayerNormalization (opset >= 17), and an end-to-end compact single-input opset-20
    1-block channels-first ViT fixture
  - Native quantized & palettized weights across all 9 ANE hardware formats
    (INT8, UINT8, INT4, UINT4 via DequantizeLinear; pal1, pal2, pal4, pal6, pal8 via
    static Cast(UINT4/UINT8->INT64)->Gather and direct INT64 Gather): 1x1 & 3x3 Conv,
    static Gemm (transB=1), fused Conv+Relu / Conv+Gelu / 1-op pal4 Conv+HardSigmoid(0.25),
    non-fused INT8 Conv+HardSigmoid(0.25), subnormal FP16 scale (scalePexp > 0), SOK
    Cout=768 > 512, and compact 1-block quantized channels-first ViT (INT8, INT4, PAL4)
  - LLM foundations (M9): Neg (4D/3D/2D + edge FP16 values, 0 ULP bit-exact vs ORT),
    RMSNormalization (opset 23, 4D axis=1/-1, 3D init+runtime Scale, 2D [1,C] & [M,K],
    eps=1e-5 & 0.0), >3 runtime inputs (6 inputs) + 3-output packed/partitioned graphs,
    and compact 1-block quantized LLM decoder (Prefill W>1 & Decode W=1 with 4D M=1
    batched MatMul, RMSNorm, RoPE, KV-cache append, 2:1 GQA, causal mask, INT4/PAL4 SwiGLU)
  - Audio / Whisper foundations (M13): FP16 3D 1D-Conv (Whisper conv1/conv2, causal
    depthwise k=4, SAME_UPPER/SAME_LOWER/VALID), quantized/palettized K=1 1D-Conv (INT8,
    INT4+ZP, PAL4), multi-output Split (opset 18 equal/uneven ceil-chunking on 4D/3D/2D
    lifted, opset 13 explicit split), Unsqueeze & Squeeze (2D<->3D<->4D, negative/unsorted
    axes, omitted axes), and compact end-to-end Whisper Encoder + Cross-Attention Decoder
    block (FP16 & INT4)
  - Moonshine ASR foundations (M14): Tanh (4D/3D/2D + fused 2D Conv+Tanh), rank-polymorphic
    Sigmoid (3D/2D), GroupNormalization (opset 21, G=1 & G=4, 3D & 4D), extended 1D-Conv
    (k=7 s=3 dense with/without bias, k=9 s=1 depthwise padded, k=16 s=2 padded, k=1 s=3,
    Win=400 k=7 s=3 -> hout=132 > 128 chunked transpose), and realistic Moonshine compositions
    (encoder stem, partial RoPE attention r=32/36, weight-only LayerNorm + SwiGLU decoder)
  - Parakeet-TDT / FastConformer foundations (M16): BatchNormalization (opset 9+, 4D/3D +
    Conformer Conv1D(k=9, g=8) -> BN -> SiLU core), constant Pad (opset 11+, 0 ULP bit-exact
    across 4D H/C/aligned-W/multi-axis-C+H+W with constant_value=-1.5, 3D T/C-pad, and
    zero-pad alias), and FastConformer-TDT compositions (dw_striding 2D subsampling mini-block,
    H-axis 0-ULP rel_shift relative-position attention mini-block, 2-layer 5-in/5-out LSTM
    prediction step, and TDT joint network)
  - Raw ONNX lifting & selective channels-first lowering (M17B): Constant (FP16/INT64/FLOAT32),
    Identity (runtime/const/INT64/F32/5D view), extended Cast (FLOAT32->FP16, FP16->FP16,
    INT64->INT64), Shape (incl. opset 15 start/end) & static INT64 shape-graph ops driving
    runtime Reshape/Expand/Slice, ConstantOfShape (explicit & omitted default FLOAT32 0.0f),
    compile-time FP16 constant folding, Erf (+ Erf-based GELU), Pow (all 6 exponents 2, 1,
    0.5, -0.5, -1, 3), runtime FP16 Expand, activation Gather (CLS & negative index/axis,
    disjoint from palettized Gather), patchify 2D Conv (4x4 s=4, 8x8 s=8, 16x16 s=16 with &
    without bias), chunked 3D transpose (M > 128), non-32-aligned W flatten, arbitrary-rank
    Unsqueeze/Squeeze/Split, 5D QKV unpack view-chain collapsing, and selective 0-ULP
    channels-first lifting (large MatMul, Erf-GELU MLP, and raw tokens-first 1-block ViT)
  - Vision & dense-prediction ops (M18): LeakyRelu (4D default/custom alpha, 3D), Elu
    (4D default/custom alpha), Swish (opset 24 alpha=1.0 default/explicit + alpha=1.5 reject),
    Abs (4D/3D, 0 ULP bit-exact), Exp (4D bounded [-3, 3]), PRelu (4D [C,1,1]/[1,C,1,1]/[1],
    3D [C,1], 2D [4,8] + non-standard 'PReLU' reject), InstanceNormalization (4D/3D with
    affine scale/B & eps=1e-5), Resize (4D nearest 2x scales with PyTorch cubic_coeff_a &
    empty F32 roi, 4D nearest 4x sizes, 4D linear 2x half_pixel/pytorch_half_pixel/asymmetric,
    3D nearest & linear 2x), ConvTranspose 2D (s=1, s=2 dense/depthwise with bias, SOK-split
    Cout=96, asymmetric pads, output_padding, output_shape) & 1D (s=1, s=2 kF=4, H-transposed
    9<=kF<=16, dense s=4/s=8 non-32-aligned phase widths, s=32 direct-reshape), and multi-op
    encoder-decoder UNet & face/landmark chains
  - Audio / TTS neural vocoder ops (M19): Sin & Cos (4D/3D/2D over [-pi, pi] & wide [-6pi, 6pi],
    plus Snake1d x + (1/alpha)*Sin(alpha*x)^2 at alpha=0.75 & 2.0), Pad(mode="reflect") (3D pL=1/pR=0
    & pL=3/pR=2, 4D H/W/H+W, zero-pad identity, extreme FP16 magnitudes & subnormals at literal 0 ULP,
    plus fail-closed rejects), dilated 1D Conv (general path, blocked-32 fast path, 9<=K<=16 k=11 d=3,
    depthwise, bias/no-bias, SAME_UPPER/SAME_LOWER, plus dilations=[0] reject), scalable ConvTranspose1D
    (Kokoro s=6 & s=10 blocked-32 flatten fast path, chunked trBackNd kFx0=10 qConvX=160 > 128), and
    end-to-end multi-op ISTFTNet ResBlock chain
"""

from __future__ import annotations

import argparse
import json
import os
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Callable, Dict, Iterable, List, Optional, Sequence, Tuple

import numpy as np
import onnxruntime as ort

ONNX_FLOAT = 1
ONNX_UINT8 = 2
ONNX_INT8 = 3
ONNX_INT64 = 7
ONNX_FLOAT16 = 10
ONNX_UINT4 = 21
ONNX_INT4 = 22
DMA_LINE_BYTES = 64


# ============================================================================
# Minimal ONNX Protobuf Encoder (IR v9, Opset 17, Self-Contained FP16)
# ============================================================================


def _encode_varint(n: int) -> bytes:
    if n < 0:
        n &= (1 << 64) - 1
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def _field_varint(fn: int, v: int) -> bytes:
    return _encode_varint((fn << 3) | 0) + _encode_varint(v)


def _field_bytes(fn: int, data: bytes) -> bytes:
    return _encode_varint((fn << 3) | 2) + _encode_varint(len(data)) + data


def _field_str(fn: int, s: str) -> bytes:
    return _field_bytes(fn, s.encode("utf-8"))


def _pb_value_info_fp16(name: str, shape: Sequence[int]) -> bytes:
    dims_pb = b"".join(_field_bytes(1, _field_varint(1, d)) for d in shape)
    tensor_type = _field_varint(1, ONNX_FLOAT16) + _field_bytes(2, dims_pb)
    type_proto = _field_bytes(1, tensor_type)
    return _field_str(1, name) + _field_bytes(2, type_proto)


def _pb_tensor_fp16(name: str, arr: np.ndarray) -> bytes:
    arr16 = np.asarray(arr, dtype="<f2")
    parts = [_field_varint(1, int(d)) for d in arr16.shape]
    parts.append(_field_varint(2, ONNX_FLOAT16))
    parts.append(_field_str(8, name))
    parts.append(_field_bytes(9, arr16.tobytes(order="C")))
    return b"".join(parts)


def _pb_tensor_f32(name: str, arr: np.ndarray) -> bytes:
    arr32 = np.asarray(arr, dtype="<f4")
    parts = [_field_varint(1, int(d)) for d in arr32.shape]
    parts.append(_field_varint(2, ONNX_FLOAT))
    parts.append(_field_str(8, name))
    parts.append(_field_bytes(9, arr32.tobytes(order="C")))
    return b"".join(parts)


def _pb_tensor_i64(
    name: str,
    vals: Sequence[int],
    dims: Optional[Sequence[int]] = None,
    *,
    use_raw: bool = True,
) -> bytes:
    shape = list(dims) if dims is not None else [len(vals)]
    parts = [_field_varint(1, int(d)) for d in shape]
    parts.append(_field_varint(2, ONNX_INT64))
    parts.append(_field_str(8, name))
    if use_raw:
        arr = np.asarray(vals, dtype="<i8")
        parts.append(_field_bytes(9, arr.tobytes(order="C")))
    else:
        for v in vals:
            parts.append(_field_varint(7, int(v)))
    return b"".join(parts)


def _pack_4bit_nibbles(nibbles: np.ndarray) -> bytes:
    """Pack 4-bit nibbles (0..15) LSB-first, 2 elements per byte (ONNX INT4/UINT4)."""
    flat = np.asarray(nibbles, dtype=np.uint8).ravel() & 0x0F
    if flat.size % 2 == 1:
        flat = np.concatenate([flat, np.zeros(1, dtype=np.uint8)])
    lo = flat[0::2]
    hi = flat[1::2]
    return (lo | (hi << 4)).astype(np.uint8).tobytes()


def _signed4_to_nibbles(vals: np.ndarray) -> np.ndarray:
    """Encode signed INT4 integers in [-8, 7] as 4-bit two's-complement nibbles (0..15)."""
    arr = np.asarray(vals, dtype=np.int16)
    assert int(np.min(arr)) >= -8 and int(np.max(arr)) <= 7, f"INT4 out of range: [{arr.min()}, {arr.max()}]"
    return np.where(arr < 0, arr + 16, arr).astype(np.uint8) & 0x0F


def _pb_tensor_quant_raw(
    name: str,
    data_type: int,
    dims: Sequence[int],
    raw: bytes,
) -> bytes:
    """Encode a quantized TensorProto (UINT8/INT8/UINT4/INT4) using raw_data (field 9)."""
    parts = [_field_varint(1, int(d)) for d in dims]
    parts.append(_field_varint(2, data_type))
    parts.append(_field_str(8, name))
    parts.append(_field_bytes(9, raw))
    return b"".join(parts)


def _pb_tensor_quant_int32(
    name: str,
    data_type: int,
    dims: Sequence[int],
    vals: Sequence[int],
) -> bytes:
    """Encode a quantized TensorProto using packed int32_data (field 5)."""
    packed = b"".join(_encode_varint(int(v)) for v in vals)
    parts = [_field_varint(1, int(d)) for d in dims]
    parts.append(_field_varint(2, data_type))
    parts.append(_field_bytes(5, packed))
    parts.append(_field_str(8, name))
    return b"".join(parts)


def _pb_dequant_node(
    name: str,
    w_q: str,
    w_scale: str,
    out: str,
    *,
    w_zp: Optional[str] = None,
    axis: Optional[int] = None,
    block_size: Optional[int] = None,
) -> bytes:
    ins = [w_q, w_scale] + ([w_zp] if w_zp is not None else [])
    attrs: List[bytes] = []
    if axis is not None:
        attrs.append(_pb_attr_int("axis", axis))
    if block_size is not None:
        attrs.append(_pb_attr_int("block_size", block_size))
    return _pb_node("DequantizeLinear", name, ins, [out], attrs)


def _pb_cast_i64_node(name: str, inp: str, out: str, *, saturate: Optional[int] = None) -> bytes:
    attrs = [_pb_attr_int("to", ONNX_INT64)]
    if saturate is not None:
        attrs.append(_pb_attr_int("saturate", saturate))
    return _pb_node("Cast", name, [inp], [out], attrs)


def _pb_gather_node(name: str, codebook: str, idx: str, out: str, *, axis: Optional[int] = None) -> bytes:
    attrs = [_pb_attr_int("axis", axis)] if axis is not None else []
    return _pb_node("Gather", name, [codebook, idx], [out], attrs)


def _canon_ne_norm(arr: np.ndarray) -> np.ndarray:
    """Convert to finite little-endian FP16 with -0.0 canonicalized to +0.0."""
    arr16 = np.ascontiguousarray(arr, dtype="<f2")
    u = arr16.view(np.uint16).copy()
    u[u == 0x8000] = 0x0000
    return u.view("<f2").reshape(arr16.shape)


def _pb_attr_str(name: str, val: str) -> bytes:
    return (
        _field_str(1, name)
        + _field_str(4, val)
        + _field_varint(20, 3)  # STRING
    )


def _pb_attr_int(name: str, val: int) -> bytes:
    return (
        _field_str(1, name)
        + _field_varint(3, val)
        + _field_varint(20, 2)  # INT
    )


def _pb_attr_float(name: str, val: float) -> bytes:
    return (
        _field_str(1, name)
        + _encode_varint((2 << 3) | 5)
        + struct.pack("<f", float(val))
        + _field_varint(20, 1)  # FLOAT
    )


def _pb_attr_ints(name: str, vals: Sequence[int]) -> bytes:
    return (
        _field_str(1, name)
        + b"".join(_field_varint(8, v) for v in vals)
        + _field_varint(20, 7)  # INTS
    )


def _pb_attr_tensor(name: str, tensor_pb: bytes) -> bytes:
    return (
        _field_str(1, name)
        + _field_bytes(5, tensor_pb)
        + _field_varint(20, 4)  # TENSOR
    )


def _pb_const_tensor_node(name: str, out: str, tensor_pb: bytes) -> bytes:
    return _pb_node("Constant", name, [], [out], [_pb_attr_tensor("value", tensor_pb)])


def _pb_cast_node(name: str, inp: str, out: str, to_type: int) -> bytes:
    return _pb_node("Cast", name, [inp], [out], [_pb_attr_int("to", to_type)])


def _pb_node(
    op_type: str,
    name: str,
    inputs: Sequence[str],
    outputs: Sequence[str],
    attrs: Sequence[bytes] = (),
) -> bytes:
    parts = [_field_str(1, x) for x in inputs]
    parts += [_field_str(2, y) for y in outputs]
    parts.append(_field_str(3, name))
    parts.append(_field_str(4, op_type))
    parts += [_field_bytes(5, a) for a in attrs]
    return b"".join(parts)


def _pb_model(
    graph_name: str,
    inputs: Sequence[Tuple[str, Sequence[int]]],
    outputs: Sequence[Tuple[str, Sequence[int]]],
    nodes: Sequence[bytes],
    initializers: Sequence[Tuple[str, np.ndarray]] = (),
    opset: int = 17,
    extra_initializers: Sequence[bytes] = (),
) -> bytes:
    g_parts = [_field_bytes(1, nd) for nd in nodes]
    g_parts.append(_field_str(2, graph_name))
    g_parts += [_field_bytes(5, _pb_tensor_fp16(nm, arr)) for nm, arr in initializers]
    g_parts += [_field_bytes(5, raw_t) for raw_t in extra_initializers]
    g_parts += [_field_bytes(11, _pb_value_info_fp16(nm, sh)) for nm, sh in inputs]
    g_parts += [_field_bytes(12, _pb_value_info_fp16(nm, sh)) for nm, sh in outputs]
    graph = b"".join(g_parts)
    opset_pb = _field_varint(2, opset)
    return _field_varint(1, 9) + _field_bytes(7, graph) + _field_bytes(8, opset_pb)


# ============================================================================
# Canonical 64B-Aligned ANE Surface Packing / Unpacking
# ============================================================================


def _align_up(n: int, align: int) -> int:
    return ((n + align - 1) // align) * align


def _logical_to_chw(shape: Sequence[int]) -> Tuple[int, int, int]:
    sh = list(shape)
    if len(sh) == 4:
        assert sh[0] == 1, f"expected batch N=1, got {sh}"
        return sh[1], sh[2], sh[3]
    if len(sh) == 3:
        return sh[0] * sh[1], 1, sh[2]
    if len(sh) == 2:
        if sh[0] == 1:
            return sh[1], 1, 1
        assert sh[0] >= 2 and sh[1] >= 1, f"expected valid 2D matrix shape, got {sh}"
        return sh[0], 1, sh[1]
    if len(sh) == 1:
        return 1, 1, sh[0]
    raise ValueError(f"unsupported shape rank: {sh}")


def pack_surface(arr: np.ndarray) -> bytes:
    arr16 = np.ascontiguousarray(arr, dtype="<f2")
    c, h, w = _logical_to_chw(arr16.shape)
    row_stride = _align_up(2 * w, DMA_LINE_BYTES)
    plane_stride = h * row_stride
    buf = bytearray(c * plane_stride)
    flat = arr16.reshape(c, h, w)
    for ch in range(c):
        for r in range(h):
            off = ch * plane_stride + r * row_stride
            buf[off : off + 2 * w] = flat[ch, r].tobytes()
    return bytes(buf)


def unpack_surface(raw: bytes, shape: Sequence[int]) -> np.ndarray:
    c, h, w = _logical_to_chw(shape)
    row_stride = _align_up(2 * w, DMA_LINE_BYTES)
    plane_stride = h * row_stride
    expected = c * plane_stride
    if len(raw) != expected:
        raise ValueError(f"surface size {len(raw)} != expected {expected} for shape {shape}")
    out = np.empty((c, h, w), dtype="<f2")
    for ch in range(c):
        for r in range(h):
            off = ch * plane_stride + r * row_stride
            out[ch, r] = np.frombuffer(raw[off : off + 2 * w], dtype="<f2")
    return out.reshape(tuple(shape))


# ============================================================================
# FP16 ULP & Numeric Metrics
# ============================================================================


def fp16_ordered_int(u: np.ndarray) -> np.ndarray:
    u32 = u.astype(np.int32)
    neg = (u32 & 0x8000) != 0
    return np.where(neg, 0x8000 - (u32 & 0x7FFF), u32 + 0x8000)


def max_fp16_ulp(a: np.ndarray, b: np.ndarray) -> int:
    au = np.ascontiguousarray(a, dtype="<f2").view(np.uint16)
    bu = np.ascontiguousarray(b, dtype="<f2").view(np.uint16)
    if np.any(np.isnan(a)) or np.any(np.isnan(b)):
        raise AssertionError("unexpected NaN in ULP comparison")
    # Treat +0.0 and -0.0 as 0 ULP apart for signed-zero tolerant ULP metric;
    # exact bit tests compare au == bu directly.
    ao = np.where((au & 0x7FFF) == 0, 0x8000, fp16_ordered_int(au))
    bo = np.where((bu & 0x7FFF) == 0, 0x8000, fp16_ordered_int(bu))
    return int(np.max(np.abs(ao - bo)))


def run_ort(model_path: Path, feeds: dict[str, np.ndarray]) -> List[np.ndarray]:
    opts = ort.SessionOptions()
    opts.log_severity_level = 3
    sess = ort.InferenceSession(str(model_path), sess_options=opts, providers=["CPUExecutionProvider"])
    return [np.asarray(y, dtype="<f2") for y in sess.run(None, feeds)]


_VERIFIED_TASKS_RE = re.compile(r"verified_tasks:\s*(\d+)\s*\(([^)]+)\)")


def _validate_stage_hwx(vane_bin: Path, hwx_path: Path, target: str, st_name: str) -> Dict[str, int]:
    res = subprocess.run(
        [str(vane_bin), "validate", "--hwx", str(hwx_path), "--check-tasks"],
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        raise RuntimeError(f"vane validate --check-tasks failed ({target}/{st_name}):\n{res.stderr}\n{res.stdout}")
    if "status: ok" not in res.stdout:
        raise AssertionError(f"vane validate missing 'status: ok' ({target}/{st_name}):\n{res.stdout}")
    m = _VERIFIED_TASKS_RE.search(res.stdout)
    if not m:
        raise AssertionError(f"vane validate missing verified_tasks line ({target}/{st_name}):\n{res.stdout}")
    counts: Dict[str, int] = {"total": int(m.group(1))}
    for part in m.group(2).split(","):
        k, v = part.strip().split("=")
        counts[k.strip()] = int(v.strip())
    return counts


def run_vane_multi(
    vane_bin: Path,
    model_path: Path,
    target: str,
    inputs: Sequence[np.ndarray],
    out_shapes: Sequence[Sequence[int]],
    work_dir: Path,
    *,
    partition: Optional[str] = None,
    validate_hwx: bool = False,
) -> Tuple[List[np.ndarray], dict]:
    out_dir = work_dir / f"bundle_{target}"
    compile_cmd = [
        str(vane_bin),
        "compile-onnx",
        "--target",
        target,
        "--model",
        str(model_path),
        "--out-dir",
        str(out_dir),
    ]
    if partition is not None:
        compile_cmd += ["--partition", partition]
    res = subprocess.run(compile_cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"vane compile-onnx failed ({target}):\n{res.stderr}\n{res.stdout}")

    chain = json.loads((out_dir / "chain.json").read_text())
    if chain.get("version") != 2 or chain.get("verification") != "semantic":
        raise AssertionError(f"unexpected chain.json metadata: {chain}")

    graph_in_bytes = [pack_surface(arr) for arr in inputs]
    constants_bytes = b""
    if chain.get("constants"):
        constants_bytes = (out_dir / chain["constants"]).read_bytes()

    stages = chain.get("stages", [])
    assert stages, f"chain.json has no stages: {chain}"

    stage_outputs: dict[str, bytes] = {}
    stage_manifests: dict[str, dict] = {}
    agg_tasks: Dict[str, int] = {}

    def resolve_stage_output(stage_name: str, out_idx: int) -> bytes:
        raw_out = stage_outputs[stage_name]
        st_m = stage_manifests[stage_name]
        outs_meta = st_m.get("outputs", [])
        if outs_meta:
            assert 0 <= out_idx < len(outs_meta), (
                f"stage {stage_name} output index {out_idx} out of range [0, {len(outs_meta)})"
            )
            slot = outs_meta[out_idx]
            off = int(slot["offset"])
            nbytes = int(slot["bytes"])
            assert 0 <= off and nbytes >= 0 and off + nbytes <= len(raw_out), (
                f"stage {stage_name} output[{out_idx}] slice [{off}, {off + nbytes}) out of bounds for {len(raw_out)}B"
            )
            return raw_out[off : off + nbytes]
        assert out_idx == 0, f"stage {stage_name} missing outputs metadata for output {out_idx}"
        return raw_out

    for st_idx, st in enumerate(stages):
        st_name = st["name"]
        st_hwx = out_dir / st["hwx"]
        st_manifest_path = out_dir / st.get("manifest", "manifest.json")
        st_manifest = json.loads(st_manifest_path.read_text())
        stage_manifests[st_name] = st_manifest

        if validate_hwx:
            st_counts = _validate_stage_hwx(vane_bin, st_hwx, target, st_name)
            for k, v in st_counts.items():
                agg_tasks[k] = agg_tasks.get(k, 0) + v

        in_surfs_meta = [s for s in st_manifest.get("surfaces", []) if s.get("direction") == "input"]
        sim_cmd = [str(vane_bin), "sim-hwx", "--hwx", str(st_hwx)]
        for in_idx, src in enumerate(st["inputs"]):
            kind = src["from"]
            if kind == "input":
                payload = graph_in_bytes[int(src["index"])]
            elif kind == "const":
                off = int(src["offset"])
                nbytes = int(src["bytes"])
                assert 0 <= off and nbytes >= 0 and off + nbytes <= len(constants_bytes), (
                    f"stage {st_name} input[{in_idx}] const slice [{off}, {off + nbytes}) out of bounds for {len(constants_bytes)}B"
                )
                payload = constants_bytes[off : off + nbytes]
            elif kind == "stage":
                payload = resolve_stage_output(src["stage"], int(src.get("output", 0)))
            elif kind == "packed":
                assert in_idx < len(in_surfs_meta), (
                    f"stage {st_name} packed input[{in_idx}] exceeds manifest input surfaces ({len(in_surfs_meta)})"
                )
                span = int(in_surfs_meta[in_idx]["span"])
                buf = bytearray(span)
                for slot in src["slots"]:
                    skind = slot["from"]
                    if skind == "input":
                        sbytes = graph_in_bytes[int(slot["index"])]
                    elif skind == "stage":
                        sbytes = resolve_stage_output(slot["stage"], int(slot.get("output", 0)))
                    elif skind == "const":
                        off = int(slot["offset"])
                        nb = int(slot["bytes"])
                        assert 0 <= off and nb >= 0 and off + nb <= len(constants_bytes), (
                            f"stage {st_name} input[{in_idx}] packed const slice [{off}, {off + nb}) out of bounds"
                        )
                        sbytes = constants_bytes[off : off + nb]
                    else:
                        raise AssertionError(f"unsupported packed slot source: {slot}")
                    dst_off = int(slot["dst_offset"])
                    nbytes = int(slot["bytes"])
                    assert len(sbytes) == nbytes, f"packed slot length {len(sbytes)} != {nbytes}"
                    assert 0 <= dst_off and nbytes >= 0 and dst_off + nbytes <= span, (
                        f"stage {st_name} input[{in_idx}] packed slot [{dst_off}, {dst_off + nbytes}) out of bounds for {span}B"
                    )
                    buf[dst_off : dst_off + nbytes] = sbytes
                assert len(buf) == span, f"stage {st_name} input[{in_idx}] packed buffer size {len(buf)} != {span}"
                payload = bytes(buf)
            else:
                raise AssertionError(f"unsupported stage input source: {src}")

            in_path = work_dir / f"in_{target}_s{st_idx}_{in_idx}.bin"
            in_path.write_bytes(payload)
            sim_cmd += ["--input", str(in_path)]

        out_path = work_dir / f"out_{target}_s{st_idx}.bin"
        sim_cmd += ["--out", str(out_path)]
        res2 = subprocess.run(sim_cmd, capture_output=True, text=True)
        if res2.returncode != 0:
            raise RuntimeError(f"vane sim-hwx failed ({target}/{st_name}):\n{res2.stderr}\n{res2.stdout}")
        stage_outputs[st_name] = out_path.read_bytes()

    chain_outs = chain.get("outputs", [])
    assert len(chain_outs) == len(out_shapes), (
        f"expected {len(out_shapes)} chain outputs, got {len(chain_outs)}: {chain_outs}"
    )
    if validate_hwx:
        chain["_validated_tasks"] = agg_tasks
    unpacked = [
        unpack_surface(resolve_stage_output(co["stage"], int(co.get("output", 0))), sh)
        for co, sh in zip(chain_outs, out_shapes)
    ]
    return unpacked, chain


def run_vane(
    vane_bin: Path,
    model_path: Path,
    target: str,
    inputs: Sequence[np.ndarray],
    out_shape: Sequence[int],
    work_dir: Path,
    *,
    partition: Optional[str] = None,
    validate_hwx: bool = False,
) -> Tuple[np.ndarray, dict]:
    ys, chain = run_vane_multi(
        vane_bin,
        model_path,
        target,
        inputs,
        [out_shape],
        work_dir,
        partition=partition,
        validate_hwx=validate_hwx,
    )
    return ys[0], chain


def verify_case_multi(
    label: str,
    vane_bin: Path,
    model_bytes: Optional[bytes],
    model_file: Optional[Path],
    feeds: List[Tuple[str, np.ndarray]],
    out_shapes: Sequence[Sequence[int]],
    *,
    bit_exact: bool = False,
    max_ulp_limit: Optional[int] = None,
    max_abs_limit: Optional[float] = None,
    rmse_limit: Optional[float] = None,
    check_top1: bool = False,
    expect_non_nan_flag: Optional[bool] = None,
    expect_constants: Optional[bool] = None,
    expect_packed_inputs: Optional[bool] = None,
    expect_stages: Optional[int] = None,
    partition: Optional[str] = None,
    validate_hwx: bool = False,
    check_tasks: Optional[Callable[[Dict[str, int]], None]] = None,
    targets: Sequence[str] = ("h16", "h17"),
    ort_model_bytes: Optional[bytes] = None,
) -> str:
    do_validate = validate_hwx or (check_tasks is not None)
    with tempfile.TemporaryDirectory(prefix="vane_ort_diff_") as td:
        work = Path(td)
        if model_file is not None:
            mpath = model_file
        else:
            assert model_bytes is not None
            mpath = work / "model.onnx"
            mpath.write_bytes(model_bytes)

        if ort_model_bytes is not None:
            ort_mpath = work / "ort_ref.onnx"
            ort_mpath.write_bytes(ort_model_bytes)
        else:
            ort_mpath = mpath

        ort_outs = run_ort(ort_mpath, {k: v for k, v in feeds})
        assert len(ort_outs) == len(out_shapes), (
            f"{label}: expected {len(out_shapes)} ORT outputs, got {len(ort_outs)}"
        )
        for oi, (oy, sh) in enumerate(zip(ort_outs, out_shapes)):
            assert list(oy.shape) == list(sh), f"{label}: ORT out[{oi}] shape {oy.shape} != {sh}"

        prev_ys: Optional[List[np.ndarray]] = None
        summary = ""
        for tgt in targets:
            vane_ys, chain = run_vane_multi(
                vane_bin,
                mpath,
                tgt,
                [v for _, v in feeds],
                out_shapes,
                work,
                partition=partition,
                validate_hwx=do_validate,
            )
            if check_tasks is not None:
                check_tasks(chain["_validated_tasks"])
            if expect_non_nan_flag is not None:
                got_flag = bool(chain.get("requires_non_nan_inputs"))
                if got_flag != expect_non_nan_flag:
                    raise AssertionError(
                        f"{label}/{tgt}: requires_non_nan_inputs={got_flag}, expected {expect_non_nan_flag}"
                    )
            if expect_constants is not None:
                has_const = bool(chain.get("constants")) and int(chain.get("constants_bytes", 0)) > 0
                if has_const != expect_constants:
                    raise AssertionError(
                        f"{label}/{tgt}: constants present={has_const}, expected {expect_constants}"
                    )
            if expect_packed_inputs is not None:
                has_packed = any(
                    src.get("from") == "packed"
                    for st in chain.get("stages", [])
                    for src in st.get("inputs", [])
                )
                if has_packed != expect_packed_inputs:
                    raise AssertionError(
                        f"{label}/{tgt}: packed inputs present={has_packed}, expected {expect_packed_inputs}"
                    )
            if expect_stages is not None:
                n_st = len(chain.get("stages", []))
                if n_st != expect_stages:
                    raise AssertionError(f"{label}/{tgt}: stage count {n_st} != expected {expect_stages}")
            if prev_ys is not None:
                for oi, (py, vy) in enumerate(zip(prev_ys, vane_ys)):
                    if not np.array_equal(py.view(np.uint16), vy.view(np.uint16)):
                        raise AssertionError(f"{label}: h16 vs h17 output[{oi}] mismatch")
            prev_ys = vane_ys

            parts: List[str] = []
            for oi, (vane_y, ort_y) in enumerate(zip(vane_ys, ort_outs)):
                tag = f"out{oi} " if len(out_shapes) > 1 else ""
                if bit_exact:
                    au = vane_y.view(np.uint16)
                    bu = ort_y.view(np.uint16)
                    # ORT CPU Relu(-0.0) preserves -0.0 (0x8000) whereas IEEE maximum(+0.0, x)
                    # and ANE neRelu canonicalize -0.0 -> +0.0 (0x0000). Assert exact bit equality
                    # everywhere except that exact zero-sign canonicalization (vane=0x0000, ort=0x8000).
                    mismatch = (au != bu) & ~((au == 0x0000) & (bu == 0x8000))
                    if np.any(mismatch):
                        diff_idx = np.argwhere(mismatch)[0]
                        t = tuple(int(i) for i in diff_idx)
                        raise AssertionError(
                            f"{label}/{tgt} out[{oi}]: 0-ULP bit mismatch at {t}: vane=0x{int(au[t]):04x} ort=0x{int(bu[t]):04x}"
                        )
                    neg_zero_canon = int(np.sum((au == 0x0000) & (bu == 0x8000)))
                    parts.append(
                        f"{tag}0 ULP bit-exact ({neg_zero_canon} -0.0->+0.0 canon)"
                        if neg_zero_canon
                        else f"{tag}bit-exact (0 ULP)"
                    )
                else:
                    if np.any(~np.isfinite(vane_y)) or np.any(~np.isfinite(ort_y)):
                        raise AssertionError(f"{label}/{tgt} out[{oi}]: non-finite output detected")
                    diff = np.abs(vane_y.astype(np.float32) - ort_y.astype(np.float32))
                    max_abs = float(np.max(diff))
                    mean_abs = float(np.mean(diff))
                    rmse = float(np.sqrt(np.mean(diff * diff)))
                    ulp = max_fp16_ulp(vane_y, ort_y)
                    if max_ulp_limit is not None and ulp > max_ulp_limit:
                        raise AssertionError(
                            f"{label}/{tgt} out[{oi}]: max_ulp={ulp} > limit {max_ulp_limit} (max_abs={max_abs:.6g})"
                        )
                    if max_abs_limit is not None and max_abs > max_abs_limit:
                        raise AssertionError(
                            f"{label}/{tgt} out[{oi}]: max_abs={max_abs:.6g} > limit {max_abs_limit} (rmse={rmse:.6g}, ulp={ulp})"
                        )
                    if rmse_limit is not None and rmse > rmse_limit:
                        raise AssertionError(
                            f"{label}/{tgt} out[{oi}]: rmse={rmse:.6g} > limit {rmse_limit} (max_abs={max_abs:.6g})"
                        )
                    if check_top1:
                        ort_top1 = int(np.argmax(ort_y))
                        vane_top1 = int(np.argmax(vane_y))
                        if ort_top1 != vane_top1:
                            raise AssertionError(
                                f"{label}/{tgt} out[{oi}]: top-1 mismatch vane={vane_top1} != ort={ort_top1}"
                            )
                        parts.append(f"{tag}max_abs={max_abs:.4g}, rmse={rmse:.4g}, max_ulp={ulp}, top1={vane_top1}")
                    elif len(out_shapes) > 1:
                        parts.append(f"{tag}max_abs={max_abs:.4g}, mean_abs={mean_abs:.4g}, max_ulp={ulp}")
                    else:
                        parts.append(f"{tag}max_abs={max_abs:.4g}, rmse={rmse:.4g}, max_ulp={ulp}")
            summary = " | ".join(parts)
        return summary


def verify_case(
    label: str,
    vane_bin: Path,
    model_bytes: Optional[bytes],
    model_file: Optional[Path],
    feeds: List[Tuple[str, np.ndarray]],
    out_shape: Sequence[int],
    *,
    bit_exact: bool = False,
    max_ulp_limit: Optional[int] = None,
    max_abs_limit: Optional[float] = None,
    rmse_limit: Optional[float] = None,
    check_top1: bool = False,
    expect_non_nan_flag: Optional[bool] = None,
    expect_constants: Optional[bool] = None,
    partition: Optional[str] = None,
    validate_hwx: bool = False,
    check_tasks: Optional[Callable[[Dict[str, int]], None]] = None,
    targets: Sequence[str] = ("h16", "h17"),
    ort_model_bytes: Optional[bytes] = None,
) -> str:
    return verify_case_multi(
        label,
        vane_bin,
        model_bytes,
        model_file,
        feeds,
        [out_shape],
        bit_exact=bit_exact,
        max_ulp_limit=max_ulp_limit,
        max_abs_limit=max_abs_limit,
        rmse_limit=rmse_limit,
        check_top1=check_top1,
        expect_non_nan_flag=expect_non_nan_flag,
        expect_constants=expect_constants,
        partition=partition,
        validate_hwx=validate_hwx,
        check_tasks=check_tasks,
        targets=targets,
        ort_model_bytes=ort_model_bytes,
    )


def verify_compile_reject(
    label: str,
    vane_bin: Path,
    model_bytes: bytes,
    *,
    expected_substr: Optional[str] = None,
    targets: Sequence[str] = ("h16", "h17"),
) -> str:
    with tempfile.TemporaryDirectory(prefix="vane_ort_reject_") as td:
        work = Path(td)
        mpath = work / "model.onnx"
        mpath.write_bytes(model_bytes)
        last_err = ""
        for tgt in targets:
            out_dir = work / f"out_{tgt}"
            res = subprocess.run(
                [
                    str(vane_bin),
                    "compile-onnx",
                    "--target",
                    tgt,
                    "--model",
                    str(mpath),
                    "--out-dir",
                    str(out_dir),
                ],
                capture_output=True,
                text=True,
            )
            if res.returncode == 0:
                raise AssertionError(
                    f"{label}/{tgt}: expected vane compile-onnx to reject, but succeeded"
                )
            combined = (res.stderr + "\n" + res.stdout).strip()
            if expected_substr is not None and expected_substr not in combined:
                raise AssertionError(
                    f"{label}/{tgt}: expected error containing {expected_substr!r}, got: {combined}"
                )
            last_err = combined.splitlines()[0] if combined else f"exit={res.returncode}"
        return f"rejected on {','.join(targets)} ({last_err})"


def _quantize_sym_per_ch(w_raw: np.ndarray, qmax: int) -> Tuple[np.ndarray, np.ndarray]:
    w_f32 = np.asarray(w_raw, dtype=np.float32)
    cout = w_f32.shape[0]
    flat = w_f32.reshape(cout, -1)
    absmax = np.max(np.abs(flat), axis=1)
    scales_f32 = np.maximum(absmax / float(qmax), 2.0 ** -10)
    scales_f16 = _canon_ne_norm(scales_f32.astype("<f2"))
    q = np.clip(np.round(flat / scales_f16.astype(np.float32)[:, None]), -qmax, qmax).astype(np.int16)
    return q.reshape(w_f32.shape), scales_f16


def _palettize_k(w_raw: np.ndarray, k: int) -> Tuple[np.ndarray, np.ndarray]:
    flat = np.asarray(w_raw, dtype=np.float32).ravel()
    qs = np.linspace(0.0, 1.0, k)
    centers = np.quantile(flat, qs).astype(np.float32)
    for _ in range(8):
        idx = np.argmin(np.abs(flat[:, None] - centers[None, :]), axis=1)
        for c in range(k):
            mask = idx == c
            if np.any(mask):
                centers[c] = float(np.mean(flat[mask]))
    cb_f16 = _canon_ne_norm(centers.astype("<f2"))
    idx = np.argmin(np.abs(flat[:, None] - cb_f16.astype(np.float32)[None, :]), axis=1).astype(np.uint8)
    return cb_f16, idx.reshape(w_raw.shape)


def build_llm_decoder_1block_onnx(
    rng: np.random.Generator,
    *,
    d_model: int,
    h_q: int,
    h_kv: int,
    mlp_dim: int,
    w_len: int,
    p_len: int,
    graph_name: str = "llm_decoder_1block",
) -> bytes:
    """Build a compact 1-block quantized (INT4 + PAL4) channels-first LLM decoder ONNX (opset 23).

    Inputs (6): x [1,D,1,W], cos [1,1,d_h/2,W], sin [1,1,d_h/2,W],
                mask [1,1,W,P+W], k_cache [1,H_kv,P,d_h], v_cache [1,H_kv,P,d_h].
    Outputs (3): y [1,D,1,W], k_new [1,H_kv,P+W,d_h], v_new [1,H_kv,P+W,d_h].
    """
    assert d_model % h_q == 0 and h_q % h_kv == 0
    head_dim = d_model // h_q
    assert head_dim % 2 == 0
    half_d = head_dim // 2
    kv_dim = h_kv * head_dim
    gqa_rep = h_q // h_kv
    t_len = p_len + w_len

    conv1x1 = [
        _pb_attr_ints("kernel_shape", [1, 1]),
        _pb_attr_ints("strides", [1, 1]),
        _pb_attr_ints("pads", [0, 0, 0, 0]),
    ]
    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", _canon_ne_norm(np.array([head_dim ** -0.5], dtype="<f2"))),
    ]
    extra: List[bytes] = [
        _pb_tensor_i64("c0", [0]),
        _pb_tensor_i64("c1", [1]),
        _pb_tensor_i64("c_half", [half_d]),
        _pb_tensor_i64("c_hd", [head_dim]),
        _pb_tensor_i64("ax1", [1]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_qh", [1, h_q, head_dim, w_len]),
        _pb_tensor_i64("sh_kvh", [1, h_kv, head_dim, w_len]),
        _pb_tensor_i64("sh_flat", [1, d_model, 1, w_len]),
    ] + [_pb_tensor_i64(f"hidx_{i}", [i]) for i in range(h_kv + 1)]
    nodes: List[bytes] = []

    def _emit_cf_rmsnorm(pfx: str, inp: str, out: str) -> None:
        sc = _canon_ne_norm(rng.uniform(0.75, 1.25, size=(d_model,)))
        inits.append((f"{pfx}_sc", sc))
        nodes.extend([
            _pb_node("Transpose", f"{pfx}_trin", [inp], [f"{pfx}_tin"], [_pb_attr_ints("perm", [0, 2, 3, 1])]),
            _pb_node("RMSNormalization", f"{pfx}_rms", [f"{pfx}_tin", f"{pfx}_sc"], [f"{pfx}_n"],
                     [_pb_attr_int("axis", -1), _pb_attr_float("epsilon", 1e-5)]),
            _pb_node("Transpose", f"{pfx}_trout", [f"{pfx}_n"], [out], [_pb_attr_ints("perm", [0, 3, 1, 2])]),
        ])

    def _emit_quant_conv1x1(pfx: str, inp: str, out: str, cout: int, cin: int, fmt: str) -> None:
        scale_lim = 0.6 / np.sqrt(float(cin))
        w_raw = rng.uniform(-scale_lim, scale_lim, size=(cout, cin, 1, 1))
        w_nm = f"{pfx}_w"
        if fmt == "int4":
            q, s = _quantize_sym_per_ch(w_raw, 7)
            extra.append(_pb_tensor_quant_raw(f"{pfx}_wq", ONNX_INT4, [cout, cin, 1, 1],
                                              _pack_4bit_nibbles(_signed4_to_nibbles(q))))
            inits.append((f"{pfx}_ws", s))
            nodes.append(_pb_dequant_node(f"{pfx}_deq", f"{pfx}_wq", f"{pfx}_ws", w_nm, axis=0))
        elif fmt == "pal4":
            cb, idx = _palettize_k(w_raw, 16)
            inits.append((f"{pfx}_cb", cb))
            extra.append(_pb_tensor_quant_raw(f"{pfx}_iq", ONNX_UINT4, [cout, cin, 1, 1], _pack_4bit_nibbles(idx)))
            nodes.append(_pb_cast_i64_node(f"{pfx}_cast", f"{pfx}_iq", f"{pfx}_i64"))
            nodes.append(_pb_gather_node(f"{pfx}_gath", f"{pfx}_cb", f"{pfx}_i64", w_nm, axis=0))
        else:
            raise ValueError(fmt)
        nodes.append(_pb_node("Conv", f"{pfx}_conv", [inp, w_nm], [out], conv1x1))

    def _emit_rope(pfx: str, inp: str, out: str) -> None:
        nodes.extend([
            _pb_node("Slice", f"{pfx}_s0", [inp, "c0", "c_half", "ax2", "c1"], [f"{pfx}_lo"]),
            _pb_node("Slice", f"{pfx}_s1", [inp, "c_half", "c_hd", "ax2", "c1"], [f"{pfx}_hi"]),
            _pb_node("Neg", f"{pfx}_neg", [f"{pfx}_hi"], [f"{pfx}_nhi"]),
            _pb_node("Mul", f"{pfx}_m1", [f"{pfx}_lo", "cos"], [f"{pfx}_lc"]),
            _pb_node("Mul", f"{pfx}_m2", [f"{pfx}_nhi", "sin"], [f"{pfx}_ns"]),
            _pb_node("Add", f"{pfx}_a1", [f"{pfx}_lc", f"{pfx}_ns"], [f"{pfx}_rlo"]),
            _pb_node("Mul", f"{pfx}_m3", [f"{pfx}_hi", "cos"], [f"{pfx}_hc"]),
            _pb_node("Mul", f"{pfx}_m4", [f"{pfx}_lo", "sin"], [f"{pfx}_ls"]),
            _pb_node("Add", f"{pfx}_a2", [f"{pfx}_hc", f"{pfx}_ls"], [f"{pfx}_rhi"]),
            _pb_node("Concat", f"{pfx}_cat", [f"{pfx}_rlo", f"{pfx}_rhi"], [out], [_pb_attr_int("axis", 2)]),
        ])

    # 1. Pre-attention RMSNorm + Q/K/V projections (INT4 + PAL4)
    _emit_cf_rmsnorm("rms1", "x", "x_norm1")
    _emit_quant_conv1x1("q", "x_norm1", "q_p", d_model, d_model, "int4")
    _emit_quant_conv1x1("k", "x_norm1", "k_p", kv_dim, d_model, "int4")
    _emit_quant_conv1x1("v", "x_norm1", "v_p", kv_dim, d_model, "pal4")
    nodes.extend([
        _pb_node("Reshape", "rsh_q", ["q_p", "sh_qh"], ["q_h"]),
        _pb_node("Reshape", "rsh_k", ["k_p", "sh_kvh"], ["k_h"]),
        _pb_node("Reshape", "rsh_v", ["v_p", "sh_kvh"], ["v_h"]),
    ])

    # 2. Half-split RoPE on Q and K
    _emit_rope("rope_q", "q_h", "q_rot")
    _emit_rope("rope_k", "k_h", "k_rot")

    # 3. KV cache append along H sequence axis 2 -> [1, H_kv, T, d_h]
    nodes.extend([
        _pb_node("Transpose", "tr_k_rot", ["k_rot"], ["k_rot_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Transpose", "tr_v_cur", ["v_h"], ["v_cur_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Concat", "cat_k_new", ["k_cache", "k_rot_t"], ["k_new"], [_pb_attr_int("axis", 2)]),
        _pb_node("Concat", "cat_v_new", ["v_cache", "v_cur_t"], ["v_new"], [_pb_attr_int("axis", 2)]),
    ])

    # 4. GQA repeat along head axis 1 -> [1, H_q, T, d_h]
    k_rep_ins: List[str] = []
    v_rep_ins: List[str] = []
    for h in range(h_kv):
        nodes.append(_pb_node("Slice", f"sl_kh_{h}", ["k_new", f"hidx_{h}", f"hidx_{h + 1}", "ax1", "c1"], [f"kh_{h}"]))
        nodes.append(_pb_node("Slice", f"sl_vh_{h}", ["v_new", f"hidx_{h}", f"hidx_{h + 1}", "ax1", "c1"], [f"vh_{h}"]))
        k_rep_ins.extend([f"kh_{h}"] * gqa_rep)
        v_rep_ins.extend([f"vh_{h}"] * gqa_rep)
    nodes.append(_pb_node("Concat", "cat_k_rep", k_rep_ins, ["k_rep"], [_pb_attr_int("axis", 1)]))
    nodes.append(_pb_node("Concat", "cat_v_rep", v_rep_ins, ["v_rep"], [_pb_attr_int("axis", 1)]))

    # 5. 4D batched MatMul attention + scale + additive causal mask + Softmax + O-proj (PAL4) + residual
    nodes.extend([
        _pb_node("Transpose", "tr_q", ["q_rot"], ["q_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Transpose", "tr_k_rep", ["k_rep"], ["k_rep_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "mm_qk", ["q_t", "k_rep_t"], ["qk_raw"]),
        _pb_node("Mul", "mul_scale", ["qk_raw", "attn_scale"], ["qk_scaled"]),
        _pb_node("Add", "add_mask", ["qk_scaled", "mask"], ["qk_masked"]),
        _pb_node("Softmax", "sm_attn", ["qk_masked"], ["attn_probs"], [_pb_attr_int("axis", -1)]),
        _pb_node("MatMul", "mm_av", ["attn_probs", "v_rep"], ["av_t"]),
        _pb_node("Transpose", "tr_av", ["av_t"], ["av_h"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "rsh_av", ["av_h", "sh_flat"], ["av_flat"]),
    ])
    _emit_quant_conv1x1("o", "av_flat", "attn_out", d_model, d_model, "pal4")
    nodes.append(_pb_node("Add", "res1", ["x", "attn_out"], ["x1"]))

    # 6. Post-attention RMSNorm + SwiGLU FFN (INT4 gate + SiLU + PAL4 up + INT4 down) + residual
    _emit_cf_rmsnorm("rms2", "x1", "x_norm2")
    _emit_quant_conv1x1("gate", "x_norm2", "gate_lin", mlp_dim, d_model, "int4")
    nodes.extend([
        _pb_node("Sigmoid", "gate_sig", ["gate_lin"], ["gate_s"]),
        _pb_node("Mul", "gate_silu", ["gate_lin", "gate_s"], ["gate_act"]),
    ])
    _emit_quant_conv1x1("up", "x_norm2", "up_lin", mlp_dim, d_model, "pal4")
    nodes.append(_pb_node("Mul", "swiglu_mul", ["gate_act", "up_lin"], ["ffn_h"]))
    _emit_quant_conv1x1("down", "ffn_h", "ffn_out", d_model, mlp_dim, "int4")
    nodes.append(_pb_node("Add", "res2", ["x1", "ffn_out"], ["y"]))

    return _pb_model(
        graph_name,
        [
            ("x", [1, d_model, 1, w_len]),
            ("cos", [1, 1, half_d, w_len]),
            ("sin", [1, 1, half_d, w_len]),
            ("mask", [1, 1, w_len, t_len]),
            ("k_cache", [1, h_kv, p_len, head_dim]),
            ("v_cache", [1, h_kv, p_len, head_dim]),
        ],
        [
            ("y", [1, d_model, 1, w_len]),
            ("k_new", [1, h_kv, t_len, head_dim]),
            ("v_new", [1, h_kv, t_len, head_dim]),
        ],
        nodes,
        initializers=inits,
        opset=23,
        extra_initializers=extra,
    )


def build_whisper_enc_dec_1block_onnx(
    rng: np.random.Generator,
    *,
    quant_mode: str = "fp16",
    d_model: int = 16,
    num_heads: int = 4,
    ffn_dim: int = 32,
    t_mel: int = 32,
    t_dec: int = 8,
    graph_name: str = "whisper_enc_dec_1block",
) -> bytes:
    """Build a compact end-to-end Whisper Encoder + Cross-Attention Decoder block (opset 21).

    Inputs (3): mel [1, D, T_mel], dec_in [1, D, T_dec], dec_mask [1, 1, T_dec, T_dec].
    Outputs (2): enc_out [1, D, T_mel/2], dec_out [1, D, T_dec].
    """
    assert d_model % num_heads == 0 and t_mel % 2 == 0
    head_dim = d_model // num_heads
    t_enc = t_mel // 2

    conv1d_k1 = [
        _pb_attr_ints("kernel_shape", [1]),
        _pb_attr_ints("strides", [1]),
        _pb_attr_ints("pads", [0, 0]),
    ]
    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", _canon_ne_norm(np.array([head_dim ** -0.5], dtype="<f2"))),
    ]
    extra: List[bytes] = [
        _pb_tensor_i64("ax1", [1]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_enc_h", [1, num_heads, head_dim, t_enc]),
        _pb_tensor_i64("sh_dec_h", [1, num_heads, head_dim, t_dec]),
        _pb_tensor_i64("sh_enc_3d", [1, d_model, t_enc]),
        _pb_tensor_i64("sh_dec_3d", [1, d_model, t_dec]),
    ]
    nodes: List[bytes] = []

    def _emit_cf3d_ln(pfx: str, inp: str, out: str) -> None:
        g = _canon_ne_norm(rng.uniform(0.75, 1.25, size=(d_model,)))
        b = _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(d_model,)))
        inits.append((f"{pfx}_g", g))
        inits.append((f"{pfx}_b", b))
        nodes.extend([
            _pb_node("Unsqueeze", f"{pfx}_u1", [inp, "ax1"], [f"{pfx}_u"]),
            _pb_node("Transpose", f"{pfx}_tr1", [f"{pfx}_u"], [f"{pfx}_t1"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("LayerNormalization", f"{pfx}_ln", [f"{pfx}_t1", f"{pfx}_g", f"{pfx}_b"], [f"{pfx}_n"],
                     [_pb_attr_int("axis", -1), _pb_attr_float("epsilon", 1e-5)]),
            _pb_node("Transpose", f"{pfx}_tr2", [f"{pfx}_n"], [f"{pfx}_t2"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Squeeze", f"{pfx}_s1", [f"{pfx}_t2", "ax1"], [out]),
        ])

    def _emit_conv1d_k1(pfx: str, inp: str, out: str, cout: int, cin: int, fmt: str) -> None:
        scale_lim = 0.5 / np.sqrt(float(cin))
        w_raw = rng.uniform(-scale_lim, scale_lim, size=(cout, cin, 1))
        b_arr = _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(cout,)))
        w_nm = f"{pfx}_w"
        b_nm = f"{pfx}_b"
        inits.append((b_nm, b_arr))
        if fmt == "fp16":
            inits.append((w_nm, _canon_ne_norm(w_raw)))
        elif fmt == "int4":
            q, s = _quantize_sym_per_ch(w_raw, 7)
            extra.append(_pb_tensor_quant_raw(f"{pfx}_wq", ONNX_INT4, [cout, cin, 1],
                                              _pack_4bit_nibbles(_signed4_to_nibbles(q))))
            inits.append((f"{pfx}_ws", s))
            nodes.append(_pb_dequant_node(f"{pfx}_deq", f"{pfx}_wq", f"{pfx}_ws", w_nm, axis=0))
        elif fmt == "pal4":
            cb, idx = _palettize_k(w_raw, 16)
            inits.append((f"{pfx}_cb", cb))
            extra.append(_pb_tensor_quant_raw(f"{pfx}_iq", ONNX_UINT4, [cout, cin, 1], _pack_4bit_nibbles(idx)))
            nodes.append(_pb_cast_i64_node(f"{pfx}_cast", f"{pfx}_iq", f"{pfx}_i64"))
            nodes.append(_pb_gather_node(f"{pfx}_gath", f"{pfx}_cb", f"{pfx}_i64", w_nm, axis=0))
        else:
            raise ValueError(fmt)
        nodes.append(_pb_node("Conv", f"{pfx}_conv", [inp, w_nm, b_nm], [out], conv1d_k1))

    # 1. Whisper 1D-Conv audio stem: Conv1D(k=3,s=1,pad=[1,1]) + Gelu -> Conv1D(k=3,s=2,pad=[1,1]) + Gelu
    stem_lim = 0.4 / np.sqrt(float(d_model * 3))
    inits.extend([
        ("wc1", _canon_ne_norm(rng.uniform(-stem_lim, stem_lim, size=(d_model, d_model, 3)))),
        ("bc1", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(d_model,)))),
        ("wc2", _canon_ne_norm(rng.uniform(-stem_lim, stem_lim, size=(d_model, d_model, 3)))),
        ("bc2", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(d_model,)))),
    ])
    nodes.extend([
        _pb_node("Conv", "fe_conv1", ["mel", "wc1", "bc1"], ["fe1"],
                 [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("strides", [1]), _pb_attr_ints("pads", [1, 1])]),
        _pb_node("Gelu", "fe_gelu1", ["fe1"], ["fe1g"]),
        _pb_node("Conv", "fe_conv2", ["fe1g", "wc2", "bc2"], ["fe2"],
                 [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("strides", [2]), _pb_attr_ints("pads", [1, 1])]),
        _pb_node("Gelu", "fe_gelu2", ["fe2"], ["enc_in"]),
    ])

    q_fmt = quant_mode
    pal_fmt = "pal4" if quant_mode != "fp16" else "fp16"

    # 2. Encoder block: LayerNorm -> QKV Split(3) -> Unsqueeze/Reshape -> bidirectional attn -> Gelu FFN
    _emit_cf3d_ln("enc_ln1", "enc_in", "enc_n1")
    _emit_conv1d_k1("enc_qkv", "enc_n1", "enc_qkv_cat", 3 * d_model, d_model, q_fmt)
    nodes.extend([
        _pb_node("Split", "enc_qkv_split", ["enc_qkv_cat"], ["enc_q", "enc_k", "enc_v"],
                 [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)]),
        _pb_node("Unsqueeze", "enc_q_usq", ["enc_q", "ax2"], ["enc_q4"]),
        _pb_node("Reshape", "enc_q_rsh", ["enc_q4", "sh_enc_h"], ["enc_qh"]),
        _pb_node("Reshape", "enc_k_rsh", ["enc_k", "sh_enc_h"], ["enc_kh"]),
        _pb_node("Reshape", "enc_v_rsh", ["enc_v", "sh_enc_h"], ["enc_vh"]),
        _pb_node("Transpose", "enc_q_tr", ["enc_qh"], ["enc_qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Transpose", "enc_v_tr", ["enc_vh"], ["enc_vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "enc_mm_qk", ["enc_qt", "enc_kh"], ["enc_qk"]),
        _pb_node("Mul", "enc_sc_qk", ["enc_qk", "attn_scale"], ["enc_qks"]),
        _pb_node("Softmax", "enc_sm", ["enc_qks"], ["enc_probs"], [_pb_attr_int("axis", -1)]),
        _pb_node("MatMul", "enc_mm_av", ["enc_probs", "enc_vt"], ["enc_avt"]),
        _pb_node("Transpose", "enc_av_tr", ["enc_avt"], ["enc_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "enc_av_rsh", ["enc_avh", "sh_enc_3d"], ["enc_av"]),
    ])
    _emit_conv1d_k1("enc_o", "enc_av", "enc_attn", d_model, d_model, pal_fmt)
    nodes.append(_pb_node("Add", "enc_res1", ["enc_in", "enc_attn"], ["enc_x1"]))

    _emit_cf3d_ln("enc_ln2", "enc_x1", "enc_n2")
    _emit_conv1d_k1("enc_fc1", "enc_n2", "enc_f1", ffn_dim, d_model, q_fmt)
    nodes.append(_pb_node("Gelu", "enc_ffn_gelu", ["enc_f1"], ["enc_f1g"]))
    _emit_conv1d_k1("enc_fc2", "enc_f1g", "enc_ffn", d_model, ffn_dim, pal_fmt)
    nodes.append(_pb_node("Add", "enc_res2", ["enc_x1", "enc_ffn"], ["enc_out"]))

    # 3. Decoder block: causal self-attention -> cross-attention (over enc_out) -> Gelu FFN
    _emit_cf3d_ln("dec_ln1", "dec_in", "dec_n1")
    _emit_conv1d_k1("dec_qkv", "dec_n1", "dec_qkv_cat", 3 * d_model, d_model, q_fmt)
    nodes.extend([
        _pb_node("Split", "dec_qkv_split", ["dec_qkv_cat"], ["dec_q", "dec_k", "dec_v"],
                 [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)]),
        _pb_node("Reshape", "dec_q_rsh", ["dec_q", "sh_dec_h"], ["dec_qh"]),
        _pb_node("Reshape", "dec_k_rsh", ["dec_k", "sh_dec_h"], ["dec_kh"]),
        _pb_node("Reshape", "dec_v_rsh", ["dec_v", "sh_dec_h"], ["dec_vh"]),
        _pb_node("Transpose", "dec_q_tr", ["dec_qh"], ["dec_qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Transpose", "dec_v_tr", ["dec_vh"], ["dec_vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "dec_mm_qk", ["dec_qt", "dec_kh"], ["dec_qk"]),
        _pb_node("Mul", "dec_sc_qk", ["dec_qk", "attn_scale"], ["dec_qks"]),
        _pb_node("Add", "dec_add_mask", ["dec_qks", "dec_mask"], ["dec_qkm"]),
        _pb_node("Softmax", "dec_sm", ["dec_qkm"], ["dec_probs"], [_pb_attr_int("axis", -1)]),
        _pb_node("MatMul", "dec_mm_av", ["dec_probs", "dec_vt"], ["dec_avt"]),
        _pb_node("Transpose", "dec_av_tr", ["dec_avt"], ["dec_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "dec_av_rsh", ["dec_avh", "sh_dec_3d"], ["dec_av"]),
    ])
    _emit_conv1d_k1("dec_o", "dec_av", "dec_sa", d_model, d_model, pal_fmt)
    nodes.append(_pb_node("Add", "dec_res1", ["dec_in", "dec_sa"], ["dec_x1"]))

    _emit_cf3d_ln("dec_ln2", "dec_x1", "dec_n2")
    _emit_conv1d_k1("xa_q", "dec_n2", "xa_q3", d_model, d_model, q_fmt)
    _emit_conv1d_k1("xa_kv", "enc_out", "xa_kv_cat", 2 * d_model, d_model, pal_fmt)
    nodes.extend([
        _pb_node("Split", "xa_kv_split", ["xa_kv_cat"], ["xa_k3", "xa_v3"],
                 [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 2)]),
        _pb_node("Reshape", "xa_q_rsh", ["xa_q3", "sh_dec_h"], ["xa_qh"]),
        _pb_node("Reshape", "xa_k_rsh", ["xa_k3", "sh_enc_h"], ["xa_kh"]),
        _pb_node("Reshape", "xa_v_rsh", ["xa_v3", "sh_enc_h"], ["xa_vh"]),
        _pb_node("Transpose", "xa_q_tr", ["xa_qh"], ["xa_qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Transpose", "xa_v_tr", ["xa_vh"], ["xa_vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "xa_mm_qk", ["xa_qt", "xa_kh"], ["xa_qk"]),
        _pb_node("Mul", "xa_sc_qk", ["xa_qk", "attn_scale"], ["xa_qks"]),
        _pb_node("Softmax", "xa_sm", ["xa_qks"], ["xa_probs"], [_pb_attr_int("axis", -1)]),
        _pb_node("MatMul", "xa_mm_av", ["xa_probs", "xa_vt"], ["xa_avt"]),
        _pb_node("Transpose", "xa_av_tr", ["xa_avt"], ["xa_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "xa_av_rsh", ["xa_avh", "sh_dec_3d"], ["xa_av"]),
    ])
    _emit_conv1d_k1("xa_o", "xa_av", "dec_xa", d_model, d_model, q_fmt)
    nodes.append(_pb_node("Add", "dec_res2", ["dec_x1", "dec_xa"], ["dec_x2"]))

    _emit_cf3d_ln("dec_ln3", "dec_x2", "dec_n3")
    _emit_conv1d_k1("dec_fc1", "dec_n3", "dec_f1", ffn_dim, d_model, q_fmt)
    nodes.append(_pb_node("Gelu", "dec_ffn_gelu", ["dec_f1"], ["dec_f1g"]))
    _emit_conv1d_k1("dec_fc2", "dec_f1g", "dec_ffn", d_model, ffn_dim, pal_fmt)
    nodes.extend([
        _pb_node("Add", "dec_res3", ["dec_x2", "dec_ffn"], ["dec_pre"]),
        _pb_node("Unsqueeze", "dec_out_usq", ["dec_pre", "ax2"], ["dec_pre4"]),
        _pb_node("Squeeze", "dec_out_sq", ["dec_pre4", "ax2"], ["dec_out"]),
    ])

    return _pb_model(
        graph_name,
        [
            ("mel", [1, d_model, t_mel]),
            ("dec_in", [1, d_model, t_dec]),
            ("dec_mask", [1, 1, t_dec, t_dec]),
        ],
        [
            ("enc_out", [1, d_model, t_enc]),
            ("dec_out", [1, d_model, t_dec]),
        ],
        nodes,
        initializers=inits,
        opset=21,
        extra_initializers=extra,
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="ORT differential tests for Vane v3")
    ap.add_argument("--vane", required=True, help="Path to vane CLI binary")
    ap.add_argument("--repo-root", default=".", help="Repository root containing tests/models/")
    ap.add_argument("--seed", type=int, default=20261213, help="Base PRNG seed")
    args = ap.parse_args()

    vane_bin = Path(args.vane).resolve()
    repo_root = Path(args.repo_root).resolve()
    rng = np.random.default_rng(args.seed)

    results: List[Tuple[str, str]] = []

    def record(name: str, info: str) -> None:
        print(f"[PASS] {name}: {info}", flush=True)
        results.append((name, info))

    def run_and_record(
        label: str,
        model_bytes: Optional[bytes],
        feeds: List[Tuple[str, np.ndarray]],
        out_shape: Sequence[int],
        *,
        model_file: Optional[Path] = None,
        bit_exact: bool = False,
        max_ulp_limit: Optional[int] = None,
        max_abs_limit: Optional[float] = None,
        rmse_limit: Optional[float] = None,
        check_top1: bool = False,
        expect_non_nan_flag: Optional[bool] = None,
        expect_constants: Optional[bool] = None,
        partition: Optional[str] = None,
        validate_hwx: bool = False,
        check_tasks: Optional[Callable[[Dict[str, int]], None]] = None,
        targets: Sequence[str] = ("h16", "h17"),
        ort_model_bytes: Optional[bytes] = None,
    ) -> None:
        info = verify_case(
            label,
            vane_bin,
            model_bytes,
            model_file,
            feeds,
            out_shape,
            bit_exact=bit_exact,
            max_ulp_limit=max_ulp_limit,
            max_abs_limit=max_abs_limit,
            rmse_limit=rmse_limit,
            check_top1=check_top1,
            expect_non_nan_flag=expect_non_nan_flag,
            expect_constants=expect_constants,
            partition=partition,
            validate_hwx=validate_hwx,
            check_tasks=check_tasks,
            targets=targets,
            ort_model_bytes=ort_model_bytes,
        )
        record(label, info)

    def run_and_record_multi(
        label: str,
        model_bytes: Optional[bytes],
        feeds: List[Tuple[str, np.ndarray]],
        out_shapes: Sequence[Sequence[int]],
        *,
        model_file: Optional[Path] = None,
        bit_exact: bool = False,
        max_ulp_limit: Optional[int] = None,
        max_abs_limit: Optional[float] = None,
        rmse_limit: Optional[float] = None,
        expect_non_nan_flag: Optional[bool] = None,
        expect_constants: Optional[bool] = None,
        expect_packed_inputs: Optional[bool] = None,
        expect_stages: Optional[int] = None,
        partition: Optional[str] = None,
        validate_hwx: bool = False,
        check_tasks: Optional[Callable[[Dict[str, int]], None]] = None,
        targets: Sequence[str] = ("h16", "h17"),
    ) -> None:
        info = verify_case_multi(
            label,
            vane_bin,
            model_bytes,
            model_file,
            feeds,
            out_shapes,
            bit_exact=bit_exact,
            max_ulp_limit=max_ulp_limit,
            max_abs_limit=max_abs_limit,
            rmse_limit=rmse_limit,
            expect_non_nan_flag=expect_non_nan_flag,
            expect_constants=expect_constants,
            expect_packed_inputs=expect_packed_inputs,
            expect_stages=expect_stages,
            partition=partition,
            validate_hwx=validate_hwx,
            check_tasks=check_tasks,
            targets=targets,
        )
        record(label, info)

    def run_and_record_reject(
        label: str,
        model_bytes: bytes,
        *,
        expected_substr: Optional[str] = None,
        targets: Sequence[str] = ("h16", "h17"),
    ) -> None:
        info = verify_compile_reject(
            label,
            vane_bin,
            model_bytes,
            expected_substr=expected_substr,
            targets=targets,
        )
        record(label, info)

    # ------------------------------------------------------------------
    # 1. Relu: randomized + FP16 edge cases (0 ULP bit-exact vs ORT)
    # ------------------------------------------------------------------
    edge_bits = np.array(
        [
            0x0000, 0x8000, 0x3C00, 0xBC00, 0x4200, 0xC200,
            0x0001, 0x8001, 0x03FF, 0x83FF, 0x0400, 0x8400,
            0x7BFF, 0xFBFF, 0x7C00, 0xFC00,
        ],
        dtype=np.uint16,
    )
    for idx, shape in enumerate(([1, 4, 4, 8], [1, 3, 5, 7], [1, 16, 8, 8])):
        n_elem = int(np.prod(shape))
        raw_x = rng.uniform(-8.0, 8.0, size=n_elem).astype("<f2")
        # Inject all non-NaN FP16 edge bit patterns into the tensor.
        raw_bits = raw_x.view(np.uint16).copy()
        raw_bits[: len(edge_bits)] = edge_bits
        x = raw_bits.view("<f2").reshape(shape)
        m = _pb_model("relu_rand", [("x", shape)], [("y", shape)], [_pb_node("Relu", "r0", ["x"], ["y"])])
        run_and_record(
            f"Relu random+edges {shape}",
            m,
            [("x", x)],
            shape,
            bit_exact=True,
            expect_non_nan_flag=True,
        )

    # ------------------------------------------------------------------
    # 2. Sub: same-shape, broadcasting, and Relu composition (<= 1 ULP vs ORT)
    # ------------------------------------------------------------------
    sub_cases = [
        ("same-shape [1,4,4,8]", [1, 4, 4, 8], [1, 4, 4, 8], [1, 4, 4, 8]),
        ("same-shape odd width [1,3,5,7]", [1, 3, 5, 7], [1, 3, 5, 7], [1, 3, 5, 7]),
        ("bcast channel [1,4,4,8]-[1,4,1,1]", [1, 4, 4, 8], [1, 4, 1, 1], [1, 4, 4, 8]),
        ("bcast spatial [1,4,4,8]-[1,1,4,8]", [1, 4, 4, 8], [1, 1, 4, 8], [1, 4, 4, 8]),
        ("bcast cw [1,4,4,8]-[1,4,1,8]", [1, 4, 4, 8], [1, 4, 1, 8], [1, 4, 4, 8]),
        ("bcast w [1,4,4,8]-[1,1,1,8]", [1, 4, 4, 8], [1, 1, 1, 8], [1, 4, 4, 8]),
        ("bcast scalar [1,4,4,8]-[1,1,1,1]", [1, 4, 4, 8], [1, 1, 1, 1], [1, 4, 4, 8]),
        ("bcast row [1,4,4,8]-[1,4,4,1]", [1, 4, 4, 8], [1, 4, 4, 1], [1, 4, 4, 8]),
    ]
    for desc, a_sh, b_sh, y_sh in sub_cases:
        a = rng.uniform(-16.0, 16.0, size=a_sh).astype("<f2")
        b = rng.uniform(-16.0, 16.0, size=b_sh).astype("<f2")
        m = _pb_model(
            "sub_rand",
            [("a", a_sh), ("b", b_sh)],
            [("y", y_sh)],
            [_pb_node("Sub", "s0", ["a", "b"], ["y"])],
        )
        run_and_record(
            f"Sub {desc}",
            m,
            [("a", a), ("b", b)],
            y_sh,
            max_ulp_limit=1,
            expect_non_nan_flag=False,
        )

    # Add: same-shape & broadcasting (≤ 1 ULP vs ORT)
    add_cases = [
        ("same-shape [1,4,4,8]", [1, 4, 4, 8], [1, 4, 4, 8], [1, 4, 4, 8]),
        ("bcast channel [1,4,4,8]+[1,4,1,1]", [1, 4, 4, 8], [1, 4, 1, 1], [1, 4, 4, 8]),
        ("bcast spatial [1,4,4,8]+[1,1,4,8]", [1, 4, 4, 8], [1, 1, 4, 8], [1, 4, 4, 8]),
        ("bcast scalar [1,4,4,8]+[1,1,1,1]", [1, 4, 4, 8], [1, 1, 1, 1], [1, 4, 4, 8]),
    ]
    for desc, a_sh, b_sh, y_sh in add_cases:
        a = rng.uniform(-16.0, 16.0, size=a_sh).astype("<f2")
        b = rng.uniform(-16.0, 16.0, size=b_sh).astype("<f2")
        m = _pb_model(
            "add_rand",
            [("a", a_sh), ("b", b_sh)],
            [("y", y_sh)],
            [_pb_node("Add", "a0", ["a", "b"], ["y"])],
        )
        run_and_record(
            f"Add {desc}",
            m,
            [("a", a), ("b", b)],
            y_sh,
            max_ulp_limit=1,
            expect_non_nan_flag=False,
        )

    # Sub(x, Relu(y)) composition
    sh = [1, 4, 6, 8]
    a = rng.uniform(-8.0, 8.0, size=sh).astype("<f2")
    b = rng.uniform(-8.0, 8.0, size=sh).astype("<f2")
    m_sub_relu = _pb_model(
        "sub_relu",
        [("a", sh), ("b", sh)],
        [("y", sh)],
        [
            _pb_node("Relu", "r0", ["b"], ["rb"]),
            _pb_node("Sub", "s0", ["a", "rb"], ["y"]),
        ],
    )
    run_and_record(
        "Sub(a, Relu(b))",
        m_sub_relu,
        [("a", a), ("b", b)],
        sh,
        max_ulp_limit=1,
        expect_non_nan_flag=True,
    )

    # ------------------------------------------------------------------
    # 3. Conv: dense 1x1, dense 3x3, depthwise 3x3, bias/no-bias,
    #    NOTSET/VALID/SAME_UPPER/SAME_LOWER, strides (1,1)/(2,2)/(1,2)
    # ------------------------------------------------------------------
    conv_specs = [
        ("dense 1x1 bias", [1, 4, 8, 8], [6, 4, 1, 1], True, 1, (1, 1), "NOTSET", (0, 0, 0, 0), [1, 6, 8, 8]),
        ("dense 3x3 pad1 bias", [1, 4, 8, 8], [6, 4, 3, 3], True, 1, (1, 1), "NOTSET", (1, 1, 1, 1), [1, 6, 8, 8]),
        ("dense 3x3 pad1 nobias", [1, 3, 7, 9], [5, 3, 3, 3], False, 1, (1, 1), "NOTSET", (1, 1, 1, 1), [1, 5, 7, 9]),
        ("dense 3x3 VALID", [1, 4, 8, 8], [4, 4, 3, 3], True, 1, (1, 1), "VALID", None, [1, 4, 6, 6]),
        ("dense 3x3 SAME_UPPER s2", [1, 4, 7, 7], [6, 4, 3, 3], True, 1, (2, 2), "SAME_UPPER", None, [1, 6, 4, 4]),
        ("dense 3x3 SAME_LOWER s2", [1, 4, 8, 8], [6, 4, 3, 3], True, 1, (2, 2), "SAME_LOWER", None, [1, 6, 4, 4]),
        ("dense 3x3 asym stride (1,2)", [1, 4, 6, 8], [4, 4, 3, 3], False, 1, (1, 2), "NOTSET", (1, 1, 1, 1), [1, 4, 6, 4]),
        ("depthwise 3x3 pad1 bias", [1, 8, 8, 8], [8, 1, 3, 3], True, 8, (1, 1), "NOTSET", (1, 1, 1, 1), [1, 8, 8, 8]),
        ("depthwise 3x3 s2 nobias", [1, 4, 8, 8], [4, 1, 3, 3], False, 4, (2, 2), "NOTSET", (1, 1, 1, 1), [1, 4, 4, 4]),
    ]
    for desc, x_sh, w_sh, has_bias, group, strides, auto_pad, pads, y_sh in conv_specs:
        x = rng.uniform(-1.0, 1.0, size=x_sh).astype("<f2")
        w = rng.uniform(-0.5, 0.5, size=w_sh).astype("<f2")
        inits: List[Tuple[str, np.ndarray]] = [("w", w)]
        nd_inputs = ["x", "w"]
        if has_bias:
            b = rng.uniform(-0.25, 0.25, size=(w_sh[0],)).astype("<f2")
            inits.append(("b", b))
            nd_inputs.append("b")
        attrs = [
            _pb_attr_ints("kernel_shape", [w_sh[2], w_sh[3]]),
            _pb_attr_ints("strides", list(strides)),
            _pb_attr_int("group", group),
        ]
        if auto_pad != "NOTSET":
            attrs.append(_pb_attr_str("auto_pad", auto_pad))
        elif pads is not None:
            attrs.append(_pb_attr_ints("pads", list(pads)))
        m = _pb_model(
            "conv_rand",
            [("x", x_sh)],
            [("y", y_sh)],
            [_pb_node("Conv", "c0", nd_inputs, ["y"], attrs)],
            initializers=inits,
        )
        run_and_record(
            f"Conv {desc}",
            m,
            [("x", x)],
            y_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )

    # Residual Conv -> Relu -> Conv -> Sub(x, noise) block
    res_sh = [1, 4, 8, 8]
    x = rng.uniform(-1.0, 1.0, size=res_sh).astype("<f2")
    w1 = rng.uniform(-0.3, 0.3, size=(8, 4, 3, 3)).astype("<f2")
    b1 = rng.uniform(-0.1, 0.1, size=(8,)).astype("<f2")
    w2 = rng.uniform(-0.3, 0.3, size=(4, 8, 3, 3)).astype("<f2")
    b2 = rng.uniform(-0.1, 0.1, size=(4,)).astype("<f2")
    c_attrs = [_pb_attr_ints("kernel_shape", [3, 3]), _pb_attr_ints("pads", [1, 1, 1, 1])]
    m_res = _pb_model(
        "res_block",
        [("x", res_sh)],
        [("y", res_sh)],
        [
            _pb_node("Conv", "c1", ["x", "w1", "b1"], ["h1"], c_attrs),
            _pb_node("Relu", "r1", ["h1"], ["h2"]),
            _pb_node("Conv", "c2", ["h2", "w2", "b2"], ["noise"], c_attrs),
            _pb_node("Sub", "s1", ["x", "noise"], ["y"]),
        ],
        initializers=[("w1", w1), ("b1", b1), ("w2", w2), ("b2", b2)],
    )
    run_and_record(
        "Residual Conv->Relu->Conv->Sub",
        m_res,
        [("x", x)],
        res_sh,
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )

    # ------------------------------------------------------------------
    # 3b. Clip (ReLU6 [0, 6] & general bounds) + MobileNetV2 Inverted Residual Block
    # ------------------------------------------------------------------
    for clip_desc, lo_val, hi_val in [
        ("ReLU6 [0, 6]", 0.0, 6.0),
        ("general [-1.5, 2.5]", -1.5, 2.5),
    ]:
        cx = rng.uniform(-10.0, 10.0, size=(1, 4, 4, 8)).astype("<f2")
        cbits = cx.view(np.uint16).copy()
        cbits.reshape(-1)[: len(edge_bits)] = edge_bits
        cx = cbits.view("<f2")
        c_min = np.array(lo_val, dtype="<f2")
        c_max = np.array(hi_val, dtype="<f2")
        m_clip = _pb_model(
            "clip_rand",
            [("x", [1, 4, 4, 8])],
            [("y", [1, 4, 4, 8])],
            [_pb_node("Clip", "clip0", ["x", "c_min", "c_max"], ["y"])],
            initializers=[("c_min", c_min), ("c_max", c_max)],
        )
        run_and_record(
            f"Clip {clip_desc}",
            m_clip,
            [("x", cx)],
            [1, 4, 4, 8],
            bit_exact=True,
            expect_non_nan_flag=True,
        )

    # MobileNetV2-style inverted residual block:
    # Conv1x1(4->16) -> Clip(0,6) -> DWConv3x3(16) -> Clip(0,6) -> Conv1x1(16->4) -> Add(x, .)
    ir_sh = [1, 4, 8, 8]
    ir_x = rng.uniform(-1.0, 1.0, size=ir_sh).astype("<f2")
    ir_w1 = rng.uniform(-0.3, 0.3, size=(16, 4, 1, 1)).astype("<f2")
    ir_b1 = rng.uniform(-0.1, 0.1, size=(16,)).astype("<f2")
    ir_w2 = rng.uniform(-0.3, 0.3, size=(16, 1, 3, 3)).astype("<f2")
    ir_b2 = rng.uniform(-0.1, 0.1, size=(16,)).astype("<f2")
    ir_w3 = rng.uniform(-0.2, 0.2, size=(4, 16, 1, 1)).astype("<f2")
    ir_b3 = rng.uniform(-0.1, 0.1, size=(4,)).astype("<f2")
    m_ir = _pb_model(
        "mobilenetv2_invres",
        [("x", ir_sh)],
        [("y", ir_sh)],
        [
            _pb_node("Conv", "pw1", ["x", "w1", "b1"], ["h1"], [_pb_attr_ints("kernel_shape", [1, 1])]),
            _pb_node("Clip", "r6_1", ["h1", "c0", "c6"], ["h2"]),
            _pb_node("Conv", "dw", ["h2", "w2", "b2"], ["h3"], [
                _pb_attr_ints("kernel_shape", [3, 3]),
                _pb_attr_ints("pads", [1, 1, 1, 1]),
                _pb_attr_int("group", 16),
            ]),
            _pb_node("Clip", "r6_2", ["h3", "c0", "c6"], ["h4"]),
            _pb_node("Conv", "pw2", ["h4", "w3", "b3"], ["h5"], [_pb_attr_ints("kernel_shape", [1, 1])]),
            _pb_node("Add", "res", ["x", "h5"], ["y"]),
        ],
        initializers=[
            ("w1", ir_w1), ("b1", ir_b1),
            ("w2", ir_w2), ("b2", ir_b2),
            ("w3", ir_w3), ("b3", ir_b3),
            ("c0", np.array(0.0, dtype="<f2")),
            ("c6", np.array(6.0, dtype="<f2")),
        ],
    )
    run_and_record(
        "MobileNetV2 InvRes (PW1x1+ReLU6->DW3x3+ReLU6->PW1x1->Add)",
        m_ir,
        [("x", ir_x)],
        ir_sh,
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )

    # GlobalAveragePool (small 4x8, MobileNetV2 7x7, wide-channel >384 split, and Conv1x1+ReLU6->GAP)
    for gap_desc, gap_sh, gap_non_nan in [
        ("4x4x8", [1, 4, 4, 8], False),
        ("16x7x7 (MobileNetV2)", [1, 16, 7, 7], False),
        ("400x4x4 (wide-channel >384 split)", [1, 400, 4, 4], True),
    ]:
        gx = rng.uniform(-2.0, 2.0, size=gap_sh).astype("<f2")
        out_sh = [1, gap_sh[1], 1, 1]
        m_gap = _pb_model(
            f"gap_{gap_sh[1]}x{gap_sh[2]}x{gap_sh[3]}",
            [("x", gap_sh)],
            [("y", out_sh)],
            [_pb_node("GlobalAveragePool", "gap0", ["x"], ["y"])],
        )
        run_and_record(
            f"GlobalAveragePool {gap_desc}",
            m_gap,
            [("x", gx)],
            out_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=gap_non_nan,
        )

    # Conv1x1 + ReLU6 -> GlobalAveragePool (MobileNetV2 tail)
    cg_x = rng.uniform(-1.0, 1.0, size=(1, 8, 7, 7)).astype("<f2")
    cg_w = rng.uniform(-0.3, 0.3, size=(16, 8, 1, 1)).astype("<f2")
    cg_b = rng.uniform(-0.1, 0.1, size=(16,)).astype("<f2")
    m_cg = _pb_model(
        "conv_relu6_gap",
        [("x", [1, 8, 7, 7])],
        [("y", [1, 16, 1, 1])],
        [
            _pb_node("Conv", "c0", ["x", "w", "b"], ["h0"], [_pb_attr_ints("kernel_shape", [1, 1])]),
            _pb_node("Clip", "r6", ["h0", "c_min", "c_max"], ["h1"]),
            _pb_node("GlobalAveragePool", "gap", ["h1"], ["y"]),
        ],
        initializers=[
            ("w", cg_w), ("b", cg_b),
            ("c_min", np.array(0.0, dtype="<f2")),
            ("c_max", np.array(6.0, dtype="<f2")),
        ],
    )
    run_and_record(
        "Conv1x1+ReLU6->GlobalAveragePool [1,8,7,7]->[1,16,1,1]",
        m_cg,
        [("x", cg_x)],
        [1, 16, 1, 1],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )

    # Flatten (GAP -> Flatten default & axis=-3, and Conv1x1+ReLU6 -> GAP -> Flatten)
    for fl_desc, fl_sh, fl_attrs in [
        ("GAP->Flatten [1,16,7,7]->[1,16] (default axis=1)", [1, 16, 7, 7], []),
        ("GAP->Flatten [1,8,4,4]->[1,8] (axis=-3)", [1, 8, 4, 4], [_pb_attr_int("axis", -3)]),
    ]:
        fx = rng.uniform(-2.0, 2.0, size=fl_sh).astype("<f2")
        out_sh = [1, fl_sh[1]]
        m_fl = _pb_model(
            "gap_flatten",
            [("x", fl_sh)],
            [("y", out_sh)],
            [
                _pb_node("GlobalAveragePool", "gap0", ["x"], ["g0"]),
                _pb_node("Flatten", "flat0", ["g0"], ["y"], fl_attrs),
            ],
        )
        run_and_record(
            fl_desc,
            m_fl,
            [("x", fx)],
            out_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=False,
        )

    m_cgf = _pb_model(
        "conv_relu6_gap_flat",
        [("x", [1, 8, 7, 7])],
        [("y", [1, 16])],
        [
            _pb_node("Conv", "c0", ["x", "w", "b"], ["h0"], [_pb_attr_ints("kernel_shape", [1, 1])]),
            _pb_node("Clip", "r6", ["h0", "c_min", "c_max"], ["h1"]),
            _pb_node("GlobalAveragePool", "gap", ["h1"], ["h2"]),
            _pb_node("Flatten", "flat", ["h2"], ["y"], [_pb_attr_int("axis", 1)]),
        ],
        initializers=[
            ("w", cg_w), ("b", cg_b),
            ("c_min", np.array(0.0, dtype="<f2")),
            ("c_max", np.array(6.0, dtype="<f2")),
        ],
    )
    run_and_record(
        "Conv1x1+ReLU6->GlobalAveragePool->Flatten [1,8,7,7]->[1,16]",
        m_cgf,
        [("x", cg_x)],
        [1, 16],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )

    # Gemm (bias, nobias, and full MobileNetV2 head Conv1x1+ReLU6->GAP->Flatten->Gemm)
    gx = rng.uniform(-1.0, 1.0, size=[1, 16]).astype("<f2")
    gw = rng.uniform(-0.5, 0.5, size=[10, 16]).astype("<f2")
    gb = rng.uniform(-0.25, 0.25, size=[10]).astype("<f2")
    gemm_attrs = [_pb_attr_float("alpha", 1.0), _pb_attr_float("beta", 1.0), _pb_attr_int("transB", 1)]
    for g_desc, g_has_bias in [
        ("Gemm [1,16]->[1,10] (transB=1, bias)", True),
        ("Gemm [1,16]->[1,10] (transB=1, nobias)", False),
    ]:
        g_inits = [("w", gw), ("b", gb)] if g_has_bias else [("w", gw)]
        g_ins = ["x", "w", "b"] if g_has_bias else ["x", "w"]
        m_gm = _pb_model(
            "gemm_test",
            [("x", [1, 16])],
            [("y", [1, 10])],
            [_pb_node("Gemm", "g0", g_ins, ["y"], gemm_attrs)],
            initializers=g_inits,
        )
        run_and_record(
            g_desc,
            m_gm,
            [("x", gx)],
            [1, 10],
            max_abs_limit=1.5e-2,
            rmse_limit=4e-3,
            expect_non_nan_flag=True,
        )

    m_head = _pb_model(
        "mbv2_head",
        [("x", [1, 8, 7, 7])],
        [("y", [1, 10])],
        [
            _pb_node("Conv", "c0", ["x", "cw", "cb"], ["h0"], [_pb_attr_ints("kernel_shape", [1, 1])]),
            _pb_node("Clip", "r6", ["h0", "c_min", "c_max"], ["h1"]),
            _pb_node("GlobalAveragePool", "gap", ["h1"], ["h2"]),
            _pb_node("Flatten", "flat", ["h2"], ["h3"], [_pb_attr_int("axis", 1)]),
            _pb_node("Gemm", "fc", ["h3", "gw", "gb"], ["y"], gemm_attrs),
        ],
        initializers=[
            ("cw", cg_w), ("cb", cg_b),
            ("c_min", np.array(0.0, dtype="<f2")),
            ("c_max", np.array(6.0, dtype="<f2")),
            ("gw", gw), ("gb", gb),
        ],
    )
    run_and_record(
        "MobileNetV2 head: Conv1x1+ReLU6->GAP->Flatten->Gemm [1,8,7,7]->[1,10]",
        m_head,
        [("x", cg_x)],
        [1, 10],
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
        expect_non_nan_flag=True,
    )

    # ------------------------------------------------------------------
    # 3c. MaxPool & AveragePool
    # ------------------------------------------------------------------
    # MaxPool 3x3 s=2 p=1 all-negative + -0.0 (verifies border exclusion & -0.0 -> +0.0 canon)
    mp_neg_x = rng.uniform(-6.0, -0.25, size=(1, 16, 14, 14)).astype("<f2")
    mp_neg_bits = mp_neg_x.view(np.uint16).copy()
    mp_neg_bits[0, 0, 0, 0] = 0x8000  # -0.0 at corner
    mp_neg_bits[0, 1, 2, 2] = 0x8000  # -0.0 in interior
    mp_neg_x = mp_neg_bits.view("<f2")
    m_mp33 = _pb_model(
        "mp33_s2_p1_neg",
        [("x", [1, 16, 14, 14])],
        [("y", [1, 16, 7, 7])],
        [_pb_node("MaxPool", "mp0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [3, 3]),
            _pb_attr_ints("strides", [2, 2]),
            _pb_attr_ints("pads", [1, 1, 1, 1]),
        ])],
    )
    run_and_record(
        "MaxPool 3x3 s2 p1 all-negative + -0.0 [1,16,14,14]->[1,16,7,7]",
        m_mp33,
        [("x", mp_neg_x)],
        [1, 16, 7, 7],
        bit_exact=True,
        expect_non_nan_flag=False,
    )

    # MaxPool asymmetric pads = [1, 0, 0, 1] (explicitly verifies ONNX [pt, pl, pb, pr] swap vs ORT)
    mp_asym_x = rng.uniform(-4.0, 4.0, size=(1, 8, 5, 6)).astype("<f2")
    m_mp_asym = _pb_model(
        "mp33_asym_pads",
        [("x", [1, 8, 5, 6])],
        [("y", [1, 8, 4, 5])],
        [_pb_node("MaxPool", "mp0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [3, 3]),
            _pb_attr_ints("strides", [1, 1]),
            _pb_attr_ints("pads", [1, 0, 0, 1]),
        ])],
    )
    run_and_record(
        "MaxPool 3x3 s1 asym pads=[1,0,0,1] [1,8,5,6]->[1,8,4,5]",
        m_mp_asym,
        [("x", mp_asym_x)],
        [1, 8, 4, 5],
        bit_exact=True,
        expect_non_nan_flag=False,
    )

    # MaxPool auto_pad = SAME_UPPER & SAME_LOWER
    mp_same_x = rng.uniform(-4.0, 4.0, size=(1, 8, 6, 7)).astype("<f2")
    for auto_pad in ("SAME_UPPER", "SAME_LOWER"):
        m_mp_same = _pb_model(
            f"mp33_{auto_pad.lower()}",
            [("x", [1, 8, 6, 7])],
            [("y", [1, 8, 3, 4])],
            [_pb_node("MaxPool", "mp0", ["x"], ["y"], [
                _pb_attr_ints("kernel_shape", [3, 3]),
                _pb_attr_ints("strides", [2, 2]),
                _pb_attr_str("auto_pad", auto_pad),
            ])],
        )
        run_and_record(
            f"MaxPool 3x3 s2 auto_pad={auto_pad} [1,8,6,7]->[1,8,3,4]",
            m_mp_same,
            [("x", mp_same_x)],
            [1, 8, 3, 4],
            bit_exact=True,
            expect_non_nan_flag=False,
        )

    # MaxPool nePool 6x6 s2 p1 all-negative
    mp66_x = rng.uniform(-6.0, -0.25, size=(1, 8, 12, 12)).astype("<f2")
    m_mp66 = _pb_model(
        "mp66_s2_p1_ne_allneg",
        [("x", [1, 8, 12, 12])],
        [("y", [1, 8, 5, 5])],
        [_pb_node("MaxPool", "mp0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [6, 6]),
            _pb_attr_ints("strides", [2, 2]),
            _pb_attr_ints("pads", [1, 1, 1, 1]),
        ])],
    )
    run_and_record(
        "MaxPool nePool 6x6 s2 p1 all-negative [1,8,12,12]->[1,8,5,5]",
        m_mp66,
        [("x", mp66_x)],
        [1, 8, 5, 5],
        bit_exact=True,
        expect_non_nan_flag=True,
    )

    # MaxPool 7x7 global valid (.peReduceGlobal)
    mp77_x = rng.uniform(-4.0, 4.0, size=(1, 8, 7, 7)).astype("<f2")
    m_mp77 = _pb_model(
        "mp77_global_valid",
        [("x", [1, 8, 7, 7])],
        [("y", [1, 8, 1, 1])],
        [_pb_node("MaxPool", "mp0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [7, 7]),
            _pb_attr_ints("strides", [1, 1]),
            _pb_attr_ints("pads", [0, 0, 0, 0]),
        ])],
    )
    run_and_record(
        "MaxPool 7x7 global valid [1,8,7,7]->[1,8,1,1]",
        m_mp77,
        [("x", mp77_x)],
        [1, 8, 1, 1],
        bit_exact=True,
        expect_non_nan_flag=False,
    )

    # AveragePool 3x3 s2 p1 (count_include_pad = 0 & 1)
    ap33_x = rng.uniform(-2.0, 2.0, size=(1, 16, 14, 14)).astype("<f2")
    for cip in (0, 1):
        m_ap33 = _pb_model(
            f"ap33_s2_p1_cip{cip}",
            [("x", [1, 16, 14, 14])],
            [("y", [1, 16, 7, 7])],
            [_pb_node("AveragePool", "ap0", ["x"], ["y"], [
                _pb_attr_ints("kernel_shape", [3, 3]),
                _pb_attr_ints("strides", [2, 2]),
                _pb_attr_ints("pads", [1, 1, 1, 1]),
                _pb_attr_int("count_include_pad", cip),
            ])],
        )
        run_and_record(
            f"AveragePool 3x3 s2 p1 count_include_pad={cip} [1,16,14,14]->[1,16,7,7]",
            m_ap33,
            [("x", ap33_x)],
            [1, 16, 7, 7],
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=False,
        )

    # AveragePool nePool 6x6 s2 p1 (count_include_pad = 1)
    ap66_x = rng.uniform(-2.0, 2.0, size=(1, 8, 12, 12)).astype("<f2")
    m_ap66 = _pb_model(
        "ap66_s2_p1_ne_cip1",
        [("x", [1, 8, 12, 12])],
        [("y", [1, 8, 5, 5])],
        [_pb_node("AveragePool", "ap0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [6, 6]),
            _pb_attr_ints("strides", [2, 2]),
            _pb_attr_ints("pads", [1, 1, 1, 1]),
            _pb_attr_int("count_include_pad", 1),
        ])],
    )
    run_and_record(
        "AveragePool nePool 6x6 s2 p1 count_include_pad=1 [1,8,12,12]->[1,8,5,5]",
        m_ap66,
        [("x", ap66_x)],
        [1, 8, 5, 5],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )

    # AveragePool 7x7 global valid (.peReduceGlobal)
    ap77_x = rng.uniform(-2.0, 2.0, size=(1, 8, 7, 7)).astype("<f2")
    m_ap77 = _pb_model(
        "ap77_global_valid",
        [("x", [1, 8, 7, 7])],
        [("y", [1, 8, 1, 1])],
        [_pb_node("AveragePool", "ap0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [7, 7]),
            _pb_attr_ints("strides", [1, 1]),
            _pb_attr_ints("pads", [0, 0, 0, 0]),
        ])],
    )
    run_and_record(
        "AveragePool 7x7 global valid [1,8,7,7]->[1,8,1,1]",
        m_ap77,
        [("x", ap77_x)],
        [1, 8, 1, 1],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=False,
    )

    # ------------------------------------------------------------------
    # 3d. Mul, Sigmoid, HardSigmoid, HardSwish, Concat, Pool ceil_mode=1
    # ------------------------------------------------------------------
    # Mul: 4D elemwise, SE broadcast [1,C,1,1]*[1,C,H,W], reverse broadcast, and 2D [1,C]*[1,C]
    mul_cases = [
        ("4D elemwise [1,4,4,8]*[1,4,4,8]", [1, 4, 4, 8], [1, 4, 4, 8], [1, 4, 4, 8]),
        ("SE bcast [1,8,1,1]*[1,8,6,8]", [1, 8, 1, 1], [1, 8, 6, 8], [1, 8, 6, 8]),
        ("reverse SE bcast [1,8,6,8]*[1,8,1,1]", [1, 8, 6, 8], [1, 8, 1, 1], [1, 8, 6, 8]),
        ("2D elemwise [1,16]*[1,16]", [1, 16], [1, 16], [1, 16]),
    ]
    for desc, a_sh, b_sh, y_sh in mul_cases:
        a = rng.uniform(-4.0, 4.0, size=a_sh).astype("<f2")
        b = rng.uniform(-4.0, 4.0, size=b_sh).astype("<f2")
        m_mul = _pb_model(
            "mul_rand",
            [("a", a_sh), ("b", b_sh)],
            [("y", y_sh)],
            [_pb_node("Mul", "m0", ["a", "b"], ["y"])],
        )
        run_and_record(
            f"Mul {desc}",
            m_mul,
            [("a", a), ("b", b)],
            y_sh,
            max_ulp_limit=1,
            expect_non_nan_flag=False,
        )

    # Sigmoid: 4D, 2D [1,C], and fused Conv + Sigmoid
    for sig_desc, sig_sh in [
        ("4D [1,4,4,8]", [1, 4, 4, 8]),
        ("2D [1,16]", [1, 16]),
    ]:
        sx = rng.uniform(-6.0, 6.0, size=sig_sh).astype("<f2")
        m_sig = _pb_model(
            "sigmoid_rand",
            [("x", sig_sh)],
            [("y", sig_sh)],
            [_pb_node("Sigmoid", "sig0", ["x"], ["y"])],
        )
        run_and_record(
            f"Sigmoid {sig_desc}",
            m_sig,
            [("x", sx)],
            sig_sh,
            max_abs_limit=5e-3,
            rmse_limit=1.5e-3,
            expect_non_nan_flag=True,
        )

    act_cx = rng.uniform(-1.0, 1.0, size=(1, 4, 6, 6)).astype("<f2")
    act_cw = rng.uniform(-0.4, 0.4, size=(6, 4, 3, 3)).astype("<f2")
    act_cb = rng.uniform(-0.2, 0.2, size=(6,)).astype("<f2")
    act_cattrs = [_pb_attr_ints("kernel_shape", [3, 3]), _pb_attr_ints("pads", [1, 1, 1, 1])]

    m_conv_sig = _pb_model(
        "conv_sigmoid_fused",
        [("x", [1, 4, 6, 6])],
        [("y", [1, 6, 6, 6])],
        [
            _pb_node("Conv", "c0", ["x", "w", "b"], ["h0"], act_cattrs),
            _pb_node("Sigmoid", "sig0", ["h0"], ["y"]),
        ],
        initializers=[("w", act_cw), ("b", act_cb)],
    )
    run_and_record(
        "Conv + Sigmoid (fused) [1,4,6,6]->[1,6,6,6]",
        m_conv_sig,
        [("x", act_cx)],
        [1, 6, 6, 6],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )

    # HardSigmoid: 4D default (0.2, 0.5), 4D MV3 (1/6, beta omitted), 2D [1,C],
    #              fused Conv + HardSigmoid(0.2), and unfused Conv + HardSigmoid(1/6)
    hsig_cases = [
        ("4D default (alpha=0.2, beta=0.5) [1,4,4,8]", [1, 4, 4, 8], [
            _pb_attr_float("alpha", 0.2), _pb_attr_float("beta", 0.5),
        ]),
        ("4D MV3 (alpha=1/6, beta omitted) [1,4,4,8]", [1, 4, 4, 8], [
            _pb_attr_float("alpha", 1.0 / 6.0),
        ]),
        ("2D MV3 (alpha=1/6, beta omitted) [1,16]", [1, 16], [
            _pb_attr_float("alpha", 1.0 / 6.0),
        ]),
    ]
    for hs_desc, hs_sh, hs_attrs in hsig_cases:
        hx = rng.uniform(-5.0, 5.0, size=hs_sh).astype("<f2")
        m_hs = _pb_model(
            "hardsigmoid_rand",
            [("x", hs_sh)],
            [("y", hs_sh)],
            [_pb_node("HardSigmoid", "hs0", ["x"], ["y"], hs_attrs)],
        )
        run_and_record(
            f"HardSigmoid {hs_desc}",
            m_hs,
            [("x", hx)],
            hs_sh,
            max_abs_limit=5e-3,
            rmse_limit=1.5e-3,
            expect_non_nan_flag=True,
        )

    for chs_desc, chs_attrs in [
        ("Conv + HardSigmoid(0.2) (fused)", [_pb_attr_float("alpha", 0.2), _pb_attr_float("beta", 0.5)]),
        ("Conv + HardSigmoid(1/6) (unfused)", [_pb_attr_float("alpha", 1.0 / 6.0)]),
    ]:
        m_chs = _pb_model(
            "conv_hardsigmoid",
            [("x", [1, 4, 6, 6])],
            [("y", [1, 6, 6, 6])],
            [
                _pb_node("Conv", "c0", ["x", "w", "b"], ["h0"], act_cattrs),
                _pb_node("HardSigmoid", "hs0", ["h0"], ["y"], chs_attrs),
            ],
            initializers=[("w", act_cw), ("b", act_cb)],
        )
        run_and_record(
            f"{chs_desc} [1,4,6,6]->[1,6,6,6]",
            m_chs,
            [("x", act_cx)],
            [1, 6, 6, 6],
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )

    # HardSwish: 4D, 2D [1,C], and Conv + HardSwish
    for hsw_desc, hsw_sh in [
        ("4D [1,4,6,8]", [1, 4, 6, 8]),
        ("2D [1,16]", [1, 16]),
    ]:
        hsw_x = rng.uniform(-5.0, 5.0, size=hsw_sh).astype("<f2")
        m_hsw = _pb_model(
            "hardswish_rand",
            [("x", hsw_sh)],
            [("y", hsw_sh)],
            [_pb_node("HardSwish", "hsw0", ["x"], ["y"])],
        )
        run_and_record(
            f"HardSwish {hsw_desc}",
            m_hsw,
            [("x", hsw_x)],
            hsw_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )

    m_conv_hsw = _pb_model(
        "conv_hardswish",
        [("x", [1, 4, 6, 6])],
        [("y", [1, 6, 6, 6])],
        [
            _pb_node("Conv", "c0", ["x", "w", "b"], ["h0"], act_cattrs),
            _pb_node("HardSwish", "hsw0", ["h0"], ["y"]),
        ],
        initializers=[("w", act_cw), ("b", act_cb)],
    )
    run_and_record(
        "Conv + HardSwish [1,4,6,6]->[1,6,6,6]",
        m_conv_hsw,
        [("x", act_cx)],
        [1, 6, 6, 6],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )

    # Concat: 2-way axis=1, axis=-3, duplicate Concat(x, x), and 4-way Inception axis=1
    concat_specs = [
        ("2-way axis=1 [1,4,6,8]+[1,6,6,8]", [("a", [1, 4, 6, 8]), ("b", [1, 6, 6, 8])], ["a", "b"], 1, [1, 10, 6, 8]),
        ("axis=-3 [1,4,5,7]+[1,3,5,7]", [("a", [1, 4, 5, 7]), ("b", [1, 3, 5, 7])], ["a", "b"], -3, [1, 7, 5, 7]),
        ("duplicate Concat(x, x) [1,4,4,6]->[1,8,4,6]", [("x", [1, 4, 4, 6])], ["x", "x"], 1, [1, 8, 4, 6]),
    ]
    for cc_desc, cc_inputs, cc_nd_ins, cc_axis, cc_out_sh in concat_specs:
        cc_feeds = [(nm, rng.uniform(-8.0, 8.0, size=sh).astype("<f2")) for nm, sh in cc_inputs]
        m_cc = _pb_model(
            "concat_rand",
            cc_inputs,
            [("y", cc_out_sh)],
            [_pb_node("Concat", "cat0", cc_nd_ins, ["y"], [_pb_attr_int("axis", cc_axis)])],
        )
        run_and_record(
            f"Concat {cc_desc}",
            m_cc,
            cc_feeds,
            cc_out_sh,
            bit_exact=True,
        )

    # 4-way Inception Concat(axis=1): 1 graph input split into 4 Conv1x1+Relu branches -> Concat(axis=1)
    inc4_x = rng.uniform(-1.0, 1.0, size=(1, 8, 4, 6)).astype("<f2")
    inc4_chs = [4, 6, 3, 5]
    inc4_nodes = []
    inc4_inits = []
    inc4_outs = []
    for bi, oc in enumerate(inc4_chs):
        bw = rng.uniform(-0.4, 0.4, size=(oc, 8, 1, 1)).astype("<f2")
        bb = rng.uniform(-0.1, 0.1, size=(oc,)).astype("<f2")
        inc4_inits += [(f"bw{bi}", bw), (f"bb{bi}", bb)]
        inc4_nodes += [
            _pb_node("Conv", f"bc{bi}", ["x", f"bw{bi}", f"bb{bi}"], [f"bh{bi}"], [_pb_attr_ints("kernel_shape", [1, 1])]),
            _pb_node("Relu", f"br{bi}", [f"bh{bi}"], [f"bo{bi}"]),
        ]
        inc4_outs.append(f"bo{bi}")
    inc4_nodes.append(_pb_node("Concat", "inc_cat", inc4_outs, ["y"], [_pb_attr_int("axis", 1)]))
    m_inc4 = _pb_model(
        "concat_4way_inception",
        [("x", [1, 8, 4, 6])],
        [("y", [1, sum(inc4_chs), 4, 6])],
        inc4_nodes,
        initializers=inc4_inits,
    )
    run_and_record(
        "Concat 4-way Inception axis=1 [4,6,3,5]->18",
        m_inc4,
        [("x", inc4_x)],
        [1, sum(inc4_chs), 4, 6],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )

    # MaxPool & AveragePool ceil_mode=1: even-dim ceil!=floor, trailing-window clamp,
    # and AveragePool ceil_mode=1 count_include_pad=0
    mp_ceil_x = rng.uniform(-6.0, 4.0, size=(1, 8, 8, 8)).astype("<f2")
    m_mp_ceil = _pb_model(
        "mp33_s2_p0_ceil1",
        [("x", [1, 8, 8, 8])],
        [("y", [1, 8, 4, 4])],
        [_pb_node("MaxPool", "mp0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [3, 3]),
            _pb_attr_ints("strides", [2, 2]),
            _pb_attr_ints("pads", [0, 0, 0, 0]),
            _pb_attr_int("ceil_mode", 1),
        ])],
    )
    run_and_record(
        "MaxPool 3x3 s2 p0 ceil_mode=1 (ceil!=floor) [1,8,8,8]->[1,8,4,4]",
        m_mp_ceil,
        [("x", mp_ceil_x)],
        [1, 8, 4, 4],
        bit_exact=True,
        expect_non_nan_flag=False,
    )

    # Trailing-window clamp: H=5, k=2, s=2, pads=[1,1,1,1] => oRaw=4, (4-1)*2=6 >= 5+1=6 => clamped to o=3
    mp_clamp_x = rng.uniform(-6.0, 4.0, size=(1, 8, 5, 5)).astype("<f2")
    m_mp_clamp = _pb_model(
        "mp22_s2_p1_ceil1_clamp",
        [("x", [1, 8, 5, 5])],
        [("y", [1, 8, 3, 3])],
        [_pb_node("MaxPool", "mp0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [2, 2]),
            _pb_attr_ints("strides", [2, 2]),
            _pb_attr_ints("pads", [1, 1, 1, 1]),
            _pb_attr_int("ceil_mode", 1),
        ])],
    )
    run_and_record(
        "MaxPool 2x2 s2 p1 ceil_mode=1 (trailing-window clamp) [1,8,5,5]->[1,8,3,3]",
        m_mp_clamp,
        [("x", mp_clamp_x)],
        [1, 8, 3, 3],
        bit_exact=True,
        expect_non_nan_flag=False,
    )

    ap_ceil_x = rng.uniform(-2.0, 2.0, size=(1, 8, 8, 8)).astype("<f2")
    m_ap_ceil = _pb_model(
        "ap33_s2_p0_ceil1_cip0",
        [("x", [1, 8, 8, 8])],
        [("y", [1, 8, 4, 4])],
        [_pb_node("AveragePool", "ap0", ["x"], ["y"], [
            _pb_attr_ints("kernel_shape", [3, 3]),
            _pb_attr_ints("strides", [2, 2]),
            _pb_attr_ints("pads", [0, 0, 0, 0]),
            _pb_attr_int("ceil_mode", 1),
            _pb_attr_int("count_include_pad", 0),
        ])],
    )
    run_and_record(
        "AveragePool 3x3 s2 p0 ceil_mode=1 count_include_pad=0 [1,8,8,8]->[1,8,4,4]",
        m_ap_ceil,
        [("x", ap_ceil_x)],
        [1, 8, 4, 4],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=False,
    )

    # ------------------------------------------------------------------
    # 4. Real Pinned Models: relu, dncnn20, mobilenetv2_compact, resnet18_compact,
    #    mobilenet_v3_compact, inception_compact
    # ------------------------------------------------------------------
    relu_model = repo_root / "tests" / "models" / "relu_fp16.onnx"
    relu_x = rng.uniform(-10.0, 10.0, size=(1, 16, 8, 8)).astype("<f2")
    relu_bits = relu_x.view(np.uint16).copy()
    relu_bits.reshape(-1)[: len(edge_bits)] = edge_bits
    relu_x = relu_bits.view("<f2")
    run_and_record(
        "Pinned tests/models/relu_fp16.onnx",
        None,
        [("x", relu_x)],
        [1, 16, 8, 8],
        model_file=relu_model,
        bit_exact=True,
        expect_non_nan_flag=True,
    )

    dncnn_model = repo_root / "tests" / "models" / "dncnn20_fp16.onnx"
    for s_idx in range(3):
        dx = rng.uniform(0.0, 1.0, size=(1, 3, 32, 32)).astype("<f2")
        run_and_record(
            f"Pinned tests/models/dncnn20_fp16.onnx (seed {s_idx})",
            None,
            [("x", dx)],
            [1, 3, 32, 32],
            model_file=dncnn_model,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            expect_non_nan_flag=True,
        )

    mbv2_model = repo_root / "tests" / "models" / "mobilenetv2_compact_fp16.onnx"
    for s_idx in range(3):
        mx = rng.uniform(-1.0, 1.0, size=(1, 3, 28, 28)).astype("<f2")
        run_and_record(
            f"Pinned tests/models/mobilenetv2_compact_fp16.onnx (seed {s_idx})",
            None,
            [("x", mx)],
            [1, 16],
            model_file=mbv2_model,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            expect_non_nan_flag=True,
        )

    rn18_model = repo_root / "tests" / "models" / "resnet18_compact_fp16.onnx"
    for s_idx in range(2):
        rx = rng.uniform(-1.0, 1.0, size=(1, 3, 224, 224)).astype("<f2")
        run_and_record(
            f"Pinned tests/models/resnet18_compact_fp16.onnx (seed {s_idx})",
            None,
            [("x", rx)],
            [1, 16],
            model_file=rn18_model,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            check_top1=True,
            expect_non_nan_flag=True,
        )

    mv3_model = repo_root / "tests" / "models" / "mobilenet_v3_compact_fp16.onnx"
    for s_idx in range(3):
        vx = rng.uniform(-1.0, 1.0, size=(1, 3, 16, 16)).astype("<f2")
        run_and_record(
            f"Pinned tests/models/mobilenet_v3_compact_fp16.onnx (seed {s_idx})",
            None,
            [("x", vx)],
            [1, 10],
            model_file=mv3_model,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            check_top1=True,
            expect_non_nan_flag=True,
        )

    inc_model = repo_root / "tests" / "models" / "inception_compact_fp16.onnx"
    for s_idx in range(3):
        ix = rng.uniform(-1.0, 1.0, size=(1, 3, 16, 16)).astype("<f2")
        run_and_record(
            f"Pinned tests/models/inception_compact_fp16.onnx (seed {s_idx})",
            None,
            [("x", ix)],
            [1, 10],
            model_file=inc_model,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            check_top1=True,
            expect_non_nan_flag=True,
        )

    # ------------------------------------------------------------------
    # 5. 2D Dynamic Gemm (transA=0, transB=0, C omitted, two dynamic FP16 inputs)
    # ------------------------------------------------------------------
    dyn_gemm_specs = [
        ("[4,8]@[8,16] alpha=1.0", 4, 8, 16, 1.0),
        ("[4,8]@[8,16] alpha=0.03125", 4, 8, 16, 0.03125),
        ("[12,96]@[96,4096] alpha=0.03125 (courtyard)", 12, 96, 4096, 0.03125),
        ("[20,16]@[16,32] alpha=0.25 (2 slices 16+4)", 20, 16, 32, 0.25),
        ("[33,32]@[32,64] alpha=1.0 (3 slices 16+16+1)", 33, 32, 64, 1.0),
        ("[3,4]@[4,1] alpha=1.0 (N=1)", 3, 4, 1, 1.0),
    ]
    for dg_desc, m_dim, k_dim, n_dim, alpha in dyn_gemm_specs:
        dg_a = rng.uniform(-1.0, 1.0, size=[m_dim, k_dim]).astype("<f2")
        dg_b = rng.uniform(-0.5, 0.5, size=[k_dim, n_dim]).astype("<f2")
        dg_attrs = [
            _pb_attr_float("alpha", alpha),
            _pb_attr_int("transA", 0),
            _pb_attr_int("transB", 0),
        ]
        m_dg = _pb_model(
            f"dyn_gemm_{m_dim}x{k_dim}x{n_dim}",
            [("a", [m_dim, k_dim]), ("b", [k_dim, n_dim])],
            [("y", [m_dim, n_dim])],
            [_pb_node("Gemm", "g0", ["a", "b"], ["y"], dg_attrs)],
        )
        run_and_record(
            f"2D Dynamic Gemm {dg_desc}",
            m_dg,
            [("a", dg_a), ("b", dg_b)],
            [m_dim, n_dim],
            max_abs_limit=1.5e-2,
            rmse_limit=4e-3,
            expect_non_nan_flag=True,
        )

    # 2D Dynamic Gemm -> Relu: [4,8]@[8,16] (alpha=0.03125)
    dgr_a = rng.uniform(-1.0, 1.0, size=[4, 8]).astype("<f2")
    dgr_b = rng.uniform(-0.5, 0.5, size=[8, 16]).astype("<f2")
    m_dgr = _pb_model(
        "dyn_gemm_relu_4x8x16",
        [("a", [4, 8]), ("b", [8, 16])],
        [("y", [4, 16])],
        [
            _pb_node(
                "Gemm",
                "g0",
                ["a", "b"],
                ["h"],
                [
                    _pb_attr_float("alpha", 0.03125),
                    _pb_attr_int("transA", 0),
                    _pb_attr_int("transB", 0),
                ],
            ),
            _pb_node("Relu", "r0", ["h"], ["y"]),
        ],
    )
    run_and_record(
        "2D Dynamic Gemm->Relu [4,8]@[8,16] alpha=0.03125",
        m_dgr,
        [("a", dgr_a), ("b", dgr_b)],
        [4, 16],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )

    # ------------------------------------------------------------------
    # 6. Views, MatMul & Const-Binary ops: Reshape, Transpose, Slice,
    #    Concat (static-const), Dynamic Batched MatMul (2D/3D/4D + fused trA/trB),
    #    Const Binary & Div
    # ------------------------------------------------------------------
    # 6a. Reshape: 4D->3D->2D->4D (int64_data & raw_data), 4D->2D, and ViT CLS bridges (N=192 > 128)
    for use_raw, enc_tag in ((False, "int64_data"), (True, "raw_data")):
        rx = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=(1, 2, 4, 8)))
        m_rsh = _pb_model(
            f"reshape_chain_{enc_tag}",
            [("x", [1, 2, 4, 8])],
            [("y", [1, 4, 2, 8])],
            [
                _pb_node("Reshape", "r1", ["x", "s1"], ["h1"]),
                _pb_node("Reshape", "r2", ["h1", "s2"], ["h2"], [_pb_attr_int("allowzero", 0)]),
                _pb_node("Reshape", "r3", ["h2", "s3"], ["y"], [_pb_attr_int("allowzero", 1)]),
            ],
            extra_initializers=[
                _pb_tensor_i64("s1", [0, 8, -1], use_raw=use_raw),
                _pb_tensor_i64("s2", [8, -1], use_raw=use_raw),
                _pb_tensor_i64("s3", [1, 4, 2, 8], use_raw=use_raw),
            ],
        )
        run_and_record(
            f"Reshape 4D<->3D<->2D ({enc_tag})",
            m_rsh,
            [("x", rx)],
            [1, 4, 2, 8],
            bit_exact=True,
        )

    r42_x = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=(1, 4, 2, 8)))
    m_r42 = _pb_model(
        "reshape_4d_to_2d",
        [("x", [1, 4, 2, 8])],
        [("y", [8, 8])],
        [_pb_node("Reshape", "r0", ["x", "sh"], ["y"])],
        extra_initializers=[_pb_tensor_i64("sh", [8, -1])],
    )
    run_and_record(
        "Reshape 4D->2D [1,4,2,8]->[8,8]",
        m_r42,
        [("x", r42_x)],
        [8, 8],
        bit_exact=True,
    )

    for br_desc, in_sh, out_sh in [
        ("CLS bridge fwd [1,1,192]->[1,192]", [1, 1, 192], [1, 192]),
        ("CLS bridge rev [1,192]->[1,1,192] (N>128)", [1, 192], [1, 1, 192]),
    ]:
        bx = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=in_sh))
        m_br = _pb_model(
            "reshape_cls_bridge",
            [("x", in_sh)],
            [("y", out_sh)],
            [_pb_node("Reshape", "r0", ["x", "sh"], ["y"])],
            extra_initializers=[_pb_tensor_i64("sh", out_sh)],
        )
        run_and_record(
            f"Reshape {br_desc}",
            m_br,
            [("x", bx)],
            out_sh,
            bit_exact=True,
        )

    # 6b. Transpose: 4D explicit, 4D H=197 > 128 chunked, default reverse (4D & 2D), 3D perm
    tr_specs = [
        ("4D explicit [1,3,16,64]->[1,3,64,16]", [1, 3, 16, 64], [1, 3, 64, 16], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        ("4D H=197>128 chunked [1,3,197,64]->[1,3,64,197]", [1, 3, 197, 64], [1, 3, 64, 197], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        ("4D default reverse [1,4,8,1]->[1,8,4,1]", [1, 4, 8, 1], [1, 8, 4, 1], []),
        ("2D default reverse [4,8]->[8,4]", [4, 8], [8, 4], []),
        ("3D perm=[2,1,0] [1,4,8]->[8,4,1]", [1, 4, 8], [8, 4, 1], [_pb_attr_ints("perm", [2, 1, 0])]),
    ]
    for tr_desc, tr_in, tr_out, tr_attrs in tr_specs:
        tx = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=tr_in))
        m_tr = _pb_model(
            "transpose_rand",
            [("x", tr_in)],
            [("y", tr_out)],
            [_pb_node("Transpose", "t0", ["x"], ["y"], tr_attrs)],
        )
        run_and_record(
            f"Transpose {tr_desc}",
            m_tr,
            [("x", tx)],
            tr_out,
            bit_exact=True,
        )

    # 6c. Slice (opset 13): 3D H=1 CLS extract, 4D neg/INT64_MAX/step=2, optional axes/steps, 2D o0=1
    sl_cls_x = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=(1, 16, 32)))
    m_sl_cls = _pb_model(
        "slice_3d_cls",
        [("x", [1, 16, 32])],
        [("y", [1, 1, 32])],
        [_pb_node("Slice", "sl0", ["x", "starts", "ends", "axes", "steps"], ["y"])],
        opset=13,
        extra_initializers=[
            _pb_tensor_i64("starts", [0]),
            _pb_tensor_i64("ends", [1]),
            _pb_tensor_i64("axes", [1]),
            _pb_tensor_i64("steps", [1]),
        ],
    )
    run_and_record(
        "Slice opset13 3D H=1 CLS [1,16,32]->[1,1,32]",
        m_sl_cls,
        [("x", sl_cls_x)],
        [1, 1, 32],
        bit_exact=True,
    )

    sl_neg_x = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=(1, 4, 6, 96)))
    m_sl_neg = _pb_model(
        "slice_4d_neg_max",
        [("x", [1, 4, 6, 96])],
        [("y", [1, 4, 2, 32])],
        [_pb_node("Slice", "sl0", ["x", "starts", "ends", "axes", "steps"], ["y"])],
        opset=13,
        extra_initializers=[
            _pb_tensor_i64("starts", [-4, 32]),
            _pb_tensor_i64("ends", [9223372036854775807, -32]),
            _pb_tensor_i64("axes", [-2, -1], use_raw=False),
            _pb_tensor_i64("steps", [2, 1], use_raw=False),
        ],
    )
    run_and_record(
        "Slice opset13 4D neg/INT64_MAX/step2 [1,4,6,96]->[1,4,2,32]",
        m_sl_neg,
        [("x", sl_neg_x)],
        [1, 4, 2, 32],
        bit_exact=True,
    )

    sl_opt_x = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=(1, 12, 16)))
    m_sl_opt = _pb_model(
        "slice_3in_opt",
        [("x", [1, 12, 16])],
        [("y", [1, 8, 16])],
        [_pb_node("Slice", "sl0", ["x", "starts", "ends"], ["y"])],
        opset=13,
        extra_initializers=[
            _pb_tensor_i64("starts", [0, 2]),
            _pb_tensor_i64("ends", [1, 10]),
        ],
    )
    run_and_record(
        "Slice opset13 3-input opt axes/steps [1,12,16]->[1,8,16]",
        m_sl_opt,
        [("x", sl_opt_x)],
        [1, 8, 16],
        bit_exact=True,
    )

    sl_2d_x = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=(4, 16)))
    m_sl_2d = _pb_model(
        "slice_2d_o0_1",
        [("x", [4, 16])],
        [("y", [1, 16])],
        [_pb_node("Slice", "sl0", ["x", "starts", "ends", "axes"], ["y"])],
        opset=13,
        extra_initializers=[
            _pb_tensor_i64("starts", [2]),
            _pb_tensor_i64("ends", [3]),
            _pb_tensor_i64("axes", [0]),
        ],
    )
    run_and_record(
        "Slice opset13 2D o0=1 [4,16]->[1,16]",
        m_sl_2d,
        [("x", sl_2d_x)],
        [1, 16],
        bit_exact=True,
    )

    # 6d. Concat with static-const FP16 operand (CLS token prepend, constants.bin)
    cls3d_const = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 1, 32)))
    cls3d_x = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 15, 32)))
    m_cc_cls3d = _pb_model(
        "concat_3d_cls_const",
        [("x", [1, 15, 32])],
        [("y", [1, 16, 32])],
        [_pb_node("Concat", "cat0", ["cls_token", "x"], ["y"], [_pb_attr_int("axis", 1)])],
        initializers=[("cls_token", cls3d_const)],
    )
    run_and_record(
        "Concat 3D H=1 axis=1 static cls_token [1,1,32]+[1,15,32]->[1,16,32]",
        m_cc_cls3d,
        [("x", cls3d_x)],
        [1, 16, 32],
        bit_exact=True,
        expect_constants=True,
    )

    cls4d_const = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 16, 1, 1)))
    cls4d_x = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 16, 1, 196)))
    m_cc_cls4d = _pb_model(
        "concat_4d_w197_const",
        [("x", [1, 16, 1, 196])],
        [("y", [1, 16, 1, 197])],
        [_pb_node("Concat", "cat0", ["cls_token", "x"], ["y"], [_pb_attr_int("axis", 3)])],
        initializers=[("cls_token", cls4d_const)],
    )
    run_and_record(
        "Concat 4D axis=3 static cls_token W=197 [1,16,1,1]+[1,16,1,196]->[1,16,1,197]",
        m_cc_cls4d,
        [("x", cls4d_x)],
        [1, 16, 1, 197],
        bit_exact=True,
        expect_constants=True,
    )

    # 6e. Dynamic batched MatMul (2D, 2D M=1, 3D, 3D act x init, 4D fused trB & trA)
    for mm_desc, a_sh, b_sh, y_sh in [
        ("2D [4,16]@[16,8]", [4, 16], [16, 8], [4, 8]),
        ("2D M=1 [1,16]@[16,8]", [1, 16], [16, 8], [1, 8]),
        ("3D [2,8,16]@[2,16,8]", [2, 8, 16], [2, 16, 8], [2, 8, 8]),
    ]:
        ma = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=a_sh))
        mb = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=b_sh))
        m_mm = _pb_model(
            "matmul_dyn",
            [("a", a_sh), ("b", b_sh)],
            [("y", y_sh)],
            [_pb_node("MatMul", "mm0", ["a", "b"], ["y"])],
        )
        run_and_record(
            f"MatMul {mm_desc}",
            m_mm,
            [("a", ma), ("b", mb)],
            y_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
        )

    mm_init_x = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(1, 8, 16)))
    mm_init_w = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(16, 32)))
    m_mm_init = _pb_model(
        "matmul_3d_act_init",
        [("x", [1, 8, 16])],
        [("y", [1, 8, 32])],
        [_pb_node("MatMul", "mm0", ["x", "w"], ["y"])],
        initializers=[("w", mm_init_w)],
    )
    def _assert_lifted_conv_only(t: Dict[str, int]) -> None:
        assert t.get("ne_matmul", 0) == 0 and t.get("conv", 0) >= 1, f"expected lifted 1x1 conv (ne_matmul=0, conv>=1), got {t}"

    run_and_record(
        "MatMul 3D act x FP16 init [1,8,16]@[16,32]",
        m_mm_init,
        [("x", mm_init_x)],
        [1, 8, 32],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_constants=False,
        check_tasks=_assert_lifted_conv_only,
    )

    # 4D fused trB: Q [1,3,16,64] @ Transpose(K [1,3,16,64], [0,1,3,2]) -> [1,3,16,16]
    qk_q = _canon_ne_norm(rng.uniform(-0.4, 0.4, size=(1, 3, 16, 64)))
    qk_k = _canon_ne_norm(rng.uniform(-0.4, 0.4, size=(1, 3, 16, 64)))
    m_qkt = _pb_model(
        "matmul_4d_qkt_fused_trB",
        [("q", [1, 3, 16, 64]), ("k", [1, 3, 16, 64])],
        [("y", [1, 3, 16, 16])],
        [
            _pb_node("Transpose", "tr_k", ["k"], ["kt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", "mm_qk", ["q", "kt"], ["y"]),
        ],
    )
    run_and_record(
        "MatMul 4D Q@Transpose(K) (fused trB) [1,3,16,64]->[1,3,16,16]",
        m_qkt,
        [("q", qk_q), ("k", qk_k)],
        [1, 3, 16, 16],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
    )

    # 4D fused trA: Transpose(Q [1,3,8,17], [0,1,3,2]) @ K [1,3,8,17] -> [1,3,17,17]
    qt_q = _canon_ne_norm(rng.uniform(-0.4, 0.4, size=(1, 3, 8, 17)))
    qt_k = _canon_ne_norm(rng.uniform(-0.4, 0.4, size=(1, 3, 8, 17)))
    m_qtk = _pb_model(
        "matmul_4d_qtk_fused_trA",
        [("q", [1, 3, 8, 17]), ("k", [1, 3, 8, 17])],
        [("y", [1, 3, 17, 17])],
        [
            _pb_node("Transpose", "tr_q", ["q"], ["qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", "mm_qk", ["qt", "k"], ["y"]),
        ],
    )
    run_and_record(
        "MatMul 4D Transpose(Q)@K (fused trA) [1,3,8,17]->[1,3,17,17]",
        m_qtk,
        [("q", qt_q), ("k", qt_k)],
        [1, 3, 17, 17],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )

    # 6f. Const-operand Add/Sub/Mul/Div (uniform scalar PE fast path & constants.bin) + dynamic Div
    sc_x = _canon_ne_norm(rng.uniform(-8.0, 8.0, size=(1, 3, 16, 16)))
    for op_name, val, desc in [
        ("Mul", 0.125, "uniform scalar Mul (attn scale 0.125, no constants.bin)"),
        ("Div", 8.0, "uniform scalar Div (/ 8.0, no constants.bin)"),
    ]:
        m_sc = _pb_model(
            f"const_scalar_{op_name.lower()}",
            [("x", [1, 3, 16, 16])],
            [("y", [1, 3, 16, 16])],
            [_pb_node(op_name, "op0", ["x", "c"], ["y"])],
            initializers=[("c", _canon_ne_norm(np.array([val], dtype="<f2")))],
        )
        run_and_record(
            desc,
            m_sc,
            [("x", sc_x)],
            [1, 3, 16, 16],
            max_ulp_limit=1,
            expect_constants=False,
        )

    pos_x = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 32, 1, 16)))
    pos_c = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 32, 1, 16)))
    for order_tag, ins in (("x+pos_embed", ["x", "pos_embed"]), ("pos_embed+x", ["pos_embed", "x"])):
        m_pos = _pb_model(
            f"const_pos_add_{order_tag}",
            [("x", [1, 32, 1, 16])],
            [("y", [1, 32, 1, 16])],
            [_pb_node("Add", "a0", ins, ["y"])],
            initializers=[("pos_embed", pos_c)],
        )
        run_and_record(
            f"Const Add {order_tag} [1,32,1,16]",
            m_pos,
            [("x", pos_x)],
            [1, 32, 1, 16],
            max_ulp_limit=1,
            expect_constants=True,
        )

    ch_c = _canon_ne_norm(rng.uniform(0.5, 4.0, size=(1, 16, 1, 1)))
    ch_x_signed = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 16, 1, 16)))
    ch_x_pos = _canon_ne_norm(rng.uniform(0.5, 4.0, size=(1, 16, 1, 16)))
    for op_name, order_tag, ins, x_arr, tol_kw in [
        ("Sub", "x-c", ["x", "c"], ch_x_signed, dict(max_ulp_limit=1)),
        ("Sub", "c-x", ["c", "x"], ch_x_signed, dict(max_ulp_limit=1)),
        ("Mul", "x*c", ["x", "c"], ch_x_signed, dict(max_ulp_limit=1)),
        ("Div", "x/c", ["x", "c"], ch_x_signed, dict(max_abs_limit=1e-2, rmse_limit=3e-3)),
        ("Div", "c/x", ["c", "x"], ch_x_pos, dict(max_abs_limit=1e-2, rmse_limit=3e-3)),
    ]:
        m_ch = _pb_model(
            f"const_ch_{op_name.lower()}_{order_tag}",
            [("x", [1, 16, 1, 16])],
            [("y", [1, 16, 1, 16])],
            [_pb_node(op_name, "op0", ins, ["y"])],
            initializers=[("c", ch_c)],
        )
        run_and_record(
            f"Const channel {op_name} ({order_tag}) [1,16,1,16]",
            m_ch,
            [("x", x_arr)],
            [1, 16, 1, 16],
            expect_constants=True,
            **tol_kw,
        )

    for div_desc, div_sh in (("4D [1,4,8,8]", [1, 4, 8, 8]), ("2D [4,8]", [4, 8])):
        da = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=div_sh))
        db = _canon_ne_norm(rng.uniform(0.5, 4.0, size=div_sh))
        m_div = _pb_model(
            "div_act_act",
            [("a", div_sh), ("b", div_sh)],
            [("y", div_sh)],
            [_pb_node("Div", "d0", ["a", "b"], ["y"])],
        )
        run_and_record(
            f"Dynamic Div {div_desc}",
            m_div,
            [("a", da), ("b", db)],
            div_sh,
            max_abs_limit=1.5e-2,
            rmse_limit=4e-3,
        )

    # ------------------------------------------------------------------
    # 7. Normalization, Reduction & Transformer ops: Gelu, Reciprocal, Sqrt,
    #    ReduceMean, Softmax, LayerNormalization, and 1-Block Channels-First ViT Fixture
    # ------------------------------------------------------------------
    # 7a. Gelu (opset 20: default & approximate="none")
    for g_desc, g_sh, g_attrs in [
        ("4D [1,16,1,16]", [1, 16, 1, 16], []),
        ("3D [1,8,16] approximate='none'", [1, 8, 16], [_pb_attr_str("approximate", "none")]),
        ("2D [4,16]", [4, 16], []),
    ]:
        gx = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=g_sh))
        m_gelu = _pb_model(
            "gelu_op20",
            [("x", g_sh)],
            [("y", g_sh)],
            [_pb_node("Gelu", "g0", ["x"], ["y"], g_attrs)],
            opset=20,
        )
        run_and_record(
            f"Gelu opset20 {g_desc}",
            m_gelu,
            [("x", gx)],
            g_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )

    # 7b. Reciprocal & Sqrt (4D, 3D, 2D)
    for op_name in ("Reciprocal", "Sqrt"):
        for u_desc, u_sh in (("4D [1,16,1,16]", [1, 16, 1, 16]), ("3D [1,8,16]", [1, 8, 16]), ("2D [4,16]", [4, 16])):
            ux = _canon_ne_norm(rng.uniform(0.25, 4.0, size=u_sh))
            m_u = _pb_model(
                f"{op_name.lower()}_op20",
                [("x", u_sh)],
                [("y", u_sh)],
                [_pb_node(op_name, "u0", ["x"], ["y"])],
                opset=20,
            )
            run_and_record(
                f"{op_name} {u_desc}",
                m_u,
                [("x", ux)],
                u_sh,
                max_abs_limit=1e-2,
                rmse_limit=3e-3,
                expect_non_nan_flag=True,
            )

    # 7c. ReduceMean (opset 13 attr axes & opset 18 input axes: ViT channel, spatial keepdims=1/0, 3D)
    rm_vit_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 192, 1, 16)))
    m_rm13 = _pb_model(
        "rm_vit_op13",
        [("x", [1, 192, 1, 16])],
        [("y", [1, 1, 1, 16])],
        [_pb_node("ReduceMean", "rm0", ["x"], ["y"], [_pb_attr_ints("axes", [1]), _pb_attr_int("keepdims", 1)])],
        opset=13,
    )
    run_and_record(
        "ReduceMean opset13 attr axes=[1] ViT [1,192,1,16]->[1,1,1,16]",
        m_rm13,
        [("x", rm_vit_x)],
        [1, 1, 1, 16],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )

    m_rm18 = _pb_model(
        "rm_vit_op18",
        [("x", [1, 192, 1, 16])],
        [("y", [1, 1, 1, 16])],
        [_pb_node("ReduceMean", "rm0", ["x", "axes"], ["y"], [_pb_attr_int("keepdims", 1)])],
        opset=18,
        extra_initializers=[_pb_tensor_i64("axes", [1])],
    )
    run_and_record(
        "ReduceMean opset18 input axes=[1] ViT [1,192,1,16]->[1,1,1,16]",
        m_rm18,
        [("x", rm_vit_x)],
        [1, 1, 1, 16],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )

    rm_sp_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 16, 4, 4)))
    for kd, out_sh in ((1, [1, 16, 1, 1]), (0, [1, 16])):
        m_rm_sp = _pb_model(
            f"rm_sp_kd{kd}",
            [("x", [1, 16, 4, 4])],
            [("y", out_sh)],
            [_pb_node("ReduceMean", "rm0", ["x", "axes"], ["y"], [_pb_attr_int("keepdims", kd)])],
            opset=18,
            extra_initializers=[_pb_tensor_i64("axes", [2, 3])],
        )
        run_and_record(
            f"ReduceMean opset18 spatial axes=[2,3] keepdims={kd} -> {out_sh}",
            m_rm_sp,
            [("x", rm_sp_x)],
            out_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
        )

    rm_3d_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 16, 32)))
    m_rm3d = _pb_model(
        "rm_3d_op18",
        [("x", [1, 16, 32])],
        [("y", [1, 16, 1])],
        [_pb_node("ReduceMean", "rm0", ["x", "axes"], ["y"], [_pb_attr_int("keepdims", 1)])],
        opset=18,
        extra_initializers=[_pb_tensor_i64("axes", [-1])],
    )
    run_and_record(
        "ReduceMean opset18 3D axes=[-1] [1,16,32]->[1,16,1]",
        m_rm3d,
        [("x", rm_3d_x)],
        [1, 16, 1],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )

    # 7d. Softmax (opset 13 & 20: 4D attn, 4D channel, 3D, 2D [1,32] & [4,16])
    sm_specs = [
        ("opset13 4D attn [1,3,16,16] axis=-1", [1, 3, 16, 16], 13, [_pb_attr_int("axis", -1)]),
        ("opset20 4D channel [1,16,1,16] axis=1", [1, 16, 1, 16], 20, [_pb_attr_int("axis", 1)]),
        ("opset20 3D [1,8,16] default axis=-1", [1, 8, 16], 20, []),
        ("opset20 2D [1,32] axis=-1", [1, 32], 20, [_pb_attr_int("axis", -1)]),
        ("opset20 2D [4,16] axis=-1", [4, 16], 20, [_pb_attr_int("axis", -1)]),
    ]
    for sm_desc, sm_sh, sm_opset, sm_attrs in sm_specs:
        smx = _canon_ne_norm(rng.uniform(-3.0, 3.0, size=sm_sh))
        m_sm = _pb_model(
            "softmax_rand",
            [("x", sm_sh)],
            [("y", sm_sh)],
            [_pb_node("Softmax", "sm0", ["x"], ["y"], sm_attrs)],
            opset=sm_opset,
        )
        run_and_record(
            f"Softmax {sm_desc}",
            m_sm,
            [("x", smx)],
            sm_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
        )

    # 7e. LayerNormalization (opset 17 & 20: with bias, without bias, explicit eps)
    ln_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 16, 32)))
    ln_gamma = _canon_ne_norm(rng.uniform(0.5, 1.5, size=(32,)))
    ln_beta = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(32,)))
    ln_cases = [
        ("opset17 3D [1,16,32] bias + default eps=1e-5", 17, ["x", "gamma", "beta"],
         [("gamma", ln_gamma), ("beta", ln_beta)], [_pb_attr_int("axis", -1)]),
        ("opset20 3D [1,16,32] no-bias", 20, ["x", "gamma"],
         [("gamma", ln_gamma)], [_pb_attr_int("axis", -1)]),
        ("opset20 3D [1,16,32] bias + eps=1e-4", 20, ["x", "gamma", "beta"],
         [("gamma", ln_gamma), ("beta", ln_beta)], [_pb_attr_int("axis", -1), _pb_attr_float("epsilon", 1e-4)]),
    ]
    for ln_desc, ln_opset, ln_ins, ln_inits, ln_attrs in ln_cases:
        m_ln = _pb_model(
            "layernorm_rand",
            [("x", [1, 16, 32])],
            [("y", [1, 16, 32])],
            [_pb_node("LayerNormalization", "ln0", ln_ins, ["y"], ln_attrs)],
            initializers=ln_inits,
            opset=ln_opset,
        )
        run_and_record(
            f"LayerNormalization {ln_desc}",
            m_ln,
            [("x", ln_x)],
            [1, 16, 32],
            max_abs_limit=2.5e-2,
            rmse_limit=8e-3,
            expect_constants=True,
        )

    # 7f. End-to-end compact single-input opset-20 1-block channels-first ViT fixture
    #     [1, 3, 16, 16] -> 2x Conv(2x2, s=2) -> [1, 24, 4, 4] -> 4x Slice H -> Concat(cls, axis=3)
    #     -> [1, 24, 1, 17] -> Add(pos_embed) -> LN1 -> MHSA(3x8, fused Q^T@K, Softmax) -> Res1
    #     -> LN2 -> MLP(24->48->Gelu->24) -> Res2 -> Final LN -> Slice CLS -> Reshape -> Gemm [1, 10]
    conv2x2_attrs = [
        _pb_attr_ints("kernel_shape", [2, 2]),
        _pb_attr_ints("strides", [2, 2]),
        _pb_attr_ints("pads", [0, 0, 0, 0]),
    ]
    conv1x1_attrs = [
        _pb_attr_ints("kernel_shape", [1, 1]),
        _pb_attr_ints("strides", [1, 1]),
        _pb_attr_ints("pads", [0, 0, 0, 0]),
    ]

    def _build_vit1(quant_mode: Optional[str] = None) -> bytes:
        v_inits: List[Tuple[str, np.ndarray]] = [
            ("ln_eps", _canon_ne_norm(np.array([1e-3], dtype="<f2"))),
            ("qk_scale", _canon_ne_norm(np.array([8.0 ** -0.5], dtype="<f2"))),
            ("patch_w1", _canon_ne_norm(rng.uniform(-0.35, 0.35, size=(12, 3, 2, 2)))),
            ("patch_b1", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(12,)))),
            ("patch_w2", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(24, 12, 2, 2)))),
            ("patch_b2", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(24,)))),
            ("cls_token", _canon_ne_norm(rng.uniform(-0.3, 0.3, size=(1, 24, 1, 1)))),
            ("pos_embed", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(1, 24, 1, 17)))),
        ]
        v_extra: List[bytes] = [
            _pb_tensor_i64("axes_ch1", [1]),
            _pb_tensor_i64("slice_ax_h", [2]),
            _pb_tensor_i64("slice_ax_w", [3]),
            _pb_tensor_i64("slice_step1", [1]),
            _pb_tensor_i64("sh_heads", [1, 3, 8, 17]),
            _pb_tensor_i64("sh_flat", [1, 24, 1, 17]),
            _pb_tensor_i64("sh_cls_2d", [1, 24]),
        ] + [_pb_tensor_i64(f"idx_{i}", [i]) for i in range(5)]
        v_nodes: List[bytes] = []

        def _add_weight(wname: str, w_raw: np.ndarray) -> str:
            if quant_mode is None:
                v_inits.append((wname, _canon_ne_norm(w_raw)))
                return wname
            dims = list(w_raw.shape)
            if quant_mode == "int8":
                q, s = _quantize_sym_per_ch(w_raw, 127)
                v_extra.append(_pb_tensor_quant_raw(f"{wname}_q", ONNX_INT8, dims, q.astype(np.int8).tobytes()))
                v_inits.append((f"{wname}_s", s))
                v_nodes.append(_pb_dequant_node(f"dq_{wname}", f"{wname}_q", f"{wname}_s", wname, axis=0))
            elif quant_mode == "int4":
                q, s = _quantize_sym_per_ch(w_raw, 7)
                v_extra.append(_pb_tensor_quant_raw(f"{wname}_q", ONNX_INT4, dims, _pack_4bit_nibbles(_signed4_to_nibbles(q))))
                v_inits.append((f"{wname}_s", s))
                v_nodes.append(_pb_dequant_node(f"dq_{wname}", f"{wname}_q", f"{wname}_s", wname, axis=0))
            elif quant_mode == "pal4":
                cb, idx = _palettize_k(w_raw, 16)
                v_inits.append((f"{wname}_cb", cb))
                v_extra.append(_pb_tensor_quant_raw(f"{wname}_idx_q", ONNX_UINT4, dims, _pack_4bit_nibbles(idx)))
                v_nodes.append(_pb_cast_i64_node(f"cast_{wname}", f"{wname}_idx_q", f"{wname}_idx"))
                v_nodes.append(_pb_gather_node(f"gath_{wname}", f"{wname}_cb", f"{wname}_idx", wname, axis=0))
            else:
                raise ValueError(quant_mode)
            return wname

        def _emit_cf_ln(pfx: str, inp: str, out: str) -> None:
            g_nm, b_nm = f"{pfx}_g", f"{pfx}_b"
            v_inits.append((g_nm, _canon_ne_norm(rng.uniform(0.8, 1.2, size=(1, 24, 1, 1)))))
            v_inits.append((b_nm, _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(1, 24, 1, 1)))))
            v_nodes.extend([
                _pb_node("ReduceMean", f"{pfx}_rm1", [inp, "axes_ch1"], [f"{pfx}_m"], [_pb_attr_int("keepdims", 1)]),
                _pb_node("Sub", f"{pfx}_sub", [inp, f"{pfx}_m"], [f"{pfx}_d"]),
                _pb_node("Mul", f"{pfx}_sq", [f"{pfx}_d", f"{pfx}_d"], [f"{pfx}_d2"]),
                _pb_node("ReduceMean", f"{pfx}_rm2", [f"{pfx}_d2", "axes_ch1"], [f"{pfx}_v"], [_pb_attr_int("keepdims", 1)]),
                _pb_node("Add", f"{pfx}_eps", [f"{pfx}_v", "ln_eps"], [f"{pfx}_ve"]),
                _pb_node("Sqrt", f"{pfx}_sqrt", [f"{pfx}_ve"], [f"{pfx}_std"]),
                _pb_node("Reciprocal", f"{pfx}_rcp", [f"{pfx}_std"], [f"{pfx}_inv"]),
                _pb_node("Mul", f"{pfx}_norm", [f"{pfx}_d", f"{pfx}_inv"], [f"{pfx}_n"]),
                _pb_node("Mul", f"{pfx}_sc", [f"{pfx}_n", g_nm], [f"{pfx}_s"]),
                _pb_node("Add", f"{pfx}_bi", [f"{pfx}_s", b_nm], [out]),
            ])

        v_nodes.append(_pb_node("Conv", "p1", ["input", "patch_w1", "patch_b1"], ["ps1"], conv2x2_attrs))
        v_nodes.append(_pb_node("Conv", "p2", ["ps1", "patch_w2", "patch_b2"], ["pgrid"], conv2x2_attrs))
        row_names = []
        for r in range(4):
            rn = f"prow_{r}"
            v_nodes.append(_pb_node("Slice", f"psl_{r}", ["pgrid", f"idx_{r}", f"idx_{r + 1}", "slice_ax_h", "slice_step1"], [rn]))
            row_names.append(rn)
        v_nodes.append(_pb_node("Concat", "cat_cls", ["cls_token"] + row_names, ["tok0"], [_pb_attr_int("axis", 3)]))
        v_nodes.append(_pb_node("Add", "add_pos", ["tok0", "pos_embed"], ["x0"]))

        _emit_cf_ln("ln1", "x0", "ln1_out")
        for tag in ("q", "k", "v"):
            wn = _add_weight(f"w_{tag}", rng.uniform(-0.25, 0.25, size=(24, 24, 1, 1)))
            v_inits.append((f"b_{tag}", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(24,)))))
            v_nodes.append(_pb_node("Conv", f"c_{tag}", ["ln1_out", wn, f"b_{tag}"], [f"{tag}_p"], conv1x1_attrs))
            v_nodes.append(_pb_node("Reshape", f"r_{tag}", [f"{tag}_p", "sh_heads"], [f"{tag}_h"]))

        v_nodes.extend([
            _pb_node("Transpose", "tr_q", ["q_h"], ["q_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", "mm_qk", ["q_t", "k_h"], ["qk"]),
            _pb_node("Mul", "sc_qk", ["qk", "qk_scale"], ["qks"]),
            _pb_node("Softmax", "sm_attn", ["qks"], ["attn"], [_pb_attr_int("axis", -1)]),
            _pb_node("Transpose", "tr_v", ["v_h"], ["v_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", "mm_av", ["attn", "v_t"], ["av_t"]),
            _pb_node("Transpose", "tr_av", ["av_t"], ["av_h"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", "r_av", ["av_h", "sh_flat"], ["av_flat"]),
        ])
        for wname, bname, w_lim, w_sh, b_lim, b_sh in [
            ("w_out", "b_out", 0.25, (24, 24, 1, 1), 0.1, (24,)),
            ("w_fc1", "b_fc1", 0.25, (48, 24, 1, 1), 0.1, (48,)),
            ("w_fc2", "b_fc2", 0.2, (24, 48, 1, 1), 0.1, (24,)),
            ("w_head", "b_head", 0.3, (10, 24), 0.2, (10,)),
        ]:
            _add_weight(wname, rng.uniform(-w_lim, w_lim, size=w_sh))
            v_inits.append((bname, _canon_ne_norm(rng.uniform(-b_lim, b_lim, size=b_sh))))

        v_nodes.append(_pb_node("Conv", "c_out", ["av_flat", "w_out", "b_out"], ["attn_out"], conv1x1_attrs))
        v_nodes.append(_pb_node("Add", "res1", ["x0", "attn_out"], ["x1"]))

        _emit_cf_ln("ln2", "x1", "ln2_out")
        v_nodes.extend([
            _pb_node("Conv", "fc1", ["ln2_out", "w_fc1", "b_fc1"], ["m1"], conv1x1_attrs),
            _pb_node("Gelu", "gelu", ["m1"], ["m2"]),
            _pb_node("Conv", "fc2", ["m2", "w_fc2", "b_fc2"], ["mout"], conv1x1_attrs),
            _pb_node("Add", "res2", ["x1", "mout"], ["x2"]),
        ])
        _emit_cf_ln("lnf", "x2", "lnf_out")
        v_nodes.extend([
            _pb_node("Slice", "sl_cls", ["lnf_out", "idx_0", "idx_1", "slice_ax_w", "slice_step1"], ["cls_4d"]),
            _pb_node("Reshape", "r_cls", ["cls_4d", "sh_cls_2d"], ["cls_2d"]),
            _pb_node("Gemm", "head", ["cls_2d", "w_head", "b_head"], ["logits"], [_pb_attr_int("transB", 1)]),
        ])

        return _pb_model(
            "vit_1block_cf_opset20" if quant_mode is None else f"vit_1block_cf_{quant_mode}",
            [("input", [1, 3, 16, 16])],
            [("logits", [1, 10])],
            v_nodes,
            initializers=v_inits,
            opset=20 if quant_mode is None else 21,
            extra_initializers=v_extra,
        )

    m_vit1 = _build_vit1(None)
    for part_mode, part_tag in ((None, "1-stage"), ("2", "2-stage partition")):
        vx = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 3, 16, 16)))
        run_and_record(
            f"Compact 1-Block Channels-First ViT [1,3,16,16]->[1,10] ({part_tag})",
            m_vit1,
            [("input", vx)],
            [1, 10],
            max_abs_limit=4e-2,
            rmse_limit=1.5e-2,
            check_top1=True,
            expect_constants=True,
            partition=part_mode,
        )

    # ------------------------------------------------------------------
    # 8. Native Quantized & Palettized Weights Across ALL 9 Hardware Formats
    #    (INT8, UINT8, INT4, UINT4 via DequantizeLinear; pal1, pal2, pal4,
    #     pal6, pal8 via static Cast->Gather & direct INT64 Gather)
    # ------------------------------------------------------------------
    q_x_1x1 = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 16, 4, 4)))
    q_x_3x3 = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 8, 6, 6)))
    q_x_gemm = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 16)))
    q_x_sok = _canon_ne_norm(rng.uniform(-0.75, 0.75, size=(1, 16, 1, 4)))
    conv3x3_same_attrs = [_pb_attr_ints("kernel_shape", [3, 3]), _pb_attr_str("auto_pad", "SAME_UPPER")]
    conv3x3_pad1_attrs = [_pb_attr_ints("kernel_shape", [3, 3]), _pb_attr_ints("pads", [1, 1, 1, 1])]

    def _run_quant_consumer(
        label: str,
        graph_name: str,
        x_arr: np.ndarray,
        y_shape: Sequence[int],
        w_name: str,
        prefix_nodes: Sequence[bytes],
        inits: Sequence[Tuple[str, np.ndarray]],
        extra_inits: Sequence[bytes],
        *,
        opset: int,
        op: str = "Conv",
        op_attrs: Optional[Sequence[bytes]] = None,
        bias: Optional[np.ndarray] = None,
        act: Optional[Tuple[str, Sequence[bytes]]] = None,
        max_abs_limit: float = 1.5e-2,
        rmse_limit: float = 4e-3,
    ) -> None:
        all_inits = list(inits)
        op_ins = ["x", w_name]
        if bias is not None:
            all_inits.append(("b", bias))
            op_ins.append("b")
        attrs = (conv1x1_attrs if op == "Conv" else [_pb_attr_int("transB", 1)]) if op_attrs is None else list(op_attrs)
        nodes = list(prefix_nodes)
        op_out = "c_out" if act is not None else "y"
        nodes.append(_pb_node(op, "c0" if op == "Conv" else "g0", op_ins, [op_out], attrs))
        if act is not None:
            act_op, act_attrs = act
            nodes.append(_pb_node(act_op, "a0", [op_out], ["y"], act_attrs))
        model = _pb_model(
            graph_name,
            [("x", list(x_arr.shape))],
            [("y", list(y_shape))],
            nodes,
            initializers=all_inits,
            opset=opset,
            extra_initializers=extra_inits,
        )
        run_and_record(
            label,
            model,
            [("x", x_arr)],
            list(y_shape),
            max_abs_limit=max_abs_limit,
            rmse_limit=rmse_limit,
            expect_non_nan_flag=True,
        )

    def _run_deq_case(
        label: str,
        graph_name: str,
        x_arr: np.ndarray,
        y_shape: Sequence[int],
        w_q_tensor: bytes,
        w_scale: np.ndarray,
        *,
        opset: int,
        w_zp_tensor: Optional[bytes] = None,
        axis: Optional[int] = None,
        block_size: Optional[int] = None,
        op: str = "Conv",
        op_attrs: Optional[Sequence[bytes]] = None,
        bias: Optional[np.ndarray] = None,
        act: Optional[Tuple[str, Sequence[bytes]]] = None,
        max_abs_limit: float = 1.5e-2,
        rmse_limit: float = 4e-3,
    ) -> None:
        extra = [w_q_tensor]
        zp_name: Optional[str] = None
        if w_zp_tensor is not None:
            zp_name = "w_zp"
            extra.append(w_zp_tensor)
        dq = _pb_dequant_node("dq0", "w_q", "w_s", "w_deq", w_zp=zp_name, axis=axis, block_size=block_size)
        _run_quant_consumer(
            label, graph_name, x_arr, y_shape, "w_deq", [dq], [("w_s", w_scale)], extra,
            opset=opset, op=op, op_attrs=op_attrs, bias=bias, act=act,
            max_abs_limit=max_abs_limit, rmse_limit=rmse_limit,
        )

    def _run_pal_case(
        label: str,
        graph_name: str,
        x_arr: np.ndarray,
        y_shape: Sequence[int],
        cb: np.ndarray,
        idx_tensor: bytes,
        *,
        opset: int,
        via_cast: bool = True,
        saturate: Optional[int] = None,
        gather_axis: int = 0,
        op: str = "Conv",
        op_attrs: Optional[Sequence[bytes]] = None,
        bias: Optional[np.ndarray] = None,
        act: Optional[Tuple[str, Sequence[bytes]]] = None,
        max_abs_limit: float = 1.5e-2,
        rmse_limit: float = 4e-3,
    ) -> None:
        prefix = [_pb_cast_i64_node("cast0", "idx_q", "idx_i64", saturate=saturate)] if via_cast else []
        prefix.append(_pb_gather_node("gath0", "cb", "idx_i64", "w_pal", axis=gather_axis))
        _run_quant_consumer(
            label, graph_name, x_arr, y_shape, "w_pal", prefix, [("cb", cb)], [idx_tensor],
            opset=opset, op=op, op_attrs=op_attrs, bias=bias, act=act,
            max_abs_limit=max_abs_limit, rmse_limit=rmse_limit,
        )

    # 8a. INT8 (DequantizeLinear): 1x1 (per-tensor & per-channel, sym & asym, bias/no-bias),
    #     3x3 (SAME_UPPER), static Gemm, fused Relu/Gelu, non-fused HardSigmoid(0.25), subnormal scale
    i8_w_1x1 = rng.integers(-64, 64, size=(16, 16, 1, 1), dtype=np.int8)
    i8_s_pt = _canon_ne_norm(np.array(0.015625, dtype="<f2"))
    i8_s_pc = _canon_ne_norm(rng.uniform(0.008, 0.025, size=(16,)).astype("<f2"))
    i8_zp_pc = rng.integers(-24, 25, size=(16,), dtype=np.int8)
    i8_b_1x1 = _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(16,)).astype("<f2"))
    i8_wq_1x1 = _pb_tensor_quant_raw("w_q", ONNX_INT8, [16, 16, 1, 1], i8_w_1x1.tobytes())
    i8_wzp_pc = _pb_tensor_quant_raw("w_zp", ONNX_INT8, [16], i8_zp_pc.tobytes())

    _run_deq_case(
        "INT8 1x1 Conv per-tensor sym (no ZP, no bias) [1,16,4,4]", "i8_1x1_pt_sym",
        q_x_1x1, [1, 16, 4, 4], i8_wq_1x1, i8_s_pt, opset=19,
    )
    _run_deq_case(
        "INT8 1x1 Conv per-channel axis=0 sym + bias [1,16,4,4]", "i8_1x1_pc_sym_bias",
        q_x_1x1, [1, 16, 4, 4], i8_wq_1x1, i8_s_pc, opset=19, axis=0, bias=i8_b_1x1,
    )
    _run_deq_case(
        "INT8 1x1 Conv per-channel axis=0 asym ZP + bias [1,16,4,4]", "i8_1x1_pc_asym_bias",
        q_x_1x1, [1, 16, 4, 4], i8_wq_1x1, i8_s_pc, opset=19, w_zp_tensor=i8_wzp_pc, axis=0, bias=i8_b_1x1,
    )

    i8_w_3x3 = rng.integers(-48, 48, size=(12, 8, 3, 3), dtype=np.int8)
    i8_s_3x3 = _canon_ne_norm(rng.uniform(0.006, 0.016, size=(12,)).astype("<f2"))
    i8_zp_3x3 = rng.integers(-16, 17, size=(12,), dtype=np.int8)
    i8_b_3x3 = _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(12,)).astype("<f2"))
    _run_deq_case(
        "INT8 3x3 Conv SAME_UPPER asym ZP + bias [1,8,6,6]->[1,12,6,6]", "i8_3x3_same_upper",
        q_x_3x3, [1, 12, 6, 6],
        _pb_tensor_quant_raw("w_q", ONNX_INT8, [12, 8, 3, 3], i8_w_3x3.tobytes()),
        i8_s_3x3, opset=19,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_INT8, [12], i8_zp_3x3.tobytes()),
        axis=0, op_attrs=conv3x3_same_attrs, bias=i8_b_3x3,
    )

    i8_w_gemm = rng.integers(-64, 64, size=(24, 16), dtype=np.int8)
    i8_s_gemm = _canon_ne_norm(rng.uniform(0.008, 0.025, size=(24,)).astype("<f2"))
    i8_zp_gemm = rng.integers(-20, 21, size=(24,), dtype=np.int8)
    i8_b_gemm = _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(24,)).astype("<f2"))
    _run_deq_case(
        "INT8 static Gemm transB=1 asym ZP + bias [1,16]->[1,24]", "i8_gemm_transb1",
        q_x_gemm, [1, 24],
        _pb_tensor_quant_raw("w_q", ONNX_INT8, [24, 16], i8_w_gemm.tobytes()),
        i8_s_gemm, opset=19,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_INT8, [24], i8_zp_gemm.tobytes()),
        axis=0, op="Gemm", bias=i8_b_gemm,
    )

    for act_tag, act_op, act_attrs, act_opset in [
        ("fused Conv+Relu", "Relu", [], 19),
        ("fused Conv+Gelu", "Gelu", [], 20),
        ("non-fused Conv+HardSigmoid(0.25)", "HardSigmoid", [_pb_attr_float("alpha", 0.25), _pb_attr_float("beta", 0.5)], 19),
    ]:
        _run_deq_case(
            f"INT8 1x1 {act_tag} [1,16,4,4]", f"i8_1x1_{act_op.lower()}",
            q_x_1x1, [1, 16, 4, 4], i8_wq_1x1, i8_s_pc, opset=act_opset,
            w_zp_tensor=i8_wzp_pc, axis=0, bias=i8_b_1x1, act=(act_op, act_attrs),
        )

    # INT8 subnormal FP16 scale (0x0040 = 2^-18 -> scalePexp = 4)
    i8_s_sub = np.array([0x0040], dtype=np.uint16).view("<f2").reshape(())
    i8_b_sub = np.full((16,), 0x1000, dtype=np.uint16).view("<f2")
    q_x_sub = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 16, 2, 4)))
    _run_deq_case(
        "INT8 1x1 Conv subnormal FP16 scale (scalePexp=4) [1,16,2,4]", "i8_subnormal_scale",
        q_x_sub, [1, 16, 2, 4], i8_wq_1x1, i8_s_sub, opset=19,
        bias=i8_b_sub, max_abs_limit=2e-3, rmse_limit=5e-4,
    )

    # 8b. UINT8 (DequantizeLinear): 1x1 (raw_data per-ch & int32_data per-tensor), 3x3, static Gemm
    u8_w_1x1 = rng.integers(64, 192, size=(16, 16, 1, 1), dtype=np.uint8)
    u8_zp_pc = rng.integers(112, 144, size=(16,), dtype=np.uint8)
    _run_deq_case(
        "UINT8 1x1 Conv per-channel asym ZP + bias (raw_data) [1,16,4,4]", "u8_1x1_pc_raw",
        q_x_1x1, [1, 16, 4, 4],
        _pb_tensor_quant_raw("w_q", ONNX_UINT8, [16, 16, 1, 1], u8_w_1x1.tobytes()),
        i8_s_pc, opset=19,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_UINT8, [16], u8_zp_pc.tobytes()),
        axis=0, bias=i8_b_1x1,
    )
    _run_deq_case(
        "UINT8 1x1 Conv per-tensor asym ZP (int32_data) [1,16,4,4]", "u8_1x1_pt_i32",
        q_x_1x1, [1, 16, 4, 4],
        _pb_tensor_quant_int32("w_q", ONNX_UINT8, [16, 16, 1, 1], u8_w_1x1.ravel().tolist()),
        i8_s_pt, opset=19,
        w_zp_tensor=_pb_tensor_quant_int32("w_zp", ONNX_UINT8, [1], [128]),
    )

    u8_w_3x3 = rng.integers(80, 176, size=(12, 8, 3, 3), dtype=np.uint8)
    u8_zp_3x3 = rng.integers(116, 140, size=(12,), dtype=np.uint8)
    _run_deq_case(
        "UINT8 3x3 Conv SAME_UPPER asym ZP + bias [1,8,6,6]->[1,12,6,6]", "u8_3x3_same_upper",
        q_x_3x3, [1, 12, 6, 6],
        _pb_tensor_quant_raw("w_q", ONNX_UINT8, [12, 8, 3, 3], u8_w_3x3.tobytes()),
        i8_s_3x3, opset=19,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_UINT8, [12], u8_zp_3x3.tobytes()),
        axis=0, op_attrs=conv3x3_same_attrs, bias=i8_b_3x3,
    )

    u8_w_gemm = rng.integers(64, 192, size=(24, 16), dtype=np.uint8)
    u8_zp_gemm = rng.integers(112, 144, size=(24,), dtype=np.uint8)
    _run_deq_case(
        "UINT8 static Gemm transB=1 asym ZP + bias [1,16]->[1,24]", "u8_gemm_transb1",
        q_x_gemm, [1, 24],
        _pb_tensor_quant_raw("w_q", ONNX_UINT8, [24, 16], u8_w_gemm.tobytes()),
        i8_s_gemm, opset=19,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_UINT8, [24], u8_zp_gemm.tobytes()),
        axis=0, op="Gemm", bias=i8_b_gemm,
    )

    # 8c. INT4 (DequantizeLinear opset 21): 1x1 sym & neg ZP (raw_data & packed int32_data),
    #     3x3, static Gemm, SOK Cout=768 > 512 + bias + Gelu
    i4_w_1x1 = _pack_4bit_nibbles(_signed4_to_nibbles(rng.integers(-8, 8, size=(16, 16, 1, 1))))
    i4_s_pc = _canon_ne_norm(rng.uniform(0.03, 0.09, size=(16,)).astype("<f2"))
    i4_s_pt = _canon_ne_norm(np.array(0.0625, dtype="<f2"))
    i4_zp_neg = _pack_4bit_nibbles(_signed4_to_nibbles(rng.integers(-8, 4, size=(16,))))
    i4_wq_1x1 = _pb_tensor_quant_raw("w_q", ONNX_INT4, [16, 16, 1, 1], i4_w_1x1)

    _run_deq_case(
        "INT4 1x1 Conv per-channel sym + bias (LSB raw_data) [1,16,4,4]", "i4_1x1_pc_sym",
        q_x_1x1, [1, 16, 4, 4], i4_wq_1x1, i4_s_pc, opset=21, axis=0, bias=i8_b_1x1,
    )
    _run_deq_case(
        "INT4 1x1 Conv per-channel neg ZP + bias (LSB raw_data) [1,16,4,4]", "i4_1x1_pc_negzp",
        q_x_1x1, [1, 16, 4, 4], i4_wq_1x1, i4_s_pc, opset=21,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_INT4, [16], i4_zp_neg),
        axis=0, bias=i8_b_1x1,
    )
    _run_deq_case(
        "INT4 1x1 Conv per-tensor neg ZP (packed int32_data) [1,16,4,4]", "i4_1x1_pt_i32",
        q_x_1x1, [1, 16, 4, 4],
        _pb_tensor_quant_int32("w_q", ONNX_INT4, [16, 16, 1, 1], list(i4_w_1x1)),
        i4_s_pt, opset=21,
        w_zp_tensor=_pb_tensor_quant_int32("w_zp", ONNX_INT4, [1], [int(_signed4_to_nibbles(np.array([-3]))[0])]),
        block_size=0,
    )

    i4_w_3x3 = _pack_4bit_nibbles(_signed4_to_nibbles(rng.integers(-8, 8, size=(12, 8, 3, 3))))
    i4_s_3x3 = _canon_ne_norm(rng.uniform(0.02, 0.06, size=(12,)).astype("<f2"))
    i4_zp_3x3 = _pack_4bit_nibbles(_signed4_to_nibbles(rng.integers(-4, 4, size=(12,))))
    _run_deq_case(
        "INT4 3x3 Conv SAME_UPPER neg ZP + bias [1,8,6,6]->[1,12,6,6]", "i4_3x3_same_upper",
        q_x_3x3, [1, 12, 6, 6],
        _pb_tensor_quant_raw("w_q", ONNX_INT4, [12, 8, 3, 3], i4_w_3x3),
        i4_s_3x3, opset=21,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_INT4, [12], i4_zp_3x3),
        axis=0, op_attrs=conv3x3_same_attrs, bias=i8_b_3x3,
    )

    i4_w_gemm = _pack_4bit_nibbles(_signed4_to_nibbles(rng.integers(-8, 8, size=(24, 16))))
    i4_s_gemm = _canon_ne_norm(rng.uniform(0.03, 0.09, size=(24,)).astype("<f2"))
    i4_zp_gemm = _pack_4bit_nibbles(_signed4_to_nibbles(rng.integers(-6, 6, size=(24,))))
    _run_deq_case(
        "INT4 static Gemm transB=1 neg ZP + bias [1,16]->[1,24]", "i4_gemm_transb1",
        q_x_gemm, [1, 24],
        _pb_tensor_quant_raw("w_q", ONNX_INT4, [24, 16], i4_w_gemm),
        i4_s_gemm, opset=21,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_INT4, [24], i4_zp_gemm),
        axis=0, op="Gemm", bias=i8_b_gemm,
    )

    i4_w_sok = _pack_4bit_nibbles(_signed4_to_nibbles(rng.integers(-7, 8, size=(768, 16, 1, 1))))
    i4_s_sok = _canon_ne_norm(rng.uniform(0.03, 0.08, size=(768,)).astype("<f2"))
    i4_b_sok = _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(768,)).astype("<f2"))
    _run_deq_case(
        "INT4 SOK Cout=768 1x1 Conv + bias + Gelu [1,16,1,4]->[1,768,1,4]", "i4_sok_768_gelu",
        q_x_sok, [1, 768, 1, 4],
        _pb_tensor_quant_raw("w_q", ONNX_INT4, [768, 16, 1, 1], i4_w_sok),
        i4_s_sok, opset=21, axis=0, bias=i4_b_sok, act=("Gelu", []),
        max_abs_limit=2e-2, rmse_limit=5e-3,
    )

    # 8d. UINT4 (DequantizeLinear opset 21): 1x1 (raw_data & packed int32_data), static Gemm
    u4_w_1x1 = _pack_4bit_nibbles(rng.integers(0, 16, size=(16, 16, 1, 1), dtype=np.uint8))
    u4_zp_pc = _pack_4bit_nibbles(rng.integers(4, 12, size=(16,), dtype=np.uint8))
    _run_deq_case(
        "UINT4 1x1 Conv per-channel asym ZP + bias (LSB raw_data) [1,16,4,4]", "u4_1x1_pc_raw",
        q_x_1x1, [1, 16, 4, 4],
        _pb_tensor_quant_raw("w_q", ONNX_UINT4, [16, 16, 1, 1], u4_w_1x1),
        i4_s_pc, opset=21,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_UINT4, [16], u4_zp_pc),
        axis=0, bias=i8_b_1x1,
    )
    _run_deq_case(
        "UINT4 1x1 Conv per-tensor asym ZP (packed int32_data) [1,16,4,4]", "u4_1x1_pt_i32",
        q_x_1x1, [1, 16, 4, 4],
        _pb_tensor_quant_int32("w_q", ONNX_UINT4, [16, 16, 1, 1], list(u4_w_1x1)),
        i4_s_pt, opset=21,
        w_zp_tensor=_pb_tensor_quant_int32("w_zp", ONNX_UINT4, [1], [8]),
    )

    u4_w_gemm = _pack_4bit_nibbles(rng.integers(0, 16, size=(24, 16), dtype=np.uint8))
    u4_zp_gemm = _pack_4bit_nibbles(rng.integers(4, 12, size=(24,), dtype=np.uint8))
    _run_deq_case(
        "UINT4 static Gemm transB=1 asym ZP + bias [1,16]->[1,24]", "u4_gemm_transb1",
        q_x_gemm, [1, 24],
        _pb_tensor_quant_raw("w_q", ONNX_UINT4, [24, 16], u4_w_gemm),
        i4_s_gemm, opset=21,
        w_zp_tensor=_pb_tensor_quant_raw("w_zp", ONNX_UINT4, [24], u4_zp_gemm),
        axis=0, op="Gemm", bias=i8_b_gemm,
    )

    # 8e. Palettized pal1, pal2, pal4, pal6, pal8 (Cast->Gather & direct INT64 Gather):
    #     1x1 Conv, 3x3 Conv, static Gemm, fused Relu/Gelu/1-op HardSigmoid(0.25), SOK Cout=768
    for pal_bits, via_cast, use_i32, has_bias, tag in [
        (1, True, False, True, "pal1 1x1 Conv Cast(UINT4->INT64)->Gather + bias"),
        (1, False, False, True, "pal1 1x1 Conv direct INT64 Gather + bias"),
        (2, True, True, False, "pal2 1x1 Conv Cast(UINT4 int32_data->INT64)->Gather"),
        (4, True, False, True, "pal4 1x1 Conv Cast(UINT4->INT64)->Gather + bias"),
        (4, False, False, True, "pal4 1x1 Conv direct INT64 Gather + bias"),
        (6, True, False, True, "pal6 1x1 Conv Cast(UINT8->INT64)->Gather + bias"),
        (8, True, True, True, "pal8 1x1 Conv Cast(UINT8 int32_data->INT64)->Gather + bias"),
    ]:
        n_ent = 1 << pal_bits
        cb = _canon_ne_norm(rng.uniform(-0.35, 0.35, size=(n_ent,)).astype("<f2"))
        idx_u8 = rng.integers(0, n_ent, size=(16, 16, 1, 1), dtype=np.uint8)
        if via_cast:
            if pal_bits <= 4:
                packed = _pack_4bit_nibbles(idx_u8)
                idx_t = (
                    _pb_tensor_quant_int32("idx_q", ONNX_UINT4, [16, 16, 1, 1], list(packed))
                    if use_i32
                    else _pb_tensor_quant_raw("idx_q", ONNX_UINT4, [16, 16, 1, 1], packed)
                )
                opset_p = 21
            else:
                idx_t = (
                    _pb_tensor_quant_int32("idx_q", ONNX_UINT8, [16, 16, 1, 1], idx_u8.ravel().tolist())
                    if use_i32
                    else _pb_tensor_quant_raw("idx_q", ONNX_UINT8, [16, 16, 1, 1], idx_u8.tobytes())
                )
                opset_p = 19
            g_axis = 0
        else:
            idx_t = _pb_tensor_i64("idx_i64", idx_u8.ravel().tolist(), dims=[16, 16, 1, 1])
            opset_p = 19
            g_axis = -1
        _run_pal_case(
            f"{tag} [1,16,4,4]", f"pal{pal_bits}_1x1",
            q_x_1x1, [1, 16, 4, 4], cb, idx_t, opset=opset_p,
            via_cast=via_cast, saturate=1 if (via_cast and pal_bits == 1) else None,
            gather_axis=g_axis, bias=i8_b_1x1 if has_bias else None,
        )

    # Palettized 3x3 Conv (pal4 SAME_UPPER + bias, pal6 NOTSET pad=1)
    cb_pal4 = _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(16,)).astype("<f2"))
    idx_pal4_3x3 = _pack_4bit_nibbles(rng.integers(0, 16, size=(12, 8, 3, 3), dtype=np.uint8))
    _run_pal_case(
        "pal4 3x3 Conv SAME_UPPER + bias [1,8,6,6]->[1,12,6,6]", "pal4_3x3_same_upper",
        q_x_3x3, [1, 12, 6, 6], cb_pal4,
        _pb_tensor_quant_raw("idx_q", ONNX_UINT4, [12, 8, 3, 3], idx_pal4_3x3),
        opset=21, op_attrs=conv3x3_same_attrs, bias=i8_b_3x3,
    )

    cb_pal6 = _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(64,)).astype("<f2"))
    idx_pal6_3x3 = rng.integers(0, 64, size=(12, 8, 3, 3), dtype=np.uint8)
    _run_pal_case(
        "pal6 3x3 Conv NOTSET pad=1 [1,8,6,6]->[1,12,6,6]", "pal6_3x3_pad1",
        q_x_3x3, [1, 12, 6, 6], cb_pal6,
        _pb_tensor_quant_raw("idx_q", ONNX_UINT8, [12, 8, 3, 3], idx_pal6_3x3.tobytes()),
        opset=19, op_attrs=conv3x3_pad1_attrs,
    )

    # Palettized static Gemm (pal4 via Cast->Gather + bias, pal8 via direct INT64 Gather)
    idx_pal4_gemm = _pack_4bit_nibbles(rng.integers(0, 16, size=(24, 16), dtype=np.uint8))
    _run_pal_case(
        "pal4 static Gemm transB=1 Cast(UINT4->INT64)->Gather + bias [1,16]->[1,24]", "pal4_gemm",
        q_x_gemm, [1, 24], cb_pal4,
        _pb_tensor_quant_raw("idx_q", ONNX_UINT4, [24, 16], idx_pal4_gemm),
        opset=21, op="Gemm", bias=i8_b_gemm,
    )

    cb_pal8 = _canon_ne_norm(rng.uniform(-0.3, 0.3, size=(256,)).astype("<f2"))
    idx_pal8_gemm = rng.integers(0, 256, size=(24, 16), dtype=np.int64)
    _run_pal_case(
        "pal8 static Gemm transB=1 direct INT64 Gather + bias [1,16]->[1,24]", "pal8_gemm_i64",
        q_x_gemm, [1, 24], cb_pal8,
        _pb_tensor_i64("idx_i64", idx_pal8_gemm.ravel().tolist(), dims=[24, 16]),
        opset=19, via_cast=False, op="Gemm", bias=i8_b_gemm,
    )

    # Palettized fused Conv+Relu, Conv+Gelu, and 1-op fused pal4 Conv+HardSigmoid(0.25)
    idx_pal4_1x1 = _pack_4bit_nibbles(rng.integers(0, 16, size=(16, 16, 1, 1), dtype=np.uint8))
    idx_pal4_1x1_t = _pb_tensor_quant_raw("idx_q", ONNX_UINT4, [16, 16, 1, 1], idx_pal4_1x1)
    for act_tag, act_op, act_attrs in [
        ("fused Conv+Relu", "Relu", []),
        ("fused Conv+Gelu", "Gelu", []),
        ("1-op fused Conv+HardSigmoid(0.25)", "HardSigmoid", [_pb_attr_float("alpha", 0.25), _pb_attr_float("beta", 0.5)]),
    ]:
        _run_pal_case(
            f"pal4 1x1 {act_tag} + bias [1,16,4,4]", f"pal4_1x1_{act_op.lower()}",
            q_x_1x1, [1, 16, 4, 4], cb_pal4, idx_pal4_1x1_t,
            opset=21, bias=i8_b_1x1, act=(act_op, act_attrs),
        )

    # Palettized SOK Cout=768 > 512: pal4 1x1 Conv + bias + Gelu
    idx_pal4_sok = _pack_4bit_nibbles(rng.integers(0, 16, size=(768, 16, 1, 1), dtype=np.uint8))
    _run_pal_case(
        "pal4 SOK Cout=768 1x1 Conv + bias + Gelu [1,16,1,4]->[1,768,1,4]", "pal4_sok_768_gelu",
        q_x_sok, [1, 768, 1, 4], cb_pal4,
        _pb_tensor_quant_raw("idx_q", ONNX_UINT4, [768, 16, 1, 1], idx_pal4_sok),
        opset=21, bias=i4_b_sok, act=("Gelu", []), max_abs_limit=2e-2, rmse_limit=5e-3,
    )

    # 8f. Compact 1-block quantized channels-first ViT (INT8, INT4, and PAL4) end-to-end vs ORT FP16
    for qmode in ("int8", "int4", "pal4"):
        qvx = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 3, 16, 16)))
        run_and_record(
            f"Compact 1-Block Quantized ViT ({qmode.upper()}) [1,3,16,16]->[1,10]",
            _build_vit1(qmode),
            [("input", qvx)],
            [1, 10],
            max_abs_limit=4e-2,
            rmse_limit=1.5e-2,
            check_top1=True,
            expect_constants=True,
        )

    # ------------------------------------------------------------------
    # 9. LLM Foundations (M9): Neg, RMSNormalization (opset 23),
    #    >3 runtime inputs + multi-output packed/partitioned graphs, and
    #    compact 1-block quantized LLM decoder (Prefill W>1 & Decode W=1)
    # ------------------------------------------------------------------
    # 9a. Neg: 4D, 3D, 2D [1, C], and 2D [M, K] with randomized + edge FP16 values (0 ULP vs ORT)
    for tag, shape in [
        ("4D", [1, 8, 2, 8]),
        ("3D", [2, 4, 8]),
        ("2D [1,C]", [1, 16]),
        ("2D [M,K]", [4, 8]),
    ]:
        n_elem = int(np.prod(shape))
        raw_x = rng.uniform(-16.0, 16.0, size=n_elem).astype("<f2")
        raw_bits = raw_x.view(np.uint16).copy()
        raw_bits[: len(edge_bits)] = edge_bits
        x_neg = raw_bits.view("<f2").reshape(shape)
        m_neg = _pb_model("neg_rand", [("x", shape)], [("y", shape)], [_pb_node("Neg", "n0", ["x"], ["y"])], opset=20)
        run_and_record(
            f"Neg {tag} {shape} (random+edges)",
            m_neg,
            [("x", x_neg)],
            shape,
            bit_exact=True,
        )

    # 9b. RMSNormalization (opset 23, natively supported by ORT >= 1.22):
    #     4D axis=1 & axis=-1, 3D axis=-1 (init & runtime Scale), 2D [1, C] & [M, K], eps=1e-5 & 0.0
    rms_cases = [
        ("4D axis=1", [1, 16, 2, 8], [16, 1, 1], 1),
        ("4D axis=-1", [1, 16, 2, 8], [8], -1),
        ("3D axis=-1", [2, 4, 8], [8], -1),
        ("2D [1,C] axis=-1", [1, 16], [16], -1),
        ("2D [M,K] axis=-1", [4, 8], [8], -1),
    ]
    for tag, x_sh, sc_sh, axis in rms_cases:
        x_rms = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=x_sh))
        # Avoid near-zero rows for eps=0.0 stability
        x_rms = _canon_ne_norm(np.where(np.abs(x_rms) < 0.15, np.copysign(0.25, x_rms), x_rms))
        sc_rms = _canon_ne_norm(rng.uniform(0.5, 1.5, size=sc_sh))
        for eps in (1e-5, 0.0):
            m_rms = _pb_model(
                f"rms_{axis}_eps{eps}",
                [("x", x_sh)],
                [("y", x_sh)],
                [_pb_node("RMSNormalization", "r0", ["x", "scale"], ["y"],
                          [_pb_attr_int("axis", axis), _pb_attr_float("epsilon", eps)])],
                initializers=[("scale", sc_rms)],
                opset=23,
            )
            run_and_record(
                f"RMSNormalization opset23 {tag} {x_sh} eps={eps}",
                m_rms,
                [("x", x_rms)],
                x_sh,
                max_abs_limit=2.5e-2,
                rmse_limit=6e-3,
                expect_constants=True,
            )

    # 3D RMSNormalization with runtime [1, 8] Scale input
    x_rms3_rt = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(2, 4, 8)))
    sc_rms3_rt = _canon_ne_norm(rng.uniform(0.5, 1.5, size=(1, 8)))
    m_rms3_rt = _pb_model(
        "rms_3d_rt_scale",
        [("x", [2, 4, 8]), ("scale", [1, 8])],
        [("y", [2, 4, 8])],
        [_pb_node("RMSNormalization", "r0", ["x", "scale"], ["y"],
                  [_pb_attr_int("axis", -1), _pb_attr_float("epsilon", 1e-5)])],
        opset=23,
    )
    run_and_record(
        "RMSNormalization opset23 3D runtime Scale [2,4,8]+[1,8] eps=1e-5",
        m_rms3_rt,
        [("x", x_rms3_rt), ("scale", sc_rms3_rt)],
        [2, 4, 8],
        max_abs_limit=2.5e-2,
        rmse_limit=6e-3,
    )

    # 9c. >3 runtime inputs (6 inputs) + multi-output (3 outputs): single-stage packed & 2-stage partitioned
    sh_6x = [1, 8, 1, 4]
    sh_6h = [1, 4, 1, 4]
    sh_6kv = [1, 8, 1, 8]
    m_6in3out = _pb_model(
        "six_in_three_out",
        [("x", sh_6x), ("cos", sh_6h), ("sin", sh_6h), ("mask", sh_6x), ("k_cache", sh_6x), ("v_cache", sh_6x)],
        [("y", sh_6x), ("k_new", sh_6kv), ("v_new", sh_6kv)],
        [
            _pb_node("Slice", "x_lo", ["x", "sl0", "sl4", "ax1", "st1"], ["xl"]),
            _pb_node("Slice", "x_hi", ["x", "sl4", "sl8", "ax1", "st1"], ["xh"]),
            _pb_node("Neg", "neg_xh", ["xh"], ["nxh"]),
            _pb_node("Mul", "m1", ["xl", "cos"], ["lc"]),
            _pb_node("Mul", "m2", ["nxh", "sin"], ["ns"]),
            _pb_node("Add", "a1", ["lc", "ns"], ["rlo"]),
            _pb_node("Mul", "m3", ["xh", "cos"], ["hc"]),
            _pb_node("Mul", "m4", ["xl", "sin"], ["ls"]),
            _pb_node("Add", "a2", ["hc", "ls"], ["rhi"]),
            _pb_node("Concat", "cat_rot", ["rlo", "rhi"], ["x_rot"], [_pb_attr_int("axis", 1)]),
            _pb_node("Add", "add_mask", ["x_rot", "mask"], ["y"]),
            _pb_node("Concat", "cat_k", ["k_cache", "x_rot"], ["k_new"], [_pb_attr_int("axis", 3)]),
            _pb_node("Concat", "cat_v", ["v_cache", "x"], ["v_new"], [_pb_attr_int("axis", 3)]),
        ],
        opset=23,
        extra_initializers=[
            _pb_tensor_i64("sl0", [0]),
            _pb_tensor_i64("sl4", [4]),
            _pb_tensor_i64("sl8", [8]),
            _pb_tensor_i64("ax1", [1]),
            _pb_tensor_i64("st1", [1]),
        ],
    )
    feeds_6in = [
        ("x", _canon_ne_norm(rng.uniform(-2.0, 2.0, size=sh_6x))),
        ("cos", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=sh_6h))),
        ("sin", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=sh_6h))),
        ("mask", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=sh_6x))),
        ("k_cache", _canon_ne_norm(rng.uniform(-2.0, 2.0, size=sh_6x))),
        ("v_cache", _canon_ne_norm(rng.uniform(-2.0, 2.0, size=sh_6x))),
    ]
    run_and_record_multi(
        "6 runtime inputs + 3 outputs (1-stage packed)",
        m_6in3out,
        feeds_6in,
        [sh_6x, sh_6kv, sh_6kv],
        max_abs_limit=5e-3,
        rmse_limit=2e-3,
        expect_packed_inputs=True,
        expect_stages=1,
        partition="off",
    )
    run_and_record_multi(
        "6 runtime inputs + 3 outputs (2-stage partitioned)",
        m_6in3out,
        feeds_6in,
        [sh_6x, sh_6kv, sh_6kv],
        max_abs_limit=5e-3,
        rmse_limit=2e-3,
        expect_stages=2,
        partition="2",
    )

    # 9d. Compact 1-block quantized (INT4 + PAL4) LLM decoder: Prefill (W=8) & Decode (W=1, 4D M=1 MatMul)
    for mode_tag, w_len, p_len in (("Prefill W=8, P=4", 8, 4), ("Decode W=1, P=8 (4D M=1 MatMul)", 1, 8)):
        d_m, h_q, h_kv, mlp_d = 32, 4, 2, 64
        hd = d_m // h_q
        t_len = p_len + w_len
        m_llm = build_llm_decoder_1block_onnx(
            rng, d_model=d_m, h_q=h_q, h_kv=h_kv, mlp_dim=mlp_d, w_len=w_len, p_len=p_len,
            graph_name=f"llm_1block_w{w_len}_p{p_len}",
        )
        pos = np.arange(p_len, p_len + w_len, dtype=np.float32)[None, :]
        inv_freq = (10000.0 ** (-np.arange(0, hd, 2, dtype=np.float32) / float(hd)))[:, None]
        angles = inv_freq * pos
        cos_a = _canon_ne_norm(np.cos(angles).reshape(1, 1, hd // 2, w_len))
        sin_a = _canon_ne_norm(np.sin(angles).reshape(1, 1, hd // 2, w_len))
        mask_a = np.zeros((1, 1, w_len, t_len), dtype="<f2")
        for r in range(w_len):
            for c in range(t_len):
                if c > p_len + r:
                    mask_a[0, 0, r, c] = np.float16(-1000.0)
        feeds_llm = [
            ("x", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, d_m, 1, w_len)))),
            ("cos", cos_a),
            ("sin", sin_a),
            ("mask", _canon_ne_norm(mask_a)),
            ("k_cache", _canon_ne_norm(rng.uniform(-0.75, 0.75, size=(1, h_kv, p_len, hd)))),
            ("v_cache", _canon_ne_norm(rng.uniform(-0.75, 0.75, size=(1, h_kv, p_len, hd)))),
        ]
        run_and_record_multi(
            f"Compact 1-Block Quantized LLM Decoder {mode_tag} [D={d_m},Hq={h_q},Hkv={h_kv},MLP={mlp_d}]",
            m_llm,
            feeds_llm,
            [[1, d_m, 1, w_len], [1, h_kv, t_len, hd], [1, h_kv, t_len, hd]],
            max_abs_limit=4e-2,
            rmse_limit=1.5e-2,
            expect_constants=True,
            expect_packed_inputs=True,
            partition="off",
        )

    # ------------------------------------------------------------------
    # 10. Audio / Whisper Foundations (M13): 3D 1D-Conv, quantized/palettized
    #     K=1 1D-Conv, multi-output Split, Unsqueeze & Squeeze, and compact
    #     end-to-end Whisper Encoder + Cross-Attention Decoder block
    # ------------------------------------------------------------------
    # 10a. FP16 3D 1D-Conv (6 tests)
    conv1d_specs = [
        ("Whisper conv1 k=3 s=1 pad=[1,1] + bias", [1, 16, 64], [32, 16, 3], True, 1, 1, "NOTSET", [1, 1], [1, 32, 64]),
        ("Whisper conv2 k=3 s=2 pad=[1,1] + bias", [1, 32, 64], [32, 32, 3], True, 1, 2, "NOTSET", [1, 1], [1, 32, 32]),
        ("Causal depthwise k=4 s=1 pad=[3,0] nobias", [1, 16, 32], [16, 1, 4], False, 16, 1, "NOTSET", [3, 0], [1, 16, 32]),
        ("auto_pad=SAME_UPPER k=3 s=1 + bias", [1, 16, 32], [24, 16, 3], True, 1, 1, "SAME_UPPER", None, [1, 24, 32]),
        ("auto_pad=SAME_LOWER k=3 s=1 + bias", [1, 16, 32], [24, 16, 3], True, 1, 1, "SAME_LOWER", None, [1, 24, 32]),
        ("auto_pad=VALID k=3 s=1 + bias", [1, 16, 32], [24, 16, 3], True, 1, 1, "VALID", None, [1, 24, 30]),
    ]
    for desc, x_sh, w_sh, has_bias, group, stride, auto_pad, pads, y_sh in conv1d_specs:
        x_c1 = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=x_sh))
        w_c1 = _canon_ne_norm(rng.uniform(-0.35, 0.35, size=w_sh))
        inits_c1: List[Tuple[str, np.ndarray]] = [("w", w_c1)]
        nd_ins_c1 = ["x", "w"]
        if has_bias:
            inits_c1.append(("b", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(w_sh[0],)))))
            nd_ins_c1.append("b")
        attrs_c1 = [
            _pb_attr_ints("kernel_shape", [w_sh[2]]),
            _pb_attr_ints("strides", [stride]),
            _pb_attr_int("group", group),
        ]
        if auto_pad != "NOTSET":
            attrs_c1.append(_pb_attr_str("auto_pad", auto_pad))
        elif pads is not None:
            attrs_c1.append(_pb_attr_ints("pads", pads))
        m_c1 = _pb_model(
            "conv1d_fp16",
            [("x", x_sh)],
            [("y", y_sh)],
            [_pb_node("Conv", "c1d", nd_ins_c1, ["y"], attrs_c1)],
            initializers=inits_c1,
            opset=20,
        )
        run_and_record(
            f"1D-Conv FP16 {desc} {x_sh}->{y_sh}",
            m_c1,
            [("x", x_c1)],
            y_sh,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            expect_non_nan_flag=True,
        )

    # 10b. Quantized / Palettized K=1 1D-Conv (3 tests: INT8, INT4+ZP, PAL4)
    q1d_x = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 16, 32)))
    q1d_b = _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(24,)))
    q1d_attrs = [
        _pb_attr_ints("kernel_shape", [1]),
        _pb_attr_ints("strides", [1]),
        _pb_attr_ints("pads", [0, 0]),
    ]
    # INT8 per-channel pointwise K=1 1D-Conv with bias
    w_q1d_i8 = rng.uniform(-0.5, 0.5, size=(24, 16, 1))
    q_i8_1d, s_i8_1d = _quantize_sym_per_ch(w_q1d_i8, 127)
    m_c1_i8 = _pb_model(
        "conv1d_int8_k1",
        [("x", [1, 16, 32])],
        [("y", [1, 24, 32])],
        [
            _pb_dequant_node("deq_i8", "wq", "ws", "wd", axis=0),
            _pb_node("Conv", "c1d_i8", ["x", "wd", "b"], ["y"], q1d_attrs),
        ],
        initializers=[("ws", s_i8_1d), ("b", q1d_b)],
        extra_initializers=[_pb_tensor_quant_raw("wq", ONNX_INT8, [24, 16, 1], q_i8_1d.astype(np.int8).tobytes())],
        opset=21,
    )
    run_and_record(
        "1D-Conv INT8 per-channel K=1 + bias [1,16,32]->[1,24,32]",
        m_c1_i8,
        [("x", q1d_x)],
        [1, 24, 32],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
    )

    # INT4 per-channel + ZP pointwise K=1 1D-Conv with bias
    q_i4_1d = rng.integers(-6, 6, size=(24, 16, 1), dtype=np.int16)
    zp_i4_1d = rng.integers(-2, 3, size=(24,), dtype=np.int16)
    s_i4_1d = _canon_ne_norm(rng.uniform(0.02, 0.08, size=(24,)).astype("<f2"))
    m_c1_i4 = _pb_model(
        "conv1d_int4_zp_k1",
        [("x", [1, 16, 32])],
        [("y", [1, 24, 32])],
        [
            _pb_dequant_node("deq_i4", "wq", "ws", "wd", w_zp="wzp", axis=0),
            _pb_node("Conv", "c1d_i4", ["x", "wd", "b"], ["y"], q1d_attrs),
        ],
        initializers=[("ws", s_i4_1d), ("b", q1d_b)],
        extra_initializers=[
            _pb_tensor_quant_raw("wq", ONNX_INT4, [24, 16, 1], _pack_4bit_nibbles(_signed4_to_nibbles(q_i4_1d))),
            _pb_tensor_quant_raw("wzp", ONNX_INT4, [24], _pack_4bit_nibbles(_signed4_to_nibbles(zp_i4_1d))),
        ],
        opset=21,
    )
    run_and_record(
        "1D-Conv INT4 per-channel+ZP K=1 + bias [1,16,32]->[1,24,32]",
        m_c1_i4,
        [("x", q1d_x)],
        [1, 24, 32],
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
    )

    # PAL4 (Cast UINT4->INT64 + Gather) pointwise K=1 1D-Conv with bias
    cb_1d, idx_1d = _palettize_k(rng.uniform(-0.4, 0.4, size=(24, 16, 1)), 16)
    m_c1_p4 = _pb_model(
        "conv1d_pal4_k1",
        [("x", [1, 16, 32])],
        [("y", [1, 24, 32])],
        [
            _pb_cast_i64_node("cast_p4", "iq", "i64"),
            _pb_gather_node("gath_p4", "cb", "i64", "wp", axis=0),
            _pb_node("Conv", "c1d_p4", ["x", "wp", "b"], ["y"], q1d_attrs),
        ],
        initializers=[("cb", cb_1d), ("b", q1d_b)],
        extra_initializers=[_pb_tensor_quant_raw("iq", ONNX_UINT4, [24, 16, 1], _pack_4bit_nibbles(idx_1d))],
        opset=21,
    )
    run_and_record(
        "1D-Conv PAL4 Cast+Gather K=1 + bias [1,16,32]->[1,24,32]",
        m_c1_p4,
        [("x", q1d_x)],
        [1, 24, 32],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
    )

    # 10c. Multi-output Split (5 tests, checking ALL outputs via run_and_record_multi)
    split_op18_cases = [
        ("opset18 equal num_outputs=3 4D", [1, 12, 2, 8], 1, 3, [[1, 4, 2, 8], [1, 4, 2, 8], [1, 4, 2, 8]]),
        ("opset18 equal num_outputs=3 3D", [1, 12, 8], 1, 3, [[1, 4, 8], [1, 4, 8], [1, 4, 8]]),
        ("opset18 uneven ceil-chunk 3D [3,3,1]", [1, 7, 8], 1, 3, [[1, 3, 8], [1, 3, 8], [1, 1, 8]]),
        ("opset18 uneven ceil-chunk lifted 2D [3,3,1]", [7, 8], 0, 3, [[3, 8], [3, 8], [1, 8]]),
    ]
    for desc, x_sh, ax, n_out, y_shs in split_op18_cases:
        x_sp = _canon_ne_norm(rng.uniform(-8.0, 8.0, size=x_sh))
        out_names = [f"y{i}" for i in range(n_out)]
        m_sp = _pb_model(
            "split_op18",
            [("x", x_sh)],
            list(zip(out_names, y_shs)),
            [_pb_node("Split", "sp0", ["x"], out_names, [_pb_attr_int("axis", ax), _pb_attr_int("num_outputs", n_out)])],
            opset=18,
        )
        run_and_record_multi(
            f"Split {desc} {x_sh} axis={ax}",
            m_sp,
            [("x", x_sp)],
            y_shs,
            bit_exact=True,
        )

    # Opset 13 explicit split [2, 5, 1] on 3D [1, 8, 8] axis=1
    x_sp13 = _canon_ne_norm(rng.uniform(-8.0, 8.0, size=(1, 8, 8)))
    y_sp13_shs = [[1, 2, 8], [1, 5, 8], [1, 1, 8]]
    m_sp13 = _pb_model(
        "split_op13_3d",
        [("x", [1, 8, 8])],
        [("y0", [1, 2, 8]), ("y1", [1, 5, 8]), ("y2", [1, 1, 8])],
        [_pb_node("Split", "sp13", ["x", "sp"], ["y0", "y1", "y2"], [_pb_attr_int("axis", 1)])],
        extra_initializers=[_pb_tensor_i64("sp", [2, 5, 1])],
        opset=13,
    )
    run_and_record_multi(
        "Split opset13 explicit [2,5,1] 3D [1,8,8] axis=1",
        m_sp13,
        [("x", x_sp13)],
        y_sp13_shs,
        bit_exact=True,
    )

    # 10d. Unsqueeze & Squeeze (6 tests, 0 ULP bit-exact; paired with Neg so zero-cost view graphs emit a hardware op)
    usq_cases = [
        ("Unsqueeze 2D->3D neg axis [-3]", [4, 8], [-3], [1, 4, 8]),
        ("Unsqueeze 2D->4D unsorted axes [3,0]", [4, 1], [3, 0], [1, 4, 1, 1]),
        ("Unsqueeze 3D->4D axis [2]", [1, 16, 8], [2], [1, 16, 1, 8]),
    ]
    for desc, x_sh, axes, y_sh in usq_cases:
        x_u = _canon_ne_norm(rng.uniform(-8.0, 8.0, size=x_sh))
        m_u = _pb_model(
            "unsqueeze_rand",
            [("x", x_sh)],
            [("y", y_sh)],
            [
                _pb_node("Unsqueeze", "u0", ["x", "ax"], ["u"]),
                _pb_node("Neg", "n0", ["u"], ["y"]),
            ],
            extra_initializers=[_pb_tensor_i64("ax", axes)],
            opset=20,
        )
        run_and_record(
            f"{desc} {x_sh}->{y_sh}",
            m_u,
            [("x", x_u)],
            y_sh,
            bit_exact=True,
        )

    sq_cases: List[Tuple[str, List[int], Optional[List[int]], List[int]]] = [
        ("Squeeze 4D->3D explicit axis [2]", [1, 16, 1, 8], [2], [1, 16, 8]),
        ("Squeeze 4D->2D omitted axes", [1, 1, 4, 8], None, [4, 8]),
        ("Squeeze 3D->2D neg axis [-3]", [1, 4, 8], [-3], [4, 8]),
    ]
    for desc, x_sh, axes, y_sh in sq_cases:
        x_sq = _canon_ne_norm(rng.uniform(-8.0, 8.0, size=x_sh))
        sq_ins = ["x"] if axes is None else ["x", "ax"]
        sq_extra = [] if axes is None else [_pb_tensor_i64("ax", axes)]
        m_sq = _pb_model(
            "squeeze_rand",
            [("x", x_sh)],
            [("y", y_sh)],
            [
                _pb_node("Squeeze", "s0", sq_ins, ["s"]),
                _pb_node("Neg", "n0", ["s"], ["y"]),
            ],
            extra_initializers=sq_extra,
            opset=20,
        )
        run_and_record(
            f"{desc} {x_sh}->{y_sh}",
            m_sq,
            [("x", x_sq)],
            y_sh,
            bit_exact=True,
        )

    # 10e. Compact End-to-End Whisper Encoder + Cross-Attention Decoder Block (2 tests: FP16 & INT4/PAL4)
    w_mask = np.zeros((1, 1, 8, 8), dtype="<f2")
    for r in range(8):
        for c in range(8):
            if c > r:
                w_mask[0, 0, r, c] = np.float16(-1000.0)
    for w_mode, w_tag in (("fp16", "FP16"), ("int4", "Quantized INT4+PAL4")):
        m_wh = build_whisper_enc_dec_1block_onnx(
            rng, quant_mode=w_mode, graph_name=f"whisper_1block_{w_mode}",
        )
        feeds_wh = [
            ("mel", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 16, 32)))),
            ("dec_in", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 16, 8)))),
            ("dec_mask", _canon_ne_norm(w_mask)),
        ]
        run_and_record_multi(
            f"Compact Whisper Encoder+Decoder Block ({w_tag}) [1,16,32]+[1,16,8]->[1,16,16],[1,16,8]",
            m_wh,
            feeds_wh,
            [[1, 16, 16], [1, 16, 8]],
            max_abs_limit=4e-2,
            rmse_limit=1.5e-2,
            expect_constants=True,
        )

    # ------------------------------------------------------------------
    # 11. Moonshine ASR Foundations (M14): Tanh, rank-polymorphic Sigmoid,
    #     GroupNormalization (opset 21), extended 1D-Conv, and realistic
    #     Moonshine architectural compositions
    # ------------------------------------------------------------------
    # 11a. Tanh: 4D, 3D, 2D, and fused 2D Conv + Tanh (4 tests)
    for tanh_desc, tanh_sh in [
        ("4D [1,4,2,4]", [1, 4, 2, 4]),
        ("3D [1,8,16]", [1, 8, 16]),
        ("2D [4,8]", [4, 8]),
    ]:
        tx = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=tanh_sh))
        m_tanh = _pb_model(
            "tanh_rand",
            [("x", tanh_sh)],
            [("y", tanh_sh)],
            [_pb_node("Tanh", "tanh0", ["x"], ["y"])],
            opset=21,
        )
        run_and_record(
            f"Tanh {tanh_desc}",
            m_tanh,
            [("x", tx)],
            tanh_sh,
            max_abs_limit=5e-3,
            rmse_limit=1.5e-3,
            expect_non_nan_flag=True,
        )

    m_conv_tanh = _pb_model(
        "conv_tanh_fused",
        [("x", [1, 4, 6, 6])],
        [("y", [1, 6, 6, 6])],
        [
            _pb_node("Conv", "c0", ["x", "w", "b"], ["h0"], act_cattrs),
            _pb_node("Tanh", "tanh0", ["h0"], ["y"]),
        ],
        initializers=[("w", act_cw), ("b", act_cb)],
        opset=21,
    )
    run_and_record(
        "Conv + Tanh (fused) [1,4,6,6]->[1,6,6,6]",
        m_conv_tanh,
        [("x", act_cx)],
        [1, 6, 6, 6],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )

    # 11b. Rank-polymorphic Sigmoid: 3D and 2D (2 tests)
    for sig_desc, sig_sh in [
        ("3D [1,8,16]", [1, 8, 16]),
        ("2D [4,8]", [4, 8]),
    ]:
        sx = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=sig_sh))
        m_sig = _pb_model(
            "sigmoid_poly",
            [("x", sig_sh)],
            [("y", sig_sh)],
            [_pb_node("Sigmoid", "sig0", ["x"], ["y"])],
            opset=21,
        )
        run_and_record(
            f"Sigmoid {sig_desc}",
            m_sig,
            [("x", sx)],
            sig_sh,
            max_abs_limit=5e-3,
            rmse_limit=1.5e-3,
            expect_non_nan_flag=True,
        )

    # 11c. GroupNormalization (opset 21): G=1 and G=4 across 3D & 4D (5 tests)
    gn_cases = [
        ("G=1 3D [1,16,12]", [1, 16, 12], 1),
        ("G=1 3D [1,288,8]", [1, 288, 8], 1),
        ("G=1 4D [1,8,2,4]", [1, 8, 2, 4], 1),
        ("G=4 4D [1,8,2,4]", [1, 8, 2, 4], 4),
        ("G=4 3D [1,8,12]", [1, 8, 12], 4),
    ]
    for gn_desc, gn_sh, gn_g in gn_cases:
        c_dim = gn_sh[1]
        gx = _canon_ne_norm(rng.uniform(-1.5, 1.5, size=gn_sh))
        g_sc = _canon_ne_norm(rng.uniform(0.5, 1.5, size=(c_dim,)))
        g_bi = _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(c_dim,)))
        m_gn = _pb_model(
            "groupnorm_op21",
            [("x", gn_sh)],
            [("y", gn_sh)],
            [
                _pb_node(
                    "GroupNormalization",
                    "gn0",
                    ["x", "sc", "bi"],
                    ["y"],
                    [_pb_attr_int("num_groups", gn_g), _pb_attr_float("epsilon", 1e-5)],
                )
            ],
            initializers=[("sc", g_sc), ("bi", g_bi)],
            opset=21,
        )
        run_and_record(
            f"GroupNormalization {gn_desc}",
            m_gn,
            [("x", gx)],
            gn_sh,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
        )

    # 11d. Extended 1D Conv: k=7 s=3 (nobias/+bias), dw k=9 s=1, k=16 s=2, k=1 s=3, Win=400 hout=132>128 (6 tests)
    ext_conv1d_specs = [
        ("k=7 s=3 dense nobias", [1, 8, 25], [16, 8, 7], False, 1, 3, None, [1, 16, 7]),
        ("k=7 s=3 dense + bias", [1, 8, 25], [16, 8, 7], True, 1, 3, None, [1, 16, 7]),
        ("k=9 s=1 dw group=C pads=[4,4]", [1, 8, 16], [8, 1, 9], True, 8, 1, [4, 4], [1, 8, 16]),
        ("k=16 s=2 padded [7,7]", [1, 8, 32], [8, 8, 16], True, 1, 2, [7, 7], [1, 8, 16]),
        ("k=1 s=3 strided", [1, 8, 16], [8, 8, 1], True, 1, 3, None, [1, 8, 6]),
        ("Win=400 k=7 s=3 hout=132>128", [1, 8, 400], [8, 8, 7], True, 1, 3, None, [1, 8, 132]),
    ]
    for desc, x_sh, w_sh, has_bias, group, stride, pads, y_sh in ext_conv1d_specs:
        x_ec = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=x_sh))
        w_ec = _canon_ne_norm(rng.uniform(-0.25, 0.25, size=w_sh))
        inits_ec: List[Tuple[str, np.ndarray]] = [("w", w_ec)]
        nd_ins_ec = ["x", "w"]
        if has_bias:
            inits_ec.append(("b", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(w_sh[0],)))))
            nd_ins_ec.append("b")
        attrs_ec = [
            _pb_attr_ints("kernel_shape", [w_sh[2]]),
            _pb_attr_ints("strides", [stride]),
            _pb_attr_int("group", group),
        ]
        if pads is not None:
            attrs_ec.append(_pb_attr_ints("pads", pads))
        m_ec = _pb_model(
            "conv1d_ext_fp16",
            [("x", x_sh)],
            [("y", y_sh)],
            [_pb_node("Conv", "c1d_ext", nd_ins_ec, ["y"], attrs_ec)],
            initializers=inits_ec,
            opset=21,
        )
        run_and_record(
            f"1D-Conv FP16 extended {desc} {x_sh}->{y_sh}",
            m_ec,
            [("x", x_ec)],
            y_sh,
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            expect_non_nan_flag=True,
        )

    # 11e. Realistic Moonshine Architectural Compositions (3 tests)
    # 11e-1. Moonshine Encoder Stem: Conv1D(k=1) -> Tanh -> GroupNorm(1, D) -> Conv1D(k=7, s=3) -> Gelu -> Conv1D(k=3, s=2) -> Gelu
    st_cin, st_d, st_t1 = 16, 16, 37
    st_t2 = (st_t1 - 7) // 3 + 1  # 11
    st_s = (st_t2 - 3) // 2 + 1   # 5
    st_inits = [
        ("w1", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(st_d, st_cin, 1)))),
        ("gn_s", _canon_ne_norm(rng.uniform(0.7, 1.3, size=(st_d,)))),
        ("gn_b", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(st_d,)))),
        ("w2", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(2 * st_d, st_d, 7)))),
        ("b2", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(2 * st_d,)))),
        ("w3", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(st_d, 2 * st_d, 3)))),
        ("b3", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(st_d,)))),
    ]
    m_stem = _pb_model(
        "moonshine_stem_block",
        [("x", [1, st_cin, st_t1])],
        [("y", [1, st_d, st_s])],
        [
            _pb_node("Conv", "c1", ["x", "w1"], ["h1"], [_pb_attr_ints("kernel_shape", [1]), _pb_attr_ints("strides", [1])]),
            _pb_node("Tanh", "th1", ["h1"], ["t1"]),
            _pb_node("GroupNormalization", "gn1", ["t1", "gn_s", "gn_b"], ["g1"],
                     [_pb_attr_int("num_groups", 1), _pb_attr_float("epsilon", 1e-5)]),
            _pb_node("Conv", "c2", ["g1", "w2", "b2"], ["h2"], [_pb_attr_ints("kernel_shape", [7]), _pb_attr_ints("strides", [3])]),
            _pb_node("Gelu", "gl2", ["h2"], ["g2"]),
            _pb_node("Conv", "c3", ["g2", "w3", "b3"], ["h3"], [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("strides", [2])]),
            _pb_node("Gelu", "gl3", ["h3"], ["y"]),
        ],
        initializers=st_inits,
        opset=21,
    )
    run_and_record(
        f"Moonshine Encoder Stem [1,{st_cin},{st_t1}]->[1,{st_d},{st_s}]",
        m_stem,
        [("x", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, st_cin, st_t1))))],
        [1, st_d, st_s],
        max_abs_limit=3e-2,
        rmse_limit=1e-2,
    )

    # 11e-2. Partial RoPE Attention Block (rotary_dim=32 of d_h=36, H=2, D=72, S=8)
    pr_h, pr_dh, pr_r, pr_s = 2, 36, 32, 8
    pr_d = pr_h * pr_dh
    pr_half = pr_r // 2
    pr_inits = [
        ("qkv_w", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(3 * pr_d, pr_d, 1)))),
        ("o_w", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(pr_d, pr_d, 1)))),
        ("attn_sc", _canon_ne_norm(np.array([pr_dh ** -0.5], dtype=np.float32))),
    ]
    pr_extra = [
        _pb_tensor_i64("c0", [0]),
        _pb_tensor_i64("c1", [1]),
        _pb_tensor_i64("c_half", [pr_half]),
        _pb_tensor_i64("c_r", [pr_r]),
        _pb_tensor_i64("c_dh", [pr_dh]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_h", [1, pr_h, pr_dh, pr_s]),
        _pb_tensor_i64("sh_3d", [1, pr_d, pr_s]),
    ]
    pr_nodes = [
        _pb_node("Conv", "qkv", ["x", "qkv_w"], ["qkv_cat"], [_pb_attr_ints("kernel_shape", [1]), _pb_attr_ints("strides", [1])]),
        _pb_node("Split", "qkv_sp", ["qkv_cat"], ["q3", "k3", "v3"], [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)]),
        _pb_node("Reshape", "rq", ["q3", "sh_h"], ["qh"]),
        _pb_node("Reshape", "rk", ["k3", "sh_h"], ["kh"]),
        _pb_node("Reshape", "rv", ["v3", "sh_h"], ["vh"]),
    ]
    for tag, src, dst in (("q", "qh", "q_rot"), ("k", "kh", "k_rot")):
        pr_nodes.extend([
            _pb_node("Slice", f"{tag}_s0", [src, "c0", "c_half", "ax2", "c1"], [f"{tag}_lo"]),
            _pb_node("Slice", f"{tag}_s1", [src, "c_half", "c_r", "ax2", "c1"], [f"{tag}_hi"]),
            _pb_node("Slice", f"{tag}_s2", [src, "c_r", "c_dh", "ax2", "c1"], [f"{tag}_pass"]),
            _pb_node("Neg", f"{tag}_neg", [f"{tag}_hi"], [f"{tag}_nhi"]),
            _pb_node("Mul", f"{tag}_m1", [f"{tag}_lo", "cos"], [f"{tag}_lc"]),
            _pb_node("Mul", f"{tag}_m2", [f"{tag}_nhi", "sin"], [f"{tag}_ns"]),
            _pb_node("Add", f"{tag}_a1", [f"{tag}_lc", f"{tag}_ns"], [f"{tag}_rlo"]),
            _pb_node("Mul", f"{tag}_m3", [f"{tag}_hi", "cos"], [f"{tag}_hc"]),
            _pb_node("Mul", f"{tag}_m4", [f"{tag}_lo", "sin"], [f"{tag}_ls"]),
            _pb_node("Add", f"{tag}_a2", [f"{tag}_hc", f"{tag}_ls"], [f"{tag}_rhi"]),
            _pb_node("Concat", f"{tag}_cat", [f"{tag}_rlo", f"{tag}_rhi", f"{tag}_pass"], [dst], [_pb_attr_int("axis", 2)]),
        ])
    pr_nodes.extend([
        _pb_node("Mul", "q_sc", ["q_rot", "attn_sc"], ["q_scaled"]),
        _pb_node("Transpose", "trq", ["q_scaled"], ["qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Transpose", "trv", ["vh"], ["vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "mmqk", ["qt", "k_rot"], ["qk"]),
        _pb_node("Softmax", "sm", ["qk"], ["probs"], [_pb_attr_int("axis", -1)]),
        _pb_node("MatMul", "mmav", ["probs", "vt"], ["avt"]),
        _pb_node("Transpose", "trav", ["avt"], ["avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "rav", ["avh", "sh_3d"], ["av3"]),
        _pb_node("Conv", "oproj", ["av3", "o_w"], ["aout"], [_pb_attr_ints("kernel_shape", [1]), _pb_attr_ints("strides", [1])]),
        _pb_node("Add", "res", ["x", "aout"], ["y"]),
    ])
    m_prope = _pb_model(
        "moonshine_partial_rope_attn",
        [("x", [1, pr_d, pr_s]), ("cos", [1, 1, pr_half, pr_s]), ("sin", [1, 1, pr_half, pr_s])],
        [("y", [1, pr_d, pr_s])],
        pr_nodes,
        initializers=pr_inits,
        extra_initializers=pr_extra,
        opset=21,
    )
    pr_pos = np.arange(pr_s, dtype=np.float32)[None, :]
    pr_inv = (10000.0 ** (-np.arange(0, pr_r, 2, dtype=np.float32) / float(pr_r)))[:, None]
    pr_ang = pr_inv * pr_pos
    run_and_record(
        f"Moonshine Partial RoPE Attention (r={pr_r}/dh={pr_dh}, H={pr_h}, S={pr_s})",
        m_prope,
        [
            ("x", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, pr_d, pr_s)))),
            ("cos", _canon_ne_norm(np.cos(pr_ang).reshape(1, 1, pr_half, pr_s))),
            ("sin", _canon_ne_norm(np.sin(pr_ang).reshape(1, 1, pr_half, pr_s))),
        ],
        [1, pr_d, pr_s],
        max_abs_limit=3e-2,
        rmse_limit=1e-2,
    )

    # 11e-3. Weight-Only LayerNormalization + SwiGLU Decoder Block (fc1 -> Split(2) -> Sigmoid * Mul -> fc2)
    sw_d, sw_f = 32, 64
    sw_inits = [
        ("ln_g", _canon_ne_norm(rng.uniform(0.7, 1.3, size=(sw_d, 1, 1)))),
        ("fc1_w", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(2 * sw_f, sw_d, 1, 1)))),
        ("fc1_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(2 * sw_f,)))),
        ("fc2_w", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(sw_d, sw_f, 1, 1)))),
        ("fc2_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(sw_d,)))),
    ]
    m_swiglu = _pb_model(
        "moonshine_ln_swiglu_block",
        [("x", [1, sw_d, 1, 1])],
        [("y", [1, sw_d, 1, 1])],
        [
            _pb_node("LayerNormalization", "ln0", ["x", "ln_g"], ["xn"],
                     [_pb_attr_int("axis", 1), _pb_attr_float("epsilon", 1e-5)]),
            _pb_node("Conv", "fc1", ["xn", "fc1_w", "fc1_b"], ["f1"],
                     [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])]),
            _pb_node("Split", "sp", ["f1"], ["lin", "gate"], [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 2)]),
            _pb_node("Sigmoid", "sig", ["gate"], ["gs"]),
            _pb_node("Mul", "silu", ["gate", "gs"], ["g_act"]),
            _pb_node("Mul", "prod", ["g_act", "lin"], ["mid"]),
            _pb_node("Conv", "fc2", ["mid", "fc2_w", "fc2_b"], ["f2"],
                     [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])]),
            _pb_node("Add", "res", ["x", "f2"], ["y"]),
        ],
        initializers=sw_inits,
        opset=21,
    )
    run_and_record(
        f"Moonshine Weight-Only LayerNorm + SwiGLU Decoder Block [1,{sw_d},1,1]",
        m_swiglu,
        [("x", _canon_ne_norm(rng.uniform(-1.5, 1.5, size=(1, sw_d, 1, 1))))],
        [1, sw_d, 1, 1],
        max_abs_limit=3e-2,
        rmse_limit=1e-2,
    )

    # ------------------------------------------------------------------
    # 12. Parakeet-TDT / FastConformer Foundations (M16):
    #     BatchNormalization (opset 9+), constant Pad (opset 11+), and
    #     FastConformer-TDT architectural compositions
    # ------------------------------------------------------------------
    # 12a. BatchNormalization: 4D, 3D (opset 9), and Conformer Conv1D(k=9, g=8) -> BN -> SiLU (3 tests)
    for bn_desc, bn_sh, bn_opset in [
        ("4D [1,8,2,4] opset 21", [1, 8, 2, 4], 21),
        ("3D [1,16,12] opset 9", [1, 16, 12], 9),
    ]:
        bn_c = bn_sh[1]
        bx = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=bn_sh))
        b_sc = _canon_ne_norm(rng.uniform(0.5, 1.5, size=(bn_c,)))
        b_bi = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(bn_c,)))
        b_mn = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(bn_c,)))
        b_vr = _canon_ne_norm(rng.uniform(0.25, 2.0, size=(bn_c,)))
        m_bn = _pb_model(
            "batchnorm_rand",
            [("x", bn_sh)],
            [("y", bn_sh)],
            [
                _pb_node(
                    "BatchNormalization",
                    "bn0",
                    ["x", "sc", "bi", "mn", "vr"],
                    ["y"],
                    [_pb_attr_float("epsilon", 1e-5)],
                )
            ],
            initializers=[("sc", b_sc), ("bi", b_bi), ("mn", b_mn), ("vr", b_vr)],
            opset=bn_opset,
        )
        run_and_record(
            f"BatchNormalization {bn_desc}",
            m_bn,
            [("x", bx)],
            bn_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_constants=True,
        )

    # Conformer conv-module core: Conv1D(k=9, g=8, pads=[4,4]) -> BatchNormalization -> Sigmoid * Mul (SiLU)
    cf_c, cf_t = 8, 16
    cf_x = _canon_ne_norm(rng.uniform(-1.5, 1.5, size=(1, cf_c, cf_t)))
    cf_dw = _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(cf_c, 1, 9)))
    cf_inits = [
        ("dw_w", cf_dw),
        ("bn_s", _canon_ne_norm(rng.uniform(0.5, 1.5, size=(cf_c,)))),
        ("bn_b", _canon_ne_norm(rng.uniform(-0.3, 0.3, size=(cf_c,)))),
        ("bn_m", _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(cf_c,)))),
        ("bn_v", _canon_ne_norm(rng.uniform(0.25, 2.0, size=(cf_c,)))),
    ]
    m_cf_core = _pb_model(
        "conformer_conv_bn_silu",
        [("x", [1, cf_c, cf_t])],
        [("y", [1, cf_c, cf_t])],
        [
            _pb_node(
                "Conv",
                "dw9",
                ["x", "dw_w"],
                ["h_dw"],
                [
                    _pb_attr_ints("kernel_shape", [9]),
                    _pb_attr_ints("strides", [1]),
                    _pb_attr_ints("pads", [4, 4]),
                    _pb_attr_int("group", cf_c),
                ],
            ),
            _pb_node(
                "BatchNormalization",
                "bn0",
                ["h_dw", "bn_s", "bn_b", "bn_m", "bn_v"],
                ["h_bn"],
                [_pb_attr_float("epsilon", 1e-5)],
            ),
            _pb_node("Sigmoid", "sig0", ["h_bn"], ["h_sig"]),
            _pb_node("Mul", "silu0", ["h_bn", "h_sig"], ["y"]),
        ],
        initializers=cf_inits,
        opset=21,
    )
    run_and_record(
        f"Conformer Conv1D(k=9,g=8) -> BatchNorm -> SiLU [1,{cf_c},{cf_t}]",
        m_cf_core,
        [("x", cf_x)],
        [1, cf_c, cf_t],
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
        expect_constants=True,
    )

    # 12b. Constant Pad (opset 11+): 0 ULP bit-exact across 4D H/C/aligned-W/multi-axis, 3D T/C, and zero-pad (8 tests)
    pad_cases: List[Tuple[str, List[int], List[int], Optional[float], List[int], int]] = [
        ("4D H-pad [0,0,1,0,0,0,2,0]", [1, 4, 3, 8], [0, 0, 1, 0, 0, 0, 2, 0], None, [1, 4, 6, 8], 11),
        ("4D C-pad [0,2,0,0,0,3,0,0]", [1, 4, 2, 8], [0, 2, 0, 0, 0, 3, 0, 0], None, [1, 9, 2, 8], 21),
        ("4D aligned W-pad pW0=32 w=16 pW1=0", [1, 4, 2, 16], [0, 0, 0, 32, 0, 0, 0, 0], None, [1, 4, 2, 48], 21),
        ("4D aligned W-pad pW0=32 w=32 pW1=32", [1, 4, 2, 32], [0, 0, 0, 32, 0, 0, 0, 32], None, [1, 4, 2, 96], 21),
        ("4D multi-axis C+H+W pad cv=-1.5", [1, 4, 2, 32], [0, 1, 1, 32, 0, 2, 1, 32], -1.5, [1, 7, 4, 96], 21),
        ("3D [1,8,32] T-pad [0,0,32,0,0,32]", [1, 8, 32], [0, 0, 32, 0, 0, 32], None, [1, 8, 96], 21),
        ("3D [1,8,32] C-pad [0,2,0,0,3,0]", [1, 8, 32], [0, 2, 0, 0, 3, 0], None, [1, 13, 32], 21),
    ]
    for p_desc, p_in_sh, p_pads, p_cv, p_out_sh, p_opset in pad_cases:
        px = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=p_in_sh))
        p_ins = ["x", "pads"]
        p_inits: List[Tuple[str, np.ndarray]] = []
        if p_cv is not None:
            p_ins.append("cv")
            p_inits.append(("cv", _canon_ne_norm(np.array(p_cv, dtype="<f2"))))
        m_pad = _pb_model(
            "pad_const_rand",
            [("x", p_in_sh)],
            [("y", p_out_sh)],
            [_pb_node("Pad", "pad0", p_ins, ["y"], [_pb_attr_str("mode", "constant")])],
            initializers=p_inits,
            extra_initializers=[_pb_tensor_i64("pads", p_pads)],
            opset=p_opset,
        )
        run_and_record(
            f"Pad {p_desc}",
            m_pad,
            [("x", px)],
            p_out_sh,
            bit_exact=True,
            expect_constants=True,
        )

    # Zero-pad alias: Pad(0) -> Relu (zero-task aliasing, no constants.bin)
    pz_x = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 4, 3, 8)))
    m_pad_zero = _pb_model(
        "pad_zero_relu",
        [("x", [1, 4, 3, 8])],
        [("y", [1, 4, 3, 8])],
        [
            _pb_node("Pad", "pad0", ["x", "pads"], ["h"], [_pb_attr_str("mode", "constant")]),
            _pb_node("Relu", "r0", ["h"], ["y"]),
        ],
        extra_initializers=[_pb_tensor_i64("pads", [0, 0, 0, 0, 0, 0, 0, 0])],
        opset=21,
    )
    run_and_record(
        "Pad(0) -> Relu zero-pad alias [1,4,3,8]",
        m_pad_zero,
        [("x", pz_x)],
        [1, 4, 3, 8],
        bit_exact=True,
        expect_constants=False,
    )

    # 12c. FastConformer-TDT Architectural Compositions (4 tests)
    # 12c-1. dw_striding 2D Subsampling Mini-Block:
    #   Conv2d(3x3, s=2) -> ReLU -> DW(3x3, s=2) -> PW(1x1) -> ReLU -> Transpose([0,1,3,2]) -> Reshape -> Linear
    dw_t_in, dw_f_in, dw_ch, dw_d = 32, 16, 16, 32
    dw_t_out, dw_f_out = dw_t_in // 4, dw_f_in // 4  # 8, 4
    dw_inits = [
        ("c0_w", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(dw_ch, 1, 3, 3)))),
        ("c0_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(dw_ch,)))),
        ("dw1_w", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(dw_ch, 1, 3, 3)))),
        ("dw1_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(dw_ch,)))),
        ("pw1_w", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(dw_ch, dw_ch, 1, 1)))),
        ("pw1_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(dw_ch,)))),
        ("lin_w", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(dw_d, dw_ch * dw_f_out, 1)))),
        ("lin_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(dw_d,)))),
    ]
    m_dw_sub = _pb_model(
        "fastconformer_dw_striding_mini",
        [("mel", [1, 1, dw_t_in, dw_f_in])],
        [("y", [1, dw_d, dw_t_out])],
        [
            _pb_node(
                "Conv", "c0", ["mel", "c0_w", "c0_b"], ["h0"],
                [_pb_attr_ints("kernel_shape", [3, 3]), _pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [1, 1, 1, 1])],
            ),
            _pb_node("Relu", "r0", ["h0"], ["a0"]),
            _pb_node(
                "Conv", "dw1", ["a0", "dw1_w", "dw1_b"], ["h1"],
                [
                    _pb_attr_ints("kernel_shape", [3, 3]),
                    _pb_attr_ints("strides", [2, 2]),
                    _pb_attr_ints("pads", [1, 1, 1, 1]),
                    _pb_attr_int("group", dw_ch),
                ],
            ),
            _pb_node(
                "Conv", "pw1", ["h1", "pw1_w", "pw1_b"], ["h2"],
                [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])],
            ),
            _pb_node("Relu", "r1", ["h2"], ["a1"]),
            _pb_node("Transpose", "tr_cf", ["a1"], ["a1_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", "flat_cf", ["a1_t", "sh_flat"], ["flat"]),
            _pb_node(
                "Conv", "lin", ["flat", "lin_w", "lin_b"], ["y"],
                [_pb_attr_ints("kernel_shape", [1]), _pb_attr_ints("strides", [1])],
            ),
        ],
        initializers=dw_inits,
        extra_initializers=[_pb_tensor_i64("sh_flat", [1, dw_ch * dw_f_out, dw_t_out])],
        opset=21,
    )
    run_and_record(
        f"FastConformer dw_striding Subsampling [1,1,{dw_t_in},{dw_f_in}]->[1,{dw_d},{dw_t_out}]",
        m_dw_sub,
        [("mel", _canon_ne_norm(rng.uniform(-1.5, 1.5, size=(1, 1, dw_t_in, dw_f_in))))],
        [1, dw_d, dw_t_out],
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
    )

    # 12c-2. H-axis 0-ULP rel_shift Attention Mini-Block (H=8, T=16, d_h=16, D=128):
    #   Q,K,V -> Q_u@K^T + rel_shift(Q_v@P_pad) via Concat(8->32) -> Transpose([0,2,3,1]) ->
    #   Reshape([1,1,2T^2,32]) -> Slice(T:) -> Reshape([1,T,2T-1,32]) -> Slice(:T) ->
    #   Transpose([0,3,1,2]) -> Slice(0:8) -> Softmax -> V -> O
    rs_h, rs_t, rs_dh = 8, 16, 16
    rs_d = rs_h * rs_dh  # 128
    rs_p_pad = np.zeros((1, rs_h, rs_dh, 2 * rs_t), dtype=np.float32)
    rs_p_pad[:, :, :, 1:] = rng.uniform(-0.2, 0.2, size=(1, rs_h, rs_dh, 2 * rs_t - 1))
    rs_inits = [
        ("qkv_w", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(3 * rs_d, rs_d, 1)))),
        ("o_w", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(rs_d, rs_d, 1)))),
        ("bias_u", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(1, rs_h, 1, rs_dh)))),
        ("bias_v", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(1, rs_h, 1, rs_dh)))),
        ("p_pad", _canon_ne_norm(rs_p_pad)),
        ("attn_sc", _canon_ne_norm(np.array([rs_dh ** -0.5], dtype=np.float32))),
    ]
    rs_extra = [
        _pb_tensor_i64("sh_hd", [1, rs_h, rs_dh, rs_t]),
        _pb_tensor_i64("sh_flat", [1, 1, 2 * rs_t * rs_t, 32]),
        _pb_tensor_i64("sh_unflat", [1, rs_t, 2 * rs_t - 1, 32]),
        _pb_tensor_i64("sh_3d", [1, rs_d, rs_t]),
        _pb_tensor_i64("c0", [0]),
        _pb_tensor_i64("c1", [1]),
        _pb_tensor_i64("c_h", [rs_h]),
        _pb_tensor_i64("c_t", [rs_t]),
        _pb_tensor_i64("c_2tt", [2 * rs_t * rs_t]),
        _pb_tensor_i64("ax1", [1]),
        _pb_tensor_i64("ax2", [2]),
    ]
    rs_nodes = [
        _pb_node("Conv", "qkv", ["x", "qkv_w"], ["qkv_cat"], [_pb_attr_ints("kernel_shape", [1]), _pb_attr_ints("strides", [1])]),
        _pb_node("Split", "qkv_sp", ["qkv_cat"], ["q3", "k3", "v3"], [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)]),
        _pb_node("Reshape", "rq", ["q3", "sh_hd"], ["qh"]),
        _pb_node("Reshape", "rk", ["k3", "sh_hd"], ["kh"]),
        _pb_node("Reshape", "rv", ["v3", "sh_hd"], ["vh"]),
        _pb_node("Transpose", "trq", ["qh"], ["qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Transpose", "trv", ["vh"], ["vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Add", "qu_add", ["qt", "bias_u"], ["q_u"]),
        _pb_node("Add", "qv_add", ["qt", "bias_v"], ["q_v"]),
        _pb_node("MatMul", "mm_ac", ["q_u", "kh"], ["ac"]),
        _pb_node("MatMul", "mm_bd", ["q_v", "p_pad"], ["bd_pad"]),
        # H-axis 0-ULP rel_shift: [1,8,T,2T] -> [1,32,T,2T] -> [1,T,2T,32] -> [1,1,2T^2,32]
        # -> Slice[T:] -> [1,T,2T-1,32] -> Slice[:T] -> [1,32,T,T] -> Slice[0:8]
        _pb_node("Concat", "rs_pad_h", ["bd_pad", "bd_pad", "bd_pad", "bd_pad"], ["bd32"], [_pb_attr_int("axis", 1)]),
        _pb_node("Transpose", "rs_tr0", ["bd32"], ["bd_th"], [_pb_attr_ints("perm", [0, 2, 3, 1])]),
        _pb_node("Reshape", "rs_fl", ["bd_th", "sh_flat"], ["bd_flat"]),
        _pb_node("Slice", "rs_sl0", ["bd_flat", "c_t", "c_2tt", "ax2", "c1"], ["bd_drop"]),
        _pb_node("Reshape", "rs_uf", ["bd_drop", "sh_unflat"], ["bd_uf"]),
        _pb_node("Slice", "rs_sl1", ["bd_uf", "c0", "c_t", "ax2", "c1"], ["bd_t"]),
        _pb_node("Transpose", "rs_tr1", ["bd_t"], ["bd_32t"], [_pb_attr_ints("perm", [0, 3, 1, 2])]),
        _pb_node("Slice", "rs_sl2", ["bd_32t", "c0", "c_h", "ax1", "c1"], ["bd_sh"]),
        _pb_node("Add", "add_ac_bd", ["ac", "bd_sh"], ["scores_raw"]),
        _pb_node("Mul", "sc_scores", ["scores_raw", "attn_sc"], ["scores"]),
        _pb_node("Softmax", "sm", ["scores"], ["probs"], [_pb_attr_int("axis", -1)]),
        _pb_node("MatMul", "mm_av", ["probs", "vt"], ["avt"]),
        _pb_node("Transpose", "trav", ["avt"], ["avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "rav", ["avh", "sh_3d"], ["av3"]),
        _pb_node("Conv", "oproj", ["av3", "o_w"], ["aout"], [_pb_attr_ints("kernel_shape", [1]), _pb_attr_ints("strides", [1])]),
        _pb_node("Add", "res", ["x", "aout"], ["y"]),
    ]
    m_rel_shift = _pb_model(
        "fastconformer_rel_shift_attn",
        [("x", [1, rs_d, rs_t])],
        [("y", [1, rs_d, rs_t])],
        rs_nodes,
        initializers=rs_inits,
        extra_initializers=rs_extra,
        opset=21,
    )
    run_and_record(
        f"FastConformer H-axis rel_shift Attention (H={rs_h}, T={rs_t}, dh={rs_dh})",
        m_rel_shift,
        [("x", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, rs_d, rs_t))))],
        [1, rs_d, rs_t],
        max_abs_limit=3e-2,
        rmse_limit=1e-2,
        expect_constants=True,
    )

    # 12c-3. 2-Layer LSTM Single-Step Prediction Network (5 runtime inputs -> 5 outputs)
    lh = 32
    lstm_inits: List[Tuple[str, np.ndarray]] = []
    lstm_nodes: List[bytes] = []
    cur_in = "x_t"
    for li in range(2):
        w_ih = _canon_ne_norm(rng.uniform(-0.18, 0.18, size=(4 * lh, lh, 1, 1)))
        w_hh = _canon_ne_norm(rng.uniform(-0.18, 0.18, size=(4 * lh, lh, 1, 1)))
        b_tot = _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(4 * lh,)))
        lstm_inits.extend([(f"l{li}_wih", w_ih), (f"l{li}_whh", w_hh), (f"l{li}_b", b_tot)])
        h_in, c_in = f"h{li}", f"c{li}"
        h_out, c_out = f"h{li}_out", f"c{li}_out"
        lstm_nodes.extend([
            _pb_node("Conv", f"l{li}_ih", [cur_in, f"l{li}_wih", f"l{li}_b"], [f"l{li}_gi"], [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])]),
            _pb_node("Conv", f"l{li}_hh", [h_in, f"l{li}_whh"], [f"l{li}_gh"], [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])]),
            _pb_node("Add", f"l{li}_gadd", [f"l{li}_gi", f"l{li}_gh"], [f"l{li}_gates"]),
            _pb_node("Split", f"l{li}_sp", [f"l{li}_gates"], [f"l{li}_i_pre", f"l{li}_f_pre", f"l{li}_g_pre", f"l{li}_o_pre"], [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 4)]),
            _pb_node("Sigmoid", f"l{li}_si", [f"l{li}_i_pre"], [f"l{li}_i"]),
            _pb_node("Sigmoid", f"l{li}_sf", [f"l{li}_f_pre"], [f"l{li}_f"]),
            _pb_node("Tanh", f"l{li}_tg", [f"l{li}_g_pre"], [f"l{li}_g"]),
            _pb_node("Sigmoid", f"l{li}_so", [f"l{li}_o_pre"], [f"l{li}_o"]),
            _pb_node("Mul", f"l{li}_fc", [f"l{li}_f", c_in], [f"l{li}_fc_v"]),
            _pb_node("Mul", f"l{li}_ig", [f"l{li}_i", f"l{li}_g"], [f"l{li}_ig_v"]),
            _pb_node("Add", f"l{li}_cnew", [f"l{li}_fc_v", f"l{li}_ig_v"], [c_out]),
            _pb_node("Tanh", f"l{li}_tc", [c_out], [f"l{li}_tc_v"]),
            _pb_node("Mul", f"l{li}_hnew", [f"l{li}_o", f"l{li}_tc_v"], [h_out]),
        ])
        cur_in = h_out
    lstm_inits.extend([
        ("jp_w", _canon_ne_norm(rng.uniform(-0.18, 0.18, size=(lh, lh, 1, 1)))),
        ("jp_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(lh,)))),
    ])
    lstm_nodes.append(
        _pb_node("Conv", "joint_pred", ["h1_out", "jp_w", "jp_b"], ["pred_u"], [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])])
    )
    sh_11 = [1, lh, 1, 1]
    m_lstm = _pb_model(
        "parakeet_2layer_lstm_pred",
        [("x_t", sh_11), ("h0", sh_11), ("c0", sh_11), ("h1", sh_11), ("c1", sh_11)],
        [("pred_u", sh_11), ("h0_out", sh_11), ("c0_out", sh_11), ("h1_out", sh_11), ("c1_out", sh_11)],
        lstm_nodes,
        initializers=lstm_inits,
        opset=21,
    )
    run_and_record_multi(
        f"Parakeet 2-Layer LSTM Prediction Step (5-in/5-out, H={lh})",
        m_lstm,
        [
            ("x_t", _canon_ne_norm(rng.uniform(-1.0, 1.0, size=sh_11))),
            ("h0", _canon_ne_norm(rng.uniform(-0.5, 0.5, size=sh_11))),
            ("c0", _canon_ne_norm(rng.uniform(-0.5, 0.5, size=sh_11))),
            ("h1", _canon_ne_norm(rng.uniform(-0.5, 0.5, size=sh_11))),
            ("c1", _canon_ne_norm(rng.uniform(-0.5, 0.5, size=sh_11))),
        ],
        [sh_11] * 5,
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
    )

    # 12c-4. TDT Joint Network: ReLU(enc_t + pred_u) -> Linear(H -> V+1+D)
    jv = 64
    j_inits = [
        ("jh_w", _canon_ne_norm(rng.uniform(-0.18, 0.18, size=(jv, lh, 1, 1)))),
        ("jh_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(jv,)))),
    ]
    m_joint = _pb_model(
        "parakeet_tdt_joint",
        [("enc_t", sh_11), ("pred_u", sh_11)],
        [("logits", [1, jv, 1, 1])],
        [
            _pb_node("Add", "j_add", ["enc_t", "pred_u"], ["j_sum"]),
            _pb_node("Relu", "j_relu", ["j_sum"], ["j_act"]),
            _pb_node("Conv", "j_lin", ["j_act", "jh_w", "jh_b"], ["logits"], [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])]),
        ],
        initializers=j_inits,
        opset=21,
    )
    run_and_record(
        f"Parakeet TDT Joint Network ReLU(enc_t+pred_u)->Linear [1,{lh},1,1]->[1,{jv},1,1]",
        m_joint,
        [
            ("enc_t", _canon_ne_norm(rng.uniform(-1.5, 1.5, size=sh_11))),
            ("pred_u", _canon_ne_norm(rng.uniform(-1.5, 1.5, size=sh_11))),
        ],
        [1, jv, 1, 1],
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
    )

    # ------------------------------------------------------------------
    # 13. Raw ONNX Lifting, Extended Ops, Constant/Shape Folding &
    #     Selective Channels-First Lifting (M17B)
    # ------------------------------------------------------------------
    # 13a. Constant (FP16, INT64, FLOAT32->Cast->FP16), Identity (runtime, const, INT64, F32),
    #      and extended Cast (F32->FP16, FP16->FP16 runtime/static, INT64->INT64) (1 test)
    cci_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 2, 4, 8)))
    cci_f32_scale = rng.uniform(0.25, 1.5, size=(1, 1, 1, 8)).astype("<f4")
    cci_f16_bias = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(1, 1, 1, 8)))
    m_cci = _pb_model(
        "m17b_const_cast_identity",
        [("x", [1, 2, 4, 8])],
        [("y", [1, 8, 8])],
        [
            _pb_const_tensor_node("c_f32", "f32_c", _pb_tensor_f32("", np.array([1.25], dtype="<f4"))),
            _pb_const_tensor_node("c_f16", "f16_c", _pb_tensor_fp16("", cci_f16_bias)),
            _pb_const_tensor_node("c_sh", "sh_i64", _pb_tensor_i64("", [1, 8, 8])),
            _pb_node("Identity", "id_x", ["x"], ["x_id"]),
            _pb_cast_node("cast_x", "x_id", "x_c", ONNX_FLOAT16),
            _pb_node("Identity", "id_f32", ["f32_c"], ["f32_c_id"]),
            _pb_cast_node("cast_f32c", "f32_c_id", "f16_gain", ONNX_FLOAT16),
            _pb_cast_node("cast_f32init", "f32_scale", "f16_scale", ONNX_FLOAT16),
            _pb_node("Identity", "id_f16c", ["f16_c"], ["f16_c_id"]),
            _pb_cast_node("cast_f16c", "f16_c_id", "f16_bias", ONNX_FLOAT16),
            _pb_node("Mul", "mul1", ["x_c", "f16_scale"], ["h1"]),
            _pb_node("Add", "add1", ["h1", "f16_bias"], ["h2"]),
            _pb_node("Mul", "mul2", ["h2", "f16_gain"], ["h3"]),
            _pb_node("Identity", "id_sh", ["sh_i64"], ["sh_id"]),
            _pb_cast_node("cast_sh", "sh_id", "sh_c", ONNX_INT64),
            _pb_node("Reshape", "rsh", ["h3", "sh_c"], ["y"]),
        ],
        extra_initializers=[_pb_tensor_f32("f32_scale", cci_f32_scale)],
        opset=20,
    )
    run_and_record(
        "M17B Constant/Identity/Cast (FP16/F32->FP16/INT64) [1,2,4,8]->[1,8,8]",
        m_cci,
        [("x", cci_x)],
        [1, 8, 8],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        validate_hwx=True,
    )

    # 13b. Shape (incl. opset 15 start/end) + static INT64 shape-graph ops
    #      (Gather, Slice, Unsqueeze, Squeeze, Concat, Reshape, Add, Sub, Mul, Div, Expand)
    #      driving runtime Reshape, Expand, and Slice (1 test)
    sg_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 4, 2, 8)))
    sg_cls = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 1, 8)))
    m_shape_graph = _pb_model(
        "m17b_shape_int64_graph",
        [("x", [1, 4, 2, 8]), ("cls", [1, 1, 8])],
        [("y", [1, 6, 8])],
        [
            _pb_node("Shape", "sh_all", ["x"], ["s_full"]),
            _pb_node("Shape", "sh_mid", ["x"], ["s_mid"], [_pb_attr_int("start", 1), _pb_attr_int("end", 3)]),
            _pb_node("Gather", "g_b", ["s_full", "c0"], ["dim_b"], [_pb_attr_int("axis", 0)]),
            _pb_node("Gather", "g_c", ["s_mid", "c0"], ["dim_c"], [_pb_attr_int("axis", 0)]),
            _pb_node("Gather", "g_h", ["s_mid", "c1"], ["dim_h"], [_pb_attr_int("axis", 0)]),
            _pb_node("Mul", "mul_ch", ["dim_c", "dim_h"], ["ch_prod"]),        # 4 * 2 = 8
            _pb_node("Add", "add_ch", ["ch_prod", "c2"], ["ch_p2"]),           # 10
            _pb_node("Sub", "sub_ch", ["ch_p2", "c2"], ["ch_back"]),           # 8
            _pb_node("Div", "div_ch", ["ch_back", "c1"], ["ch_final"]),        # 8
            _pb_node("Sub", "sub_sl", ["ch_final", "c2"], ["sl_end_s"]),       # 6
            _pb_node("Unsqueeze", "unsq_b", ["dim_b", "ax0"], ["b_1d"]),       # [1]
            _pb_node("Expand", "exp_b", ["b_1d", "two_arr"], ["b_2d"]),        # [1, 1]
            _pb_node("Slice", "sl_b", ["b_2d", "zero_arr", "one_arr"], ["b_sl"]),  # [1]
            _pb_node("Unsqueeze", "unsq_ch", ["ch_final", "ax0"], ["ch_1d"]),  # [8]
            _pb_node("Reshape", "rsh_ch", ["ch_1d", "sh_1_1"], ["ch_2d"]),     # [[8]]
            _pb_node("Squeeze", "sq_ch", ["ch_2d", "ax0"], ["ch_1d_ok"]),      # [8]
            _pb_node("Slice", "sl_w", ["s_full", "three_arr", "four_arr"], ["w_1d"]),  # [8]
            _pb_node("Concat", "cat_sh", ["b_sl", "ch_1d_ok", "w_1d"], ["target_sh"], [_pb_attr_int("axis", 0)]),
            _pb_node("Unsqueeze", "unsq_end", ["sl_end_s", "ax0"], ["sl_end"]),  # [6]
            # Drive runtime Reshape, Expand, and Slice from computed INT64 tensors:
            _pb_node("Reshape", "rsh_x", ["x", "target_sh"], ["x3"]),
            _pb_node("Expand", "exp_cls", ["cls", "target_sh"], ["cls_exp"]),
            _pb_node("Add", "add_xc", ["x3", "cls_exp"], ["xc"]),
            _pb_node("Slice", "sl_out", ["xc", "zero_arr", "sl_end", "one_arr", "one_arr"], ["y"]),
        ],
        extra_initializers=[
            _pb_tensor_i64("c0", [0], dims=[]),
            _pb_tensor_i64("c1", [1], dims=[]),
            _pb_tensor_i64("c2", [2], dims=[]),
            _pb_tensor_i64("ax0", [0]),
            _pb_tensor_i64("zero_arr", [0]),
            _pb_tensor_i64("one_arr", [1]),
            _pb_tensor_i64("two_arr", [2]),
            _pb_tensor_i64("three_arr", [3]),
            _pb_tensor_i64("four_arr", [4]),
            _pb_tensor_i64("sh_1_1", [1, 1]),
        ],
        opset=20,
    )
    run_and_record(
        "M17B Shape(start/end) + static INT64 graph -> Reshape/Expand/Slice [1,4,2,8]->[1,6,8]",
        m_shape_graph,
        [("x", sg_x), ("cls", sg_cls)],
        [1, 6, 8],
        max_ulp_limit=1,
        validate_hwx=True,
    )

    # 13c. ConstantOfShape: explicit FP16/FLOAT32/INT64 values AND omitted default FLOAT32 0.0f (2 tests)
    cos_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 4, 8)))
    m_cos_explicit = _pb_model(
        "m17b_cos_explicit",
        [("x", [1, 4, 8])],
        [("y", [1, 4, 8])],
        [
            _pb_node("Shape", "sh_x", ["x"], ["x_sh"]),
            _pb_node(
                "ConstantOfShape",
                "cos_i64",
                ["one_arr"],
                ["i64_one"],
                [_pb_attr_tensor("value", _pb_tensor_i64("", [1]))],
            ),
            _pb_node("Mul", "sh_mul", ["x_sh", "i64_one"], ["sh_ok"]),
            _pb_node(
                "ConstantOfShape",
                "cos_f16",
                ["sh_ok"],
                ["c_add"],
                [_pb_attr_tensor("value", _pb_tensor_fp16("", np.array([0.25], dtype="<f2")))],
            ),
            _pb_node(
                "ConstantOfShape",
                "cos_f32",
                ["sh_ok"],
                ["c_mul_f32"],
                [_pb_attr_tensor("value", _pb_tensor_f32("", np.array([0.5], dtype="<f4")))],
            ),
            _pb_cast_node("cast_f32", "c_mul_f32", "c_mul", ONNX_FLOAT16),
            _pb_node("Mul", "m0", ["x", "c_mul"], ["h0"]),
            _pb_node("Add", "a0", ["h0", "c_add"], ["y"]),
        ],
        extra_initializers=[_pb_tensor_i64("one_arr", [1])],
        opset=20,
    )
    run_and_record(
        "M17B ConstantOfShape explicit INT64/FP16/F32->FP16 [1,4,8]",
        m_cos_explicit,
        [("x", cos_x)],
        [1, 4, 8],
        max_ulp_limit=1,
        validate_hwx=True,
    )

    m_cos_default = _pb_model(
        "m17b_cos_default_f32_zero",
        [("x", [1, 4, 8])],
        [("y", [1, 4, 8])],
        [
            _pb_node("Shape", "sh_x", ["x"], ["x_sh"]),
            _pb_node("ConstantOfShape", "cos_def", ["x_sh"], ["zeros_f32"]),
            _pb_cast_node("cast_z", "zeros_f32", "zeros_f16", ONNX_FLOAT16),
            _pb_node("Add", "a0", ["x", "zeros_f16"], ["y"]),
        ],
        opset=20,
    )
    run_and_record(
        "M17B ConstantOfShape omitted value (default F32 0.0f->FP16) [1,4,8]",
        m_cos_default,
        [("x", cos_x)],
        [1, 4, 8],
        bit_exact=True,
        validate_hwx=True,
    )

    # 13d. Compile-time FP16 constant folding feeding runtime ops (1 test)
    cf_x17 = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(1, 8, 16)))
    cf_w_raw = _canon_ne_norm(rng.uniform(-0.3, 0.3, size=(32, 16)))
    cf_b_seed = _canon_ne_norm(rng.uniform(-0.4, 0.4, size=(1, 1, 32)))
    m_cfold = _pb_model(
        "m17b_fp16_const_fold",
        [("x", [1, 8, 16])],
        [("y", [1, 8, 32])],
        [
            _pb_const_tensor_node("c_64", "f16_64", _pb_tensor_fp16("", np.array([[64.0]], dtype="<f2"))),
            _pb_const_tensor_node("c_1", "f16_1", _pb_tensor_fp16("", np.array([[1.0]], dtype="<f2"))),
            _pb_node("Transpose", "tr_w", ["w_raw"], ["w_t"], [_pb_attr_ints("perm", [1, 0])]),
            _pb_node("Sqrt", "sqrt_64", ["f16_64"], ["s8"]),
            _pb_node("Div", "inv_s8", ["f16_1", "s8"], ["scale"]),
            _pb_node("Expand", "exp_b", ["b_seed", "exp_sh"], ["b_exp"]),
            _pb_node("Neg", "neg_b", ["b_exp"], ["b_neg"]),
            _pb_node("Relu", "relu_b", ["b_neg"], ["b_folded"]),
            _pb_node("MatMul", "mm", ["x", "w_t"], ["h1"]),
            _pb_node("Mul", "mul_s", ["h1", "scale"], ["h2"]),
            _pb_node("Add", "add_b", ["h2", "b_folded"], ["y"]),
        ],
        initializers=[("w_raw", cf_w_raw), ("b_seed", cf_b_seed)],
        extra_initializers=[_pb_tensor_i64("exp_sh", [1, 8, 32])],
        opset=20,
    )
    run_and_record(
        "M17B FP16 constant folding (Transpose/Sqrt/Div/Expand/Neg/Relu) -> MatMul+Mul+Add",
        m_cfold,
        [("x", cf_x17)],
        [1, 8, 32],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        validate_hwx=True,
    )

    # 13e. Erf (4D/3D/2D + standard Erf-GELU) and Pow across all 6 supported exponents (10 tests)
    for erf_desc, erf_sh in [
        ("4D [1,4,2,8]", [1, 4, 2, 8]),
        ("3D [1,4,8]", [1, 4, 8]),
        ("2D [4,8]", [4, 8]),
    ]:
        ex = _canon_ne_norm(rng.uniform(-3.0, 3.0, size=erf_sh))
        m_erf = _pb_model(
            "m17b_erf",
            [("x", erf_sh)],
            [("y", erf_sh)],
            [_pb_node("Erf", "erf0", ["x"], ["y"])],
            opset=20,
        )
        run_and_record(
            f"M17B Erf {erf_desc}",
            m_erf,
            [("x", ex)],
            erf_sh,
            # ORT aarch64 CPU Erf uses a fast polynomial approximation (~2e-3)
            # on top of Vane's 33-point FP16 LUT (~2e-3), reaching ~0.0039 max_abs
            # / ~0.0014 rmse on ubuntu-24.04-arm vs ~0.0020 / ~0.0008 on x86_64.
            max_abs_limit=6e-3,
            rmse_limit=2.5e-3,
            validate_hwx=True,
        )

    gelu_x = _canon_ne_norm(rng.uniform(-3.0, 3.0, size=(1, 16, 32)))
    m_erf_gelu = _pb_model(
        "m17b_erf_gelu",
        [("x", [1, 16, 32])],
        [("y", [1, 16, 32])],
        [
            _pb_const_tensor_node("c_two", "f16_two", _pb_tensor_fp16("", np.array([[2.0]], dtype="<f2"))),
            _pb_const_tensor_node("c_one", "f16_one", _pb_tensor_fp16("", np.array([[1.0]], dtype="<f2"))),
            _pb_const_tensor_node("c_half", "f16_half", _pb_tensor_fp16("", np.array([[0.5]], dtype="<f2"))),
            _pb_node("Sqrt", "sqrt_two", ["f16_two"], ["s_two"]),
            _pb_node("Div", "g_div", ["x", "s_two"], ["g_in"]),
            _pb_node("Erf", "g_erf", ["g_in"], ["e_out"]),
            _pb_node("Add", "g_add1", ["e_out", "f16_one"], ["ep1"]),
            _pb_node("Mul", "g_m1", ["x", "ep1"], ["xep1"]),
            _pb_node("Mul", "g_m2", ["xep1", "f16_half"], ["y"]),
        ],
        opset=20,
    )
    run_and_record(
        "M17B Erf-GELU 0.5*x*(1+Erf(x/sqrt(2))) [1,16,32]",
        m_erf_gelu,
        [("x", gelu_x)],
        [1, 16, 32],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        validate_hwx=True,
    )

    pow_specs = [
        ("exp=2", 2.0, [1, 4, 8], (-2.0, 2.0), False, False, 1e-2, 3e-3),
        ("exp=1 (alias+Relu)", 1.0, [1, 4, 2, 8], (-3.0, 3.0), True, True, None, None),
        ("exp=0.5", 0.5, [1, 4, 8], (0.25, 4.0), False, False, 1e-2, 3e-3),
        ("exp=-0.5", -0.5, [1, 4, 8], (0.25, 4.0), False, False, 1e-2, 3e-3),
        ("exp=-1", -1.0, [4, 8], (0.25, 4.0), False, False, 2e-2, 5e-3),
        ("exp=3", 3.0, [1, 4, 8], (-2.0, 2.0), False, False, 3e-2, 1e-2),
    ]
    for p_desc, p_exp, p_sh, (p_lo, p_hi), p_add_relu, p_exact, p_abs, p_rmse in pow_specs:
        px = _canon_ne_norm(rng.uniform(p_lo, p_hi, size=p_sh))
        p_nodes = (
            [_pb_node("Pow", "pow0", ["x", "e"], ["h0"]), _pb_node("Relu", "r0", ["h0"], ["y"])]
            if p_add_relu
            else [_pb_node("Pow", "pow0", ["x", "e"], ["y"])]
        )
        m_pow = _pb_model(
            "m17b_pow",
            [("x", p_sh)],
            [("y", p_sh)],
            p_nodes,
            initializers=[("e", _canon_ne_norm(np.array(p_exp, dtype="<f2")))],
            opset=20,
        )
        run_and_record(
            f"M17B Pow {p_desc} {p_sh}",
            m_pow,
            [("x", px)],
            p_sh,
            bit_exact=p_exact,
            max_abs_limit=p_abs,
            rmse_limit=p_rmse,
            validate_hwx=True,
        )

    # 13f. Runtime FP16 Expand (no-op, 3D CLS/broadcast, 4D multi-axis) (3 tests)
    exp0_x = _canon_ne_norm(rng.uniform(-3.0, 3.0, size=(1, 4, 8)))
    m_exp0 = _pb_model(
        "m17b_expand_noop",
        [("x", [1, 4, 8])],
        [("y", [1, 4, 8])],
        [
            _pb_node("Expand", "exp0", ["x", "sh"], ["h"]),
            _pb_node("Relu", "r0", ["h"], ["y"]),
        ],
        extra_initializers=[_pb_tensor_i64("sh", [1, 4, 8])],
        opset=20,
    )
    run_and_record(
        "M17B Expand no-op -> Relu [1,4,8]",
        m_exp0,
        [("x", exp0_x)],
        [1, 4, 8],
        bit_exact=True,
        validate_hwx=True,
    )

    for e_desc, e_in_sh, e_out_sh in [
        ("3D [1,1,32]->[1,16,32]", [1, 1, 32], [1, 16, 32]),
        ("4D [1,1,1,8]->[1,2,3,8]", [1, 1, 1, 8], [1, 2, 3, 8]),
    ]:
        ex = _canon_ne_norm(rng.uniform(-3.0, 3.0, size=e_in_sh))
        m_exp = _pb_model(
            "m17b_expand_rt",
            [("x", e_in_sh)],
            [("y", e_out_sh)],
            [_pb_node("Expand", "exp0", ["x", "sh"], ["y"])],
            extra_initializers=[_pb_tensor_i64("sh", e_out_sh)],
            opset=20,
        )
        run_and_record(
            f"M17B Runtime FP16 Expand {e_desc}",
            m_exp,
            [("x", ex)],
            e_out_sh,
            bit_exact=True,
            validate_hwx=True,
        )

    # 13g. Activation Gather (CLS extraction, neg index/axis, 1D indices) & disjointness from palettized Gather (5 tests)
    gather_cases = [
        ("CLS axis=1 idx=0 [1,16,32]->[1,32]", [1, 16, 32], [1, 32], 1, [0], []),
        ("4D neg axis=-2 idx=-1 [1,2,4,8]->[1,2,8]", [1, 2, 4, 8], [1, 2, 8], -2, [-1], []),
        ("1D contiguous [1,2,3] [1,6,8]->[1,3,8]", [1, 6, 8], [1, 3, 8], 1, [1, 2, 3], [3]),
        ("1D non-contiguous [4,0,-1] [1,6,8]->[1,3,8]", [1, 6, 8], [1, 3, 8], 1, [4, 0, -1], [3]),
    ]
    for g_desc, g_in_sh, g_out_sh, g_ax, g_idx, g_idx_dims in gather_cases:
        gx = _canon_ne_norm(rng.uniform(-3.0, 3.0, size=g_in_sh))
        m_gact = _pb_model(
            "m17b_gather_act",
            [("x", g_in_sh)],
            [("y", g_out_sh)],
            [_pb_node("Gather", "g0", ["x", "idx"], ["y"], [_pb_attr_int("axis", g_ax)])],
            extra_initializers=[_pb_tensor_i64("idx", g_idx, dims=g_idx_dims)],
            opset=20,
        )
        run_and_record(
            f"M17B Activation Gather {g_desc}",
            m_gact,
            [("x", gx)],
            g_out_sh,
            bit_exact=True,
            validate_hwx=True,
        )

    # Disjointness: palettized pal4 weight Gather (Conv 1x1) + activation Gather (CLS) in the same graph
    pal_w_raw = rng.uniform(-0.3, 0.3, size=(16, 16, 1, 1)).astype(np.float32)
    pal_cb, pal_idx_u8 = _palettize_k(pal_w_raw, 16)
    pal_x = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 16, 1, 32)))
    m_pal_act_gather = _pb_model(
        "m17b_pal_and_act_gather",
        [("x", [1, 16, 1, 32])],
        [("y", [1, 16])],
        [
            _pb_cast_i64_node("cast_idx", "w_idx_u4", "w_idx_i64"),
            _pb_gather_node("pal_gather", "w_cb", "w_idx_i64", "w_fp16", axis=0),
            _pb_node(
                "Conv",
                "c0",
                ["x", "w_fp16"],
                ["h4d"],
                [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])],
            ),
            _pb_node("Reshape", "rsh3", ["h4d", "sh3"], ["h3d"]),
            _pb_node("Transpose", "tr3", ["h3d"], ["tok"], [_pb_attr_ints("perm", [0, 2, 1])]),
            _pb_node("Gather", "act_gather_cls", ["tok", "cls_idx"], ["y"], [_pb_attr_int("axis", 1)]),
        ],
        initializers=[("w_cb", pal_cb)],
        extra_initializers=[
            _pb_tensor_quant_raw("w_idx_u4", ONNX_UINT4, [16, 16, 1, 1], _pack_4bit_nibbles(pal_idx_u8)),
            _pb_tensor_i64("sh3", [1, 16, 32]),
            _pb_tensor_i64("cls_idx", [0], dims=[]),
        ],
        opset=21,
    )
    run_and_record(
        "M17B Palettized Gather (pal4 Conv) + Activation Gather (CLS) disjointness",
        m_pal_act_gather,
        [("x", pal_x)],
        [1, 16],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        validate_hwx=True,
    )

    # 13h. Patchify 2D Conv: 4x4 s=4, 8x8 s=8, 16x16 s=16 with & without bias (6 tests)
    patchify_specs = [
        ("4x4 s=4 +bias", 4, [1, 3, 16, 16], [16, 3, 4, 4], True, [1, 16, 4, 4]),
        ("4x4 s=4 nobias", 4, [1, 3, 16, 16], [16, 3, 4, 4], False, [1, 16, 4, 4]),
        ("8x8 s=8 +bias", 8, [1, 3, 16, 16], [16, 3, 8, 8], True, [1, 16, 2, 2]),
        ("8x8 s=8 nobias", 8, [1, 3, 16, 16], [16, 3, 8, 8], False, [1, 16, 2, 2]),
        ("16x16 s=16 +bias", 16, [1, 3, 32, 32], [16, 3, 16, 16], True, [1, 16, 2, 2]),
        ("16x16 s=16 nobias", 16, [1, 3, 32, 32], [16, 3, 16, 16], False, [1, 16, 2, 2]),
    ]
    for pt_desc, pt_k, pt_xsh, pt_wsh, pt_bias, pt_ysh in patchify_specs:
        pt_x = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=pt_xsh))
        pt_w = _canon_ne_norm(rng.uniform(-0.15, 0.15, size=pt_wsh))
        pt_inits: List[Tuple[str, np.ndarray]] = [("w", pt_w)]
        pt_ins = ["x", "w"]
        if pt_bias:
            pt_inits.append(("b", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(pt_wsh[0],)))))
            pt_ins.append("b")
        m_patch = _pb_model(
            f"m17b_patchify_{pt_k}",
            [("x", pt_xsh)],
            [("y", pt_ysh)],
            [
                _pb_node(
                    "Conv",
                    "patch_c",
                    pt_ins,
                    ["y"],
                    [
                        _pb_attr_ints("kernel_shape", [pt_k, pt_k]),
                        _pb_attr_ints("strides", [pt_k, pt_k]),
                        _pb_attr_ints("pads", [0, 0, 0, 0]),
                    ],
                )
            ],
            initializers=pt_inits,
            opset=20,
        )
        run_and_record(
            f"M17B Patchify 2D Conv {pt_desc} {pt_xsh}->{pt_ysh}",
            m_patch,
            [("x", pt_x)],
            pt_ysh,
            max_abs_limit=3e-2,
            rmse_limit=1e-2,
            validate_hwx=True,
        )

    # 13i. Chunked 3D transpose (M>128, e.g. 197), non-32-aligned W flatten,
    #      and arbitrary-rank Unsqueeze/Squeeze/Split (4 tests)
    for tr_desc, tr_in_sh, tr_out_sh in [
        ("M=197 [1,197,64]->[1,64,197]", [1, 197, 64], [1, 64, 197]),
        ("M=192,K=197 [1,192,197]->[1,197,192]", [1, 192, 197], [1, 197, 192]),
    ]:
        tx = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=tr_in_sh))
        m_tr3 = _pb_model(
            "m17b_chunk_tr3d",
            [("x", tr_in_sh)],
            [("y", tr_out_sh)],
            [_pb_node("Transpose", "tr0", ["x"], ["y"], [_pb_attr_ints("perm", [0, 2, 1])])],
            opset=20,
        )
        run_and_record(
            f"M17B Chunked 3D Transpose {tr_desc}",
            m_tr3,
            [("x", tx)],
            tr_out_sh,
            bit_exact=True,
            validate_hwx=True,
        )

    flat_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 32, 14, 14)))
    m_flat_tr = _pb_model(
        "m17b_non32_flatten_tr",
        [("x", [1, 32, 14, 14])],
        [("y", [1, 196, 32])],
        [
            _pb_node("Reshape", "rsh", ["x", "sh3"], ["h3"]),
            _pb_node("Transpose", "tr", ["h3"], ["y"], [_pb_attr_ints("perm", [0, 2, 1])]),
        ],
        extra_initializers=[_pb_tensor_i64("sh3", [1, 32, 196])],
        opset=20,
    )
    run_and_record(
        "M17B Non-32-aligned W flatten [1,32,14,14]->[1,32,196]->[1,196,32]",
        m_flat_tr,
        [("x", flat_x)],
        [1, 196, 32],
        bit_exact=True,
        validate_hwx=True,
    )

    # Arbitrary-rank 5D Unsqueeze -> Squeeze -> Split
    ar_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 6, 4, 8)))
    m_ar5 = _pb_model(
        "m17b_arb_rank_unsq_sq_split",
        [("x", [1, 6, 4, 8])],
        [("y0", [1, 3, 4, 8]), ("y1", [1, 3, 4, 8])],
        [
            _pb_node("Unsqueeze", "unsq5", ["x", "ax0"], ["x5"]),
            _pb_node("Squeeze", "sq4", ["x5", "ax0"], ["x4"]),
            _pb_node("Split", "sp4", ["x4"], ["y0", "y1"], [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 2)]),
        ],
        extra_initializers=[_pb_tensor_i64("ax0", [0])],
        opset=20,
    )
    run_and_record_multi(
        "M17B Arbitrary-rank 5D Unsqueeze -> Squeeze -> Split [1,6,4,8]->2x[1,3,4,8]",
        m_ar5,
        [("x", ar_x)],
        [[1, 3, 4, 8], [1, 3, 4, 8]],
        bit_exact=True,
        validate_hwx=True,
    )

    # 13j. 5D QKV unpack view-chain collapsing (Gather + 5D Identity, and Split+Squeeze) (2 tests)
    qkv5_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 16, 576)))
    m_qkv5_gather = _pb_model(
        "m17b_qkv5_gather",
        [("x", [1, 16, 576])],
        [("q", [1, 3, 16, 64]), ("k", [1, 3, 16, 64]), ("v", [1, 3, 16, 64])],
        [
            _pb_node("Reshape", "r5", ["x", "sh5"], ["h5"]),
            _pb_node("Transpose", "t5", ["h5"], ["p5"], [_pb_attr_ints("perm", [2, 0, 3, 1, 4])]),
            _pb_node("Identity", "id5", ["p5"], ["p5_id"]),
            _pb_node("Gather", "gq", ["p5_id", "i0"], ["q"], [_pb_attr_int("axis", 0)]),
            _pb_node("Gather", "gk", ["p5_id", "i1"], ["k"], [_pb_attr_int("axis", 0)]),
            _pb_node("Gather", "gv", ["p5_id", "i2"], ["v"], [_pb_attr_int("axis", 0)]),
        ],
        extra_initializers=[
            _pb_tensor_i64("sh5", [1, 16, 3, 3, 64]),
            _pb_tensor_i64("i0", [0], dims=[]),
            _pb_tensor_i64("i1", [1], dims=[]),
            _pb_tensor_i64("i2", [2], dims=[]),
        ],
        opset=20,
    )
    run_and_record_multi(
        "M17B 5D QKV unpack Reshape->Transpose->Identity->3xGather [1,16,576]->3x[1,3,16,64]",
        m_qkv5_gather,
        [("x", qkv5_x)],
        [[1, 3, 16, 64], [1, 3, 16, 64], [1, 3, 16, 64]],
        bit_exact=True,
        validate_hwx=True,
    )

    m_qkv5_split = _pb_model(
        "m17b_qkv5_split_squeeze",
        [("x", [1, 16, 576])],
        [("q", [1, 3, 16, 64]), ("k", [1, 3, 16, 64]), ("v", [1, 3, 16, 64])],
        [
            _pb_node("Reshape", "r5", ["x", "sh5"], ["h5"]),
            _pb_node("Transpose", "t5", ["h5"], ["p5"], [_pb_attr_ints("perm", [2, 0, 3, 1, 4])]),
            _pb_node("Split", "sp5", ["p5"], ["q5", "k5", "v5"], [_pb_attr_int("axis", 0), _pb_attr_int("num_outputs", 3)]),
            _pb_node("Squeeze", "sq_q", ["q5", "ax0"], ["q"]),
            _pb_node("Squeeze", "sq_k", ["k5", "ax0"], ["k"]),
            _pb_node("Squeeze", "sq_v", ["v5", "ax0"], ["v"]),
        ],
        extra_initializers=[
            _pb_tensor_i64("sh5", [1, 16, 3, 3, 64]),
            _pb_tensor_i64("ax0", [0]),
        ],
        opset=20,
    )
    run_and_record_multi(
        "M17B 5D QKV unpack Reshape->Transpose->Split->3xSqueeze [1,16,576]->3x[1,3,16,64]",
        m_qkv5_split,
        [("x", qkv5_x)],
        [[1, 3, 16, 64], [1, 3, 16, 64], [1, 3, 16, 64]],
        bit_exact=True,
        validate_hwx=True,
    )

    # 13k. Selective 0-ULP channels-first lifting: large MatMul, Erf-GELU MLP, and raw tokens-first 1-block ViT (3 tests)
    # 13k-1. Large static-weight MatMul([1, 140, 64], const [64, 160]) -> lifted to 1x1 Conv (ne_matmul=0, conv>=1)
    lm_x = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(1, 140, 64)))
    lm_w = _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(64, 160)))
    m_lift_mm = _pb_model(
        "m17b_lift_matmul_large",
        [("x", [1, 140, 64])],
        [("y", [1, 140, 160])],
        [_pb_node("MatMul", "mm_large", ["x", "w"], ["y"])],
        initializers=[("w", lm_w)],
        opset=20,
    )
    run_and_record(
        "M17B Selective Lift MatMul [1,140,64]@[64,160] (S>128, F>128)",
        m_lift_mm,
        [("x", lm_x)],
        [1, 140, 160],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_constants=False,
        check_tasks=_assert_lifted_conv_only,
    )

    # 13k-2. Tokens-first MLP with Erf-GELU: MatMul+Add -> Erf-GELU -> MatMul+Add (ne_matmul=0, conv>=2)
    mlp_s, mlp_d, mlp_f = 140, 64, 160
    mlp_x = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(1, mlp_s, mlp_d)))
    m_lift_mlp = _pb_model(
        "m17b_lift_mlp_erf_gelu",
        [("x", [1, mlp_s, mlp_d])],
        [("y", [1, mlp_s, mlp_d])],
        [
            _pb_node("MatMul", "mm_fc1", ["x", "w1"], ["fc1_mm"]),
            _pb_node("Add", "add_b1", ["fc1_mm", "b1"], ["fc1"]),
            _pb_const_tensor_node("c_two", "f16_two", _pb_tensor_fp16("", np.array([[2.0]], dtype="<f2"))),
            _pb_const_tensor_node("c_one", "f16_one", _pb_tensor_fp16("", np.array([[1.0]], dtype="<f2"))),
            _pb_const_tensor_node("c_half", "f16_half", _pb_tensor_fp16("", np.array([[0.5]], dtype="<f2"))),
            _pb_node("Sqrt", "sqrt_two", ["f16_two"], ["s_two"]),
            _pb_node("Div", "g_div", ["fc1", "s_two"], ["g_in"]),
            _pb_node("Erf", "g_erf", ["g_in"], ["g_e"]),
            _pb_node("Add", "g_add1", ["g_e", "f16_one"], ["g_p1"]),
            _pb_node("Mul", "g_m1", ["fc1", "g_p1"], ["g_xp1"]),
            _pb_node("Mul", "g_m2", ["g_xp1", "f16_half"], ["mlp_act"]),
            _pb_node("MatMul", "mm_fc2", ["mlp_act", "w2"], ["fc2_mm"]),
            _pb_node("Add", "add_b2", ["fc2_mm", "b2"], ["y"]),
        ],
        initializers=[
            ("w1", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(mlp_d, mlp_f)))),
            ("b1", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(mlp_f,)))),
            ("w2", _canon_ne_norm(rng.uniform(-0.15, 0.15, size=(mlp_f, mlp_d)))),
            ("b2", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(mlp_d,)))),
        ],
        opset=20,
    )

    def _assert_lifted_mlp(t: Dict[str, int]) -> None:
        assert t.get("ne_matmul", 0) == 0 and t.get("conv", 0) >= 2, (
            f"expected lifted MLP (ne_matmul=0, conv>=2), got {t}"
        )

    run_and_record(
        f"M17B Selective Lift MLP MatMul+Add->Erf-GELU->MatMul+Add [1,{mlp_s},{mlp_d}]->{mlp_f}->{mlp_d}",
        m_lift_mlp,
        [("x", mlp_x)],
        [1, mlp_s, mlp_d],
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
        check_tasks=_assert_lifted_mlp,
    )

    # 13k-3. Full raw tokens-first 1-block ViT [1, 3, 64, 64] -> [1, 16]:
    #   Conv 8x8 s=8 -> [1, 64, 8, 8] -> Shape-driven flatten [1, 64, 64] -> Transpose [1, 64, 64] ->
    #   CLS Expand+Concat [1, 65, 64] -> F32->FP16 pos_embed -> LN1 -> QKV MatMul(Transpose(W))+Add ->
    #   5D QKV unpack -> dynamic scaled dot-product attn -> Proj+res -> LN2 -> FC1+Erf-GELU+FC2+res ->
    #   Final LN -> CLS Gather(axis=1,idx=0) -> Gemm head.
    vt_d, vt_h, vt_dh, vt_tok, vt_mlp, vt_cls = 64, 2, 32, 65, 128, 16
    vt_x = _canon_ne_norm(rng.uniform(-0.8, 0.8, size=(1, 3, 64, 64)))
    vt_pos_f32 = rng.uniform(-0.1, 0.1, size=(1, vt_tok, vt_d)).astype("<f4")
    vt_inits = [
        ("w_patch", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(vt_d, 3, 8, 8)))),
        ("b_patch", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(vt_d,)))),
        ("cls_tok", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(1, 1, vt_d)))),
        ("ln1_g", _canon_ne_norm(rng.uniform(0.8, 1.2, size=(vt_d,)))),
        ("ln1_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(vt_d,)))),
        ("w_qkv_raw", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(3 * vt_d, vt_d)))),
        ("b_qkv", _canon_ne_norm(rng.uniform(-0.05, 0.05, size=(3 * vt_d,)))),
        ("w_proj_raw", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(vt_d, vt_d)))),
        ("b_proj", _canon_ne_norm(rng.uniform(-0.05, 0.05, size=(vt_d,)))),
        ("ln2_g", _canon_ne_norm(rng.uniform(0.8, 1.2, size=(vt_d,)))),
        ("ln2_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(vt_d,)))),
        ("w_fc1_raw", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(vt_mlp, vt_d)))),
        ("b_fc1", _canon_ne_norm(rng.uniform(-0.05, 0.05, size=(vt_mlp,)))),
        ("w_fc2_raw", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(vt_d, vt_mlp)))),
        ("b_fc2", _canon_ne_norm(rng.uniform(-0.05, 0.05, size=(vt_d,)))),
        ("lnf_g", _canon_ne_norm(rng.uniform(0.8, 1.2, size=(vt_d,)))),
        ("lnf_b", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(vt_d,)))),
        ("w_head", _canon_ne_norm(rng.uniform(-0.12, 0.12, size=(vt_cls, vt_d)))),
        ("b_head", _canon_ne_norm(rng.uniform(-0.05, 0.05, size=(vt_cls,)))),
    ]
    vt_extra = [
        _pb_tensor_f32("pos_f32", vt_pos_f32),
        _pb_tensor_i64("i0", [0], dims=[]),
        _pb_tensor_i64("i1", [1], dims=[]),
        _pb_tensor_i64("i2", [2], dims=[]),
        _pb_tensor_i64("ax0", [0]),
        _pb_tensor_i64("cls_exp_sh", [1, 1, vt_d]),
        _pb_tensor_i64("sh_qkv5", [1, vt_tok, 3, vt_h, vt_dh]),
        _pb_tensor_i64("sh_merge", [1, vt_tok, vt_d]),
    ]
    vt_nodes = [
        _pb_node(
            "Conv",
            "patch_conv",
            ["x", "w_patch", "b_patch"],
            ["p4d"],
            [
                _pb_attr_ints("kernel_shape", [8, 8]),
                _pb_attr_ints("strides", [8, 8]),
                _pb_attr_ints("pads", [0, 0, 0, 0]),
            ],
        ),
        _pb_node("Shape", "p_sh_bc", ["p4d"], ["sh_bc"], [_pb_attr_int("start", 0), _pb_attr_int("end", 2)]),
        _pb_node("Shape", "p_sh_hw", ["p4d"], ["sh_hw"], [_pb_attr_int("start", 2), _pb_attr_int("end", 4)]),
        _pb_node("Gather", "p_h", ["sh_hw", "i0"], ["dim_ph"], [_pb_attr_int("axis", 0)]),
        _pb_node("Gather", "p_w", ["sh_hw", "i1"], ["dim_pw"], [_pb_attr_int("axis", 0)]),
        _pb_node("Mul", "p_hw", ["dim_ph", "dim_pw"], ["dim_s"]),
        _pb_node("Unsqueeze", "p_s1d", ["dim_s", "ax0"], ["s_1d"]),
        _pb_node("Concat", "p_flat_sh", ["sh_bc", "s_1d"], ["flat_sh"], [_pb_attr_int("axis", 0)]),
        _pb_node("Reshape", "patch_flat", ["p4d", "flat_sh"], ["p_flat"]),
        _pb_node("Transpose", "patch_tr", ["p_flat"], ["tokens"], [_pb_attr_ints("perm", [0, 2, 1])]),
        _pb_node("Expand", "exp_cls", ["cls_tok", "cls_exp_sh"], ["cls_exp"]),
        _pb_node("Concat", "cat_cls", ["cls_exp", "tokens"], ["tok_cls"], [_pb_attr_int("axis", 1)]),
        _pb_cast_node("cast_pos", "pos_f32", "pos_f16", ONNX_FLOAT16),
        _pb_node("Add", "add_pos", ["tok_cls", "pos_f16"], ["x0"]),
        _pb_node("LayerNormalization", "ln1", ["x0", "ln1_g", "ln1_b"], ["n1"], [_pb_attr_int("axis", -1), _pb_attr_float("epsilon", 1e-6)]),
        _pb_node("Transpose", "tr_wqkv", ["w_qkv_raw"], ["w_qkv"], [_pb_attr_ints("perm", [1, 0])]),
        _pb_node("MatMul", "mm_qkv", ["n1", "w_qkv"], ["qkv_mm"]),
        _pb_node("Add", "add_qkv", ["qkv_mm", "b_qkv"], ["qkv"]),
        _pb_node("Reshape", "qkv_r5", ["qkv", "sh_qkv5"], ["qkv5"]),
        _pb_node("Transpose", "qkv_t5", ["qkv5"], ["qkv5p"], [_pb_attr_ints("perm", [2, 0, 3, 1, 4])]),
        _pb_node("Gather", "qkv_q", ["qkv5p", "i0"], ["q"], [_pb_attr_int("axis", 0)]),
        _pb_node("Gather", "qkv_k", ["qkv5p", "i1"], ["k"], [_pb_attr_int("axis", 0)]),
        _pb_node("Gather", "qkv_v", ["qkv5p", "i2"], ["v"], [_pb_attr_int("axis", 0)]),
        _pb_const_tensor_node("c_dh", "f16_dh", _pb_tensor_fp16("", np.array([[float(vt_dh)]], dtype="<f2"))),
        _pb_const_tensor_node("c_one", "f16_one", _pb_tensor_fp16("", np.array([[1.0]], dtype="<f2"))),
        _pb_node("Sqrt", "sqrt_dh", ["f16_dh"], ["s_dh"]),
        _pb_node("Div", "inv_sdh", ["f16_one", "s_dh"], ["attn_scale"]),
        _pb_node("Transpose", "k_t", ["k"], ["kt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "qk", ["q", "kt"], ["scores_raw"]),
        _pb_node("Mul", "qk_sc", ["scores_raw", "attn_scale"], ["scores"]),
        _pb_node("Softmax", "sm", ["scores"], ["probs"], [_pb_attr_int("axis", -1)]),
        _pb_node("MatMul", "pv", ["probs", "v"], ["ctx4d"]),
        _pb_node("Transpose", "ctx_tr", ["ctx4d"], ["ctx_t"], [_pb_attr_ints("perm", [0, 2, 1, 3])]),
        _pb_node("Reshape", "ctx_m", ["ctx_t", "sh_merge"], ["ctx"]),
        _pb_node("Transpose", "tr_wproj", ["w_proj_raw"], ["w_proj"], [_pb_attr_ints("perm", [1, 0])]),
        _pb_node("MatMul", "mm_proj", ["ctx", "w_proj"], ["proj_mm"]),
        _pb_node("Add", "add_proj", ["proj_mm", "b_proj"], ["proj"]),
        _pb_node("Add", "res1", ["x0", "proj"], ["x1"]),
        _pb_node("LayerNormalization", "ln2", ["x1", "ln2_g", "ln2_b"], ["n2"], [_pb_attr_int("axis", -1), _pb_attr_float("epsilon", 1e-6)]),
        _pb_node("Transpose", "tr_wfc1", ["w_fc1_raw"], ["w_fc1"], [_pb_attr_ints("perm", [1, 0])]),
        _pb_node("MatMul", "mm_fc1", ["n2", "w_fc1"], ["fc1_mm"]),
        _pb_node("Add", "add_fc1", ["fc1_mm", "b_fc1"], ["fc1"]),
        _pb_const_tensor_node("c_two", "f16_two", _pb_tensor_fp16("", np.array([[2.0]], dtype="<f2"))),
        _pb_const_tensor_node("c_half", "f16_half", _pb_tensor_fp16("", np.array([[0.5]], dtype="<f2"))),
        _pb_node("Sqrt", "sqrt_two", ["f16_two"], ["s_two"]),
        _pb_node("Div", "gelu_div", ["fc1", "s_two"], ["g_in"]),
        _pb_node("Erf", "gelu_erf", ["g_in"], ["g_erf"]),
        _pb_node("Add", "gelu_add1", ["g_erf", "f16_one"], ["g_p1"]),
        _pb_node("Mul", "gelu_m1", ["fc1", "g_p1"], ["g_xp1"]),
        _pb_node("Mul", "gelu_m2", ["g_xp1", "f16_half"], ["mlp_act"]),
        _pb_node("Transpose", "tr_wfc2", ["w_fc2_raw"], ["w_fc2"], [_pb_attr_ints("perm", [1, 0])]),
        _pb_node("MatMul", "mm_fc2", ["mlp_act", "w_fc2"], ["fc2_mm"]),
        _pb_node("Add", "add_fc2", ["fc2_mm", "b_fc2"], ["fc2"]),
        _pb_node("Add", "res2", ["x1", "fc2"], ["x2"]),
        _pb_node("LayerNormalization", "lnf", ["x2", "lnf_g", "lnf_b"], ["nf"], [_pb_attr_int("axis", -1), _pb_attr_float("epsilon", 1e-6)]),
        _pb_node("Gather", "cls_out", ["nf", "i0"], ["cls_vec"], [_pb_attr_int("axis", 1)]),
        _pb_node("Gemm", "head_gemm", ["cls_vec", "w_head", "b_head"], ["logits"], [_pb_attr_int("transB", 1)]),
    ]
    m_raw_vit = _pb_model(
        "m17b_raw_tokens_first_vit_1block",
        [("x", [1, 3, 64, 64])],
        [("logits", [1, vt_cls])],
        vt_nodes,
        initializers=vt_inits,
        extra_initializers=vt_extra,
        opset=20,
    )

    def _assert_raw_vit_lifted(t: Dict[str, int]) -> None:
        # Strictly 2 dynamic attention MatMuls (qk, pv = 2 * ceil(65/16) = 10 slices);
        # all 5 linear projections + 3-stage 8x8 patchify lifted to conv (= 8 tasks)!
        assert t.get("ne_matmul", 0) == 10 and t.get("conv", 0) >= 8, (
            f"expected raw ViT with ne_matmul=10 (dynamic attn only) and conv>=8, got {t}"
        )

    run_and_record(
        "M17B Raw Tokens-First 1-Block ViT [1,3,64,64]->[1,16] (8x8 patchify + 5D QKV + Erf-GELU + lifted linears)",
        m_raw_vit,
        [("x", vt_x)],
        [1, vt_cls],
        max_abs_limit=4e-2,
        rmse_limit=1.5e-2,
        check_tasks=_assert_raw_vit_lifted,
    )

    # 13l. Static INT64 signed 64-bit overflow fail-closed + in-range control (5 tests)
    i64_x = np.arange(8, dtype="<f2").reshape(1, 8, 1, 1)
    i64_min = -(1 << 63)
    i64_max = (1 << 63) - 1
    pow2_56 = 72057594037927936
    pow2_62 = 4611686018427387904

    # 13l-1. In-range control: A=2^56, B=4 -> P=Mul(A,B)=2^58 -> I=Div(P,A)=4 -> Gather(X,I,axis=1)=4.0
    m_i64_ctrl = _pb_model(
        "m17b_i64_in_range_ctrl",
        [("X", [1, 8, 1, 1])],
        [("Y", [1, 1, 1, 1])],
        [
            _pb_node("Mul", "m1", ["A", "B"], ["P"]),
            _pb_node("Div", "d1", ["P", "A"], ["I"]),
            _pb_node("Gather", "g1", ["X", "I"], ["Y"], [_pb_attr_int("axis", 1)]),
        ],
        extra_initializers=[
            _pb_tensor_i64("A", [pow2_56]),
            _pb_tensor_i64("B", [4]),
        ],
        opset=20,
    )
    with tempfile.TemporaryDirectory(prefix="vane_ort_i64_ctrl_") as td_ctrl:
        p_ctrl = Path(td_ctrl) / "ctrl.onnx"
        p_ctrl.write_bytes(m_i64_ctrl)
        ort_ctrl_y = run_ort(p_ctrl, {"X": i64_x})[0]
        assert int(ort_ctrl_y.view(np.uint16).reshape(-1)[0]) == 0x4400, (
            f"expected ORT in-range control output 4.0 (0x4400), got {ort_ctrl_y}"
        )
    run_and_record(
        "M17B INT64 In-Range Control Mul(2^56,4)->Div->Gather(axis=1)==4.0",
        m_i64_ctrl,
        [("X", i64_x)],
        [1, 1, 1, 1],
        bit_exact=True,
        validate_hwx=True,
    )

    # 13l-2..5. Negative fail-closed INT64 overflow rejections (Mul, Add, Sub, Div)
    m_i64_repro = _pb_model(
        "m17b_i64_mul_overflow_repro",
        [("X", [1, 8, 1, 1])],
        [("Y", [1, 1, 1, 1])],
        [
            _pb_node("Mul", "m1", ["A", "B"], ["P"]),
            _pb_node("Div", "d1", ["P", "A"], ["I"]),
            _pb_node("Gather", "g1", ["X", "I"], ["Y"], [_pb_attr_int("axis", 1)]),
        ],
        extra_initializers=[
            _pb_tensor_i64("A", [pow2_62]),
            _pb_tensor_i64("B", [4]),
        ],
        opset=20,
    )
    run_and_record_reject(
        "M17B INT64 Overflow Reject Mul(2^62,4)->Div->Gather",
        m_i64_repro,
        expected_substr="overflows signed 64-bit integer range",
    )

    m_i64_add_ovf = _pb_model(
        "m17b_i64_add_overflow",
        [("X", [1, 8, 1, 1])],
        [("Y", [1, 1, 1, 1])],
        [
            _pb_node("Add", "a1", ["A", "B"], ["S"]),
            _pb_node("Sub", "s1", ["S", "A"], ["I"]),
            _pb_node("Gather", "g1", ["X", "I"], ["Y"], [_pb_attr_int("axis", 1)]),
        ],
        extra_initializers=[
            _pb_tensor_i64("A", [i64_max]),
            _pb_tensor_i64("B", [1]),
        ],
        opset=20,
    )
    run_and_record_reject(
        "M17B INT64 Overflow Reject Add(INT64_MAX,1)",
        m_i64_add_ovf,
        expected_substr="overflows signed 64-bit integer range",
    )

    m_i64_sub_ovf = _pb_model(
        "m17b_i64_sub_overflow",
        [("X", [1, 8, 1, 1])],
        [("Y", [1, 1, 1, 1])],
        [
            _pb_node("Sub", "s1", ["A", "B"], ["S"]),
            _pb_node("Add", "a2", ["S", "C"], ["I"]),
            _pb_node("Gather", "g1", ["X", "I"], ["Y"], [_pb_attr_int("axis", 1)]),
        ],
        extra_initializers=[
            _pb_tensor_i64("A", [i64_min]),
            _pb_tensor_i64("B", [1]),
            _pb_tensor_i64("C", [i64_max]),
        ],
        opset=20,
    )
    run_and_record_reject(
        "M17B INT64 Overflow Reject Sub(INT64_MIN,1)",
        m_i64_sub_ovf,
        expected_substr="overflows signed 64-bit integer range",
    )

    m_i64_div_ovf = _pb_model(
        "m17b_i64_div_overflow",
        [("X", [1, 8, 1, 1])],
        [("Y", [1, 1, 1, 1])],
        [
            _pb_node("Div", "d1", ["A", "B"], ["Q"]),
            _pb_node("Div", "d2", ["Q", "D"], ["I"]),
            _pb_node("Gather", "g1", ["X", "I"], ["Y"], [_pb_attr_int("axis", 1)]),
        ],
        extra_initializers=[
            _pb_tensor_i64("A", [i64_min]),
            _pb_tensor_i64("B", [-1]),
            _pb_tensor_i64("D", [pow2_62]),
        ],
        opset=20,
    )
    run_and_record_reject(
        "M17B INT64 Overflow Reject Div(INT64_MIN,-1)",
        m_i64_div_ovf,
        expected_substr="overflows signed 64-bit integer range",
    )

    # =========================================================================
    # 14. Vision & Dense-Prediction ONNX Operators (M18)
    # =========================================================================
    # 14a. LeakyRelu (4D default alpha=0.01, 4D custom alpha=0.2, 3D)
    m18_x4 = _canon_ne_norm(rng.uniform(-2.5, 2.5, (1, 8, 4, 8)))
    m18_x3 = _canon_ne_norm(rng.uniform(-2.5, 2.5, (1, 8, 16)))
    m18_x2 = _canon_ne_norm(rng.uniform(-2.5, 2.5, (4, 8)))

    run_and_record(
        "M18 LeakyRelu 4D default alpha=0.01 [1,8,4,8]",
        _pb_model(
            "m18_leaky_relu_4d_def",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("LeakyRelu", "lr", ["x"], ["y"])],
            opset=20,
        ),
        [("x", m18_x4)],
        [1, 8, 4, 8],
        max_ulp_limit=1,
        max_abs_limit=1e-3,
        validate_hwx=True,
    )
    run_and_record(
        "M18 LeakyRelu 4D custom alpha=0.2 [1,8,4,8]",
        _pb_model(
            "m18_leaky_relu_4d_0p2",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("LeakyRelu", "lr", ["x"], ["y"], [_pb_attr_float("alpha", 0.2)])],
            opset=20,
        ),
        [("x", m18_x4)],
        [1, 8, 4, 8],
        max_ulp_limit=1,
        max_abs_limit=1e-3,
        validate_hwx=True,
    )
    run_and_record(
        "M18 LeakyRelu 3D alpha=0.1 [1,8,16]",
        _pb_model(
            "m18_leaky_relu_3d",
            [("x", [1, 8, 16])],
            [("y", [1, 8, 16])],
            [_pb_node("LeakyRelu", "lr", ["x"], ["y"], [_pb_attr_float("alpha", 0.1)])],
            opset=20,
        ),
        [("x", m18_x3)],
        [1, 8, 16],
        max_ulp_limit=1,
        max_abs_limit=1e-3,
        validate_hwx=True,
    )

    # 14b. Elu (4D default alpha=1.0, 4D custom alpha=0.5; aarch64-safe LUT tolerances)
    run_and_record(
        "M18 Elu 4D default alpha=1.0 [1,8,4,8]",
        _pb_model(
            "m18_elu_4d_def",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("Elu", "elu", ["x"], ["y"])],
            opset=20,
        ),
        [("x", m18_x4)],
        [1, 8, 4, 8],
        max_abs_limit=2.5e-2,
        rmse_limit=6e-3,
        validate_hwx=True,
    )
    run_and_record(
        "M18 Elu 4D custom alpha=0.5 [1,8,4,8]",
        _pb_model(
            "m18_elu_4d_0p5",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("Elu", "elu", ["x"], ["y"], [_pb_attr_float("alpha", 0.5)])],
            opset=20,
        ),
        [("x", m18_x4)],
        [1, 8, 4, 8],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        validate_hwx=True,
    )

    # 14c. Swish (opset 24: default alpha=1.0, explicit alpha=1.0, and fail-closed alpha=1.5 reject)
    run_and_record(
        "M18 Swish 4D opset-24 default alpha=1.0 [1,8,4,8]",
        _pb_model(
            "m18_swish_4d_def",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("Swish", "sw", ["x"], ["y"])],
            opset=24,
        ),
        [("x", m18_x4)],
        [1, 8, 4, 8],
        max_abs_limit=3e-2,
        rmse_limit=1.2e-2,
        validate_hwx=True,
    )
    run_and_record(
        "M18 Swish 4D opset-24 explicit alpha=1.0 [1,8,4,8]",
        _pb_model(
            "m18_swish_4d_explicit",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("Swish", "sw", ["x"], ["y"], [_pb_attr_float("alpha", 1.0)])],
            opset=24,
        ),
        [("x", m18_x4)],
        [1, 8, 4, 8],
        max_abs_limit=3e-2,
        rmse_limit=1.2e-2,
        validate_hwx=True,
    )
    run_and_record_reject(
        "M18 Swish Reject opset-24 alpha=1.5",
        _pb_model(
            "m18_swish_reject_alpha1p5",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("Swish", "sw", ["x"], ["y"], [_pb_attr_float("alpha", 1.5)])],
            opset=24,
        ),
        expected_substr="Swish unsupported alpha bits",
    )

    # 14d. Abs (4D & 3D, bit-exact 0 ULP)
    run_and_record(
        "M18 Abs 4D [1,8,4,8]",
        _pb_model(
            "m18_abs_4d",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("Abs", "ab", ["x"], ["y"])],
            opset=20,
        ),
        [("x", m18_x4)],
        [1, 8, 4, 8],
        bit_exact=True,
        validate_hwx=True,
    )
    run_and_record(
        "M18 Abs 3D [1,8,16]",
        _pb_model(
            "m18_abs_3d",
            [("x", [1, 8, 16])],
            [("y", [1, 8, 16])],
            [_pb_node("Abs", "ab", ["x"], ["y"])],
            opset=20,
        ),
        [("x", m18_x3)],
        [1, 8, 16],
        bit_exact=True,
        validate_hwx=True,
    )

    # 14e. Exp (4D bounded [-3, 3] so FP16 stays finite; aarch64-safe LUT tolerance)
    m18_x_exp = _canon_ne_norm(rng.uniform(-3.0, 3.0, (1, 8, 4, 8)))
    run_and_record(
        "M18 Exp 4D bounded [-3,3] [1,8,4,8]",
        _pb_model(
            "m18_exp_4d",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("Exp", "ex", ["x"], ["y"])],
            opset=20,
        ),
        [("x", m18_x_exp)],
        [1, 8, 4, 8],
        max_abs_limit=1.2e-1,
        rmse_limit=2.5e-2,
        validate_hwx=True,
    )

    # 14f. PRelu (official ONNX 'PRelu': 4D [C,1,1], [1,C,1,1], [1], 3D [C,1], 2D [4,8], plus 'PReLU' reject)
    m18_slope_c = _canon_ne_norm(rng.uniform(-0.35, 0.45, (8,)))
    m18_slope_s = _canon_ne_norm(np.array([0.25], dtype="<f2"))
    for tag, x_arr, x_sh, s_arr in [
        ("4D_C11", m18_x4, [1, 8, 4, 8], m18_slope_c.reshape(8, 1, 1)),
        ("4D_1C11", m18_x4, [1, 8, 4, 8], m18_slope_c.reshape(1, 8, 1, 1)),
        ("4D_scalar", m18_x4, [1, 8, 4, 8], m18_slope_s),
        ("3D_C1", m18_x3, [1, 8, 16], m18_slope_c.reshape(8, 1)),
        ("2D_4x8", m18_x2, [4, 8], m18_slope_c.reshape(1, 8)),
    ]:
        run_and_record(
            f"M18 PRelu {tag} {x_sh} slope={list(s_arr.shape)}",
            _pb_model(
                f"m18_prelu_{tag}",
                [("x", x_sh)],
                [("y", x_sh)],
                [_pb_node("PRelu", "pr", ["x", "slope"], ["y"])],
                initializers=[("slope", s_arr)],
                opset=20,
            ),
            [("x", x_arr)],
            x_sh,
            max_ulp_limit=1,
            max_abs_limit=1e-3,
            validate_hwx=True,
        )
    run_and_record_reject(
        "M18 PRelu Reject non-standard 'PReLU' casing",
        _pb_model(
            "m18_prelu_bad_case",
            [("x", [1, 8, 4, 8])],
            [("y", [1, 8, 4, 8])],
            [_pb_node("PReLU", "pr", ["x", "slope"], ["y"])],
            initializers=[("slope", m18_slope_c.reshape(8, 1, 1))],
            opset=20,
        ),
        expected_substr="unsupported ONNX op 'PReLU'",
    )

    # 14g. InstanceNormalization (4D & 3D with affine scale/B and epsilon=1e-5)
    m18_in_scale = _canon_ne_norm(rng.uniform(0.5, 1.5, (8,)))
    m18_in_bias = _canon_ne_norm(rng.uniform(-0.5, 0.5, (8,)))
    for tag, x_arr, x_sh in [("4D", m18_x4, [1, 8, 4, 8]), ("3D", m18_x3, [1, 8, 16])]:
        run_and_record(
            f"M18 InstanceNormalization {tag} {x_sh} eps=1e-5",
            _pb_model(
                f"m18_inorm_{tag}",
                [("x", x_sh)],
                [("y", x_sh)],
                [
                    _pb_node(
                        "InstanceNormalization",
                        "inorm",
                        ["x", "scale", "B"],
                        ["y"],
                        [_pb_attr_float("epsilon", 1e-5)],
                    )
                ],
                initializers=[("scale", m18_in_scale), ("B", m18_in_bias)],
                opset=20,
            ),
            [("x", x_arr)],
            x_sh,
            max_abs_limit=1.5e-2,
            rmse_limit=3e-3,
            validate_hwx=True,
        )

    # 14h. Resize (4D nearest 2x scales + cubic_coeff_a + empty F32 roi, 4D nearest 4x sizes,
    #              4D linear 2x half_pixel/pytorch_half_pixel/asymmetric, 3D nearest & linear 2x)
    m18_r4 = _canon_ne_norm(rng.uniform(-2.0, 2.0, (1, 8, 4, 6)))
    m18_r4_small = _canon_ne_norm(rng.uniform(-2.0, 2.0, (1, 4, 2, 3)))
    m18_r3 = _canon_ne_norm(rng.uniform(-2.0, 2.0, (1, 8, 10)))

    run_and_record(
        "M18 Resize 4D nearest 2x scales (+ cubic_coeff_a & empty F32 roi)",
        _pb_model(
            "m18_resize_nn_2x_scales",
            [("x", [1, 8, 4, 6])],
            [("y", [1, 8, 8, 12])],
            [
                _pb_node(
                    "Resize",
                    "rsz",
                    ["x", "roi", "scales"],
                    ["y"],
                    [
                        _pb_attr_str("mode", "nearest"),
                        _pb_attr_str("coordinate_transformation_mode", "half_pixel"),
                        _pb_attr_str("nearest_mode", "round_prefer_floor"),
                        _pb_attr_float("cubic_coeff_a", -0.75),
                    ],
                )
            ],
            extra_initializers=[
                _pb_tensor_f32("roi", np.array([], dtype="<f4")),
                _pb_tensor_f32("scales", np.array([1.0, 1.0, 2.0, 2.0], dtype="<f4")),
            ],
            opset=20,
        ),
        [("x", m18_r4)],
        [1, 8, 8, 12],
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )
    run_and_record(
        "M18 Resize 4D nearest 4x via INT64 sizes",
        _pb_model(
            "m18_resize_nn_4x_sizes",
            [("x", [1, 4, 2, 3])],
            [("y", [1, 4, 8, 12])],
            [
                _pb_node(
                    "Resize",
                    "rsz",
                    ["x", "", "", "sizes"],
                    ["y"],
                    [
                        _pb_attr_str("mode", "nearest"),
                        _pb_attr_str("coordinate_transformation_mode", "half_pixel"),
                    ],
                )
            ],
            extra_initializers=[_pb_tensor_i64("sizes", [1, 4, 8, 12])],
            opset=20,
        ),
        [("x", m18_r4_small)],
        [1, 4, 8, 12],
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )
    # Exact 0-ULP bit preservation across extreme finite magnitudes (|x| > 32768) & subnormals
    m18_ext_words = np.array(
        [0x78E2, 0xFA1A, 0x7BFF, 0xFBFF, 0x1419, 0x00A8, 0x80A8, 0x0001, 0x8001, 0x03FF, 0x3C00, 0x0000],
        dtype=np.uint16,
    )
    m18_ext_4d_2x = np.resize(m18_ext_words, (1, 4, 4, 6)).view("<f2").copy()
    m18_ext_4d_4x = np.resize(m18_ext_words, (1, 4, 2, 3)).view("<f2").copy()
    m18_ext_3d_2x = np.resize(m18_ext_words, (1, 4, 10)).view("<f2").copy()
    run_and_record(
        "M18 Resize Nearest Extreme Magnitudes 4D 2x",
        _pb_model(
            "m18_resize_nn_ext_4d_2x",
            [("x", [1, 4, 4, 6])],
            [("y", [1, 4, 8, 12])],
            [
                _pb_node(
                    "Resize",
                    "rsz",
                    ["x", "", "scales"],
                    ["y"],
                    [
                        _pb_attr_str("mode", "nearest"),
                        _pb_attr_str("coordinate_transformation_mode", "half_pixel"),
                        _pb_attr_str("nearest_mode", "round_prefer_floor"),
                    ],
                )
            ],
            extra_initializers=[
                _pb_tensor_f32("scales", np.array([1.0, 1.0, 2.0, 2.0], dtype="<f4")),
            ],
            opset=20,
        ),
        [("x", m18_ext_4d_2x)],
        [1, 4, 8, 12],
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )
    run_and_record(
        "M18 Resize Nearest Extreme Magnitudes 4D 4x",
        _pb_model(
            "m18_resize_nn_ext_4d_4x",
            [("x", [1, 4, 2, 3])],
            [("y", [1, 4, 8, 12])],
            [
                _pb_node(
                    "Resize",
                    "rsz",
                    ["x", "", "", "sizes"],
                    ["y"],
                    [
                        _pb_attr_str("mode", "nearest"),
                        _pb_attr_str("coordinate_transformation_mode", "half_pixel"),
                    ],
                )
            ],
            extra_initializers=[_pb_tensor_i64("sizes", [1, 4, 8, 12])],
            opset=20,
        ),
        [("x", m18_ext_4d_4x)],
        [1, 4, 8, 12],
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )
    run_and_record(
        "M18 Resize Nearest Extreme Magnitudes 3D 2x",
        _pb_model(
            "m18_resize_nn_ext_3d_2x",
            [("x", [1, 4, 10])],
            [("y", [1, 4, 20])],
            [
                _pb_node(
                    "Resize",
                    "rsz",
                    ["x", "", "scales"],
                    ["y"],
                    [
                        _pb_attr_str("mode", "nearest"),
                        _pb_attr_str("coordinate_transformation_mode", "asymmetric"),
                        _pb_attr_str("nearest_mode", "floor"),
                    ],
                )
            ],
            extra_initializers=[
                _pb_tensor_f32("scales", np.array([1.0, 1.0, 2.0], dtype="<f4")),
            ],
            opset=20,
        ),
        [("x", m18_ext_3d_2x)],
        [1, 4, 20],
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )
    for cm, extra_attrs in [
        ("half_pixel", [_pb_attr_float("cubic_coeff_a", -0.75), _pb_attr_str("nearest_mode", "floor")]),
        ("pytorch_half_pixel", []),
        ("asymmetric", []),
    ]:
        run_and_record(
            f"M18 Resize 4D bilinear 2x {cm}",
            _pb_model(
                f"m18_resize_lin_2x_{cm}",
                [("x", [1, 8, 4, 6])],
                [("y", [1, 8, 8, 12])],
                [
                    _pb_node(
                        "Resize",
                        "rsz",
                        ["x", "", "scales"],
                        ["y"],
                        [
                            _pb_attr_str("mode", "linear"),
                            _pb_attr_str("coordinate_transformation_mode", cm),
                        ]
                        + extra_attrs,
                    )
                ],
                extra_initializers=[_pb_tensor_f32("scales", np.array([1.0, 1.0, 2.0, 2.0], dtype="<f4"))],
                opset=20,
            ),
            [("x", m18_r4)],
            [1, 8, 8, 12],
            max_abs_limit=3e-3,
            rmse_limit=6e-4,
            validate_hwx=True,
        )
    run_and_record(
        "M18 Resize 3D nearest 2x [1,8,10]->[1,8,20]",
        _pb_model(
            "m18_resize_3d_nn_2x",
            [("x", [1, 8, 10])],
            [("y", [1, 8, 20])],
            [
                _pb_node(
                    "Resize",
                    "rsz",
                    ["x", "", "scales"],
                    ["y"],
                    [
                        _pb_attr_str("mode", "nearest"),
                        _pb_attr_str("coordinate_transformation_mode", "asymmetric"),
                        _pb_attr_str("nearest_mode", "floor"),
                    ],
                )
            ],
            extra_initializers=[_pb_tensor_f32("scales", np.array([1.0, 1.0, 2.0], dtype="<f4"))],
            opset=20,
        ),
        [("x", m18_r3)],
        [1, 8, 20],
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )
    run_and_record(
        "M18 Resize 3D linear 2x half_pixel [1,8,10]->[1,8,20]",
        _pb_model(
            "m18_resize_3d_lin_2x",
            [("x", [1, 8, 10])],
            [("y", [1, 8, 20])],
            [
                _pb_node(
                    "Resize",
                    "rsz",
                    ["x", "", "scales"],
                    ["y"],
                    [
                        _pb_attr_str("mode", "linear"),
                        _pb_attr_str("coordinate_transformation_mode", "half_pixel"),
                    ],
                )
            ],
            extra_initializers=[_pb_tensor_f32("scales", np.array([1.0, 1.0, 2.0], dtype="<f4"))],
            opset=20,
        ),
        [("x", m18_r3)],
        [1, 8, 20],
        max_abs_limit=3e-3,
        rmse_limit=6e-4,
        validate_hwx=True,
    )

    # 14i. ConvTranspose 2D (s=1, s=2 dense/depthwise with bias, SOK-split Cout=96,
    #                        asymmetric pads, output_padding, output_shape)
    m18_ct2_cases = [
        (
            "s1_3x3_p1",
            [1, 4, 4, 4],
            [4, 8, 3, 3],
            [1, 8, 4, 4],
            [_pb_attr_ints("strides", [1, 1]), _pb_attr_ints("pads", [1, 1, 1, 1])],
        ),
        (
            "s2_dense_4x4_p1",
            [1, 4, 4, 4],
            [4, 8, 4, 4],
            [1, 8, 8, 8],
            [_pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [1, 1, 1, 1])],
        ),
        (
            "s2_dw_4x4_p1",
            [1, 8, 4, 4],
            [8, 1, 4, 4],
            [1, 8, 8, 8],
            [_pb_attr_int("group", 8), _pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [1, 1, 1, 1])],
        ),
        (
            "s2_sok_cout96",
            [1, 8, 4, 4],
            [8, 96, 2, 2],
            [1, 96, 8, 8],
            [_pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [0, 0, 0, 0])],
        ),
        (
            "s2_asym_pads",
            [1, 4, 4, 4],
            [4, 8, 3, 3],
            [1, 8, 8, 8],
            [_pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [1, 0, 0, 1])],
        ),
        (
            "s2_output_padding",
            [1, 4, 4, 4],
            [4, 8, 3, 3],
            [1, 8, 8, 8],
            [
                _pb_attr_ints("strides", [2, 2]),
                _pb_attr_ints("pads", [1, 1, 1, 1]),
                _pb_attr_ints("output_padding", [1, 1]),
            ],
        ),
        (
            "s2_output_shape",
            [1, 4, 4, 4],
            [4, 8, 4, 4],
            [1, 8, 7, 8],
            [_pb_attr_ints("strides", [2, 2]), _pb_attr_ints("output_shape", [7, 8])],
        ),
    ]
    for tag, in_sh, w_sh, out_sh, attrs in m18_ct2_cases:
        ct_x = _canon_ne_norm(rng.uniform(-1.0, 1.0, in_sh))
        ct_w = _canon_ne_norm(rng.uniform(-0.3, 0.3, w_sh))
        ct_b = _canon_ne_norm(rng.uniform(-0.2, 0.2, (out_sh[1],)))
        run_and_record(
            f"M18 ConvTranspose 2D {tag} {in_sh}->{out_sh}",
            _pb_model(
                f"m18_ct2d_{tag}",
                [("x", in_sh)],
                [("y", out_sh)],
                [_pb_node("ConvTranspose", "ct", ["x", "w", "b"], ["y"], attrs)],
                initializers=[("w", ct_w), ("b", ct_b)],
                opset=20,
            ),
            [("x", ct_x)],
            out_sh,
            max_abs_limit=4e-3,
            rmse_limit=8e-4,
            validate_hwx=True,
        )

    # 14j. ConvTranspose 1D (s=1, s=2 kF=4, H-transposed 9<=kF<=16, dense s=4/s=8 non-32-aligned, s=32 direct-reshape)
    m18_ct1_cases = [
        ("s1_k3_p1", [1, 4, 8], [4, 8, 3], [1, 8, 8], [_pb_attr_ints("strides", [1]), _pb_attr_ints("pads", [1, 1])]),
        ("s2_k8_p3_kf4", [1, 4, 8], [4, 8, 8], [1, 8, 16], [_pb_attr_ints("strides", [2]), _pb_attr_ints("pads", [3, 3])]),
        ("s2_htr_k18_kf9", [1, 4, 8], [4, 8, 18], [1, 8, 16], [_pb_attr_ints("strides", [2]), _pb_attr_ints("pads", [8, 8])]),
        ("s4_k8_p2_non32", [1, 4, 5], [4, 8, 8], [1, 8, 20], [_pb_attr_ints("strides", [4]), _pb_attr_ints("pads", [2, 2])]),
        ("s8_k16_p4_non32", [1, 4, 5], [4, 8, 16], [1, 8, 40], [_pb_attr_ints("strides", [8]), _pb_attr_ints("pads", [4, 4])]),
        ("s32_k32_direct", [1, 4, 4], [4, 8, 32], [1, 8, 128], [_pb_attr_ints("strides", [32]), _pb_attr_ints("pads", [0, 0])]),
    ]
    for tag, in_sh, w_sh, out_sh, attrs in m18_ct1_cases:
        ct_x = _canon_ne_norm(rng.uniform(-1.0, 1.0, in_sh))
        ct_w = _canon_ne_norm(rng.uniform(-0.25, 0.25, w_sh))
        ct_b = _canon_ne_norm(rng.uniform(-0.2, 0.2, (out_sh[1],)))
        run_and_record(
            f"M18 ConvTranspose 1D {tag} {in_sh}->{out_sh}",
            _pb_model(
                f"m18_ct1d_{tag}",
                [("x", in_sh)],
                [("y", out_sh)],
                [_pb_node("ConvTranspose", "ct1d", ["x", "w", "b"], ["y"], attrs)],
                initializers=[("w", ct_w), ("b", ct_b)],
                opset=20,
            ),
            [("x", ct_x)],
            out_sh,
            max_abs_limit=4e-3,
            rmse_limit=8e-4,
            validate_hwx=True,
        )

    # 14k. Multi-op realistic vision/dense chains
    # Chain 1: Mini UNet encoder-decoder
    #   Conv(3x3 p=1) -> InstanceNorm -> LeakyRelu(0.2) -> [skip]
    #   -> MaxPool(2x2 s=2) -> Conv(3x3 p=1) -> Resize(linear 2x)
    #   -> Concat(skip, up, axis=1) -> Conv(1x1) -> ConvTranspose(2x2 s=2) -> PRelu([8,1,1])
    u_x = _canon_ne_norm(rng.uniform(-1.5, 1.5, (1, 4, 8, 8)))
    u_inits = [
        ("w1", _canon_ne_norm(rng.uniform(-0.3, 0.3, (8, 4, 3, 3)))),
        ("b1", _canon_ne_norm(rng.uniform(-0.2, 0.2, (8,)))),
        ("in_s", _canon_ne_norm(rng.uniform(0.6, 1.4, (8,)))),
        ("in_b", _canon_ne_norm(rng.uniform(-0.3, 0.3, (8,)))),
        ("w2", _canon_ne_norm(rng.uniform(-0.3, 0.3, (8, 8, 3, 3)))),
        ("b2", _canon_ne_norm(rng.uniform(-0.2, 0.2, (8,)))),
        ("w3", _canon_ne_norm(rng.uniform(-0.25, 0.25, (8, 16, 1, 1)))),
        ("b3", _canon_ne_norm(rng.uniform(-0.2, 0.2, (8,)))),
        ("w_ct", _canon_ne_norm(rng.uniform(-0.3, 0.3, (8, 8, 2, 2)))),
        ("b_ct", _canon_ne_norm(rng.uniform(-0.2, 0.2, (8,)))),
        ("pr_s", _canon_ne_norm(rng.uniform(0.05, 0.35, (8, 1, 1)))),
    ]
    u_nodes = [
        _pb_node("Conv", "c1", ["x", "w1", "b1"], ["h1"], [_pb_attr_ints("pads", [1, 1, 1, 1])]),
        _pb_node("InstanceNormalization", "in1", ["h1", "in_s", "in_b"], ["h2"], [_pb_attr_float("epsilon", 1e-5)]),
        _pb_node("LeakyRelu", "lr1", ["h2"], ["skip"], [_pb_attr_float("alpha", 0.2)]),
        _pb_node("MaxPool", "mp1", ["skip"], ["p1"], [_pb_attr_ints("kernel_shape", [2, 2]), _pb_attr_ints("strides", [2, 2])]),
        _pb_node("Conv", "c2", ["p1", "w2", "b2"], ["bot"], [_pb_attr_ints("pads", [1, 1, 1, 1])]),
        _pb_node(
            "Resize",
            "rsz1",
            ["bot", "", "sc2x"],
            ["up"],
            [_pb_attr_str("mode", "linear"), _pb_attr_str("coordinate_transformation_mode", "half_pixel"), _pb_attr_float("cubic_coeff_a", -0.75)],
        ),
        _pb_node("Concat", "cat1", ["skip", "up"], ["cat"], [_pb_attr_int("axis", 1)]),
        _pb_node("Conv", "c3", ["cat", "w3", "b3"], ["dec"]),
        _pb_node("ConvTranspose", "ct1", ["dec", "w_ct", "b_ct"], ["up2"], [_pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [0, 0, 0, 0])]),
        _pb_node("PRelu", "pr1", ["up2", "pr_s"], ["y"]),
    ]
    run_and_record(
        "M18 Mini UNet Chain (Conv+IN+LeakyRelu -> Pool -> Resize(lin) + skip Concat -> ConvT + PRelu)",
        _pb_model(
            "m18_mini_unet_chain",
            [("x", [1, 4, 8, 8])],
            [("y", [1, 8, 16, 16])],
            u_nodes,
            initializers=u_inits,
            extra_initializers=[_pb_tensor_f32("sc2x", np.array([1.0, 1.0, 2.0, 2.0], dtype="<f4"))],
            opset=20,
        ),
        [("x", u_x)],
        [1, 8, 16, 16],
        max_abs_limit=2.5e-2,
        rmse_limit=5e-3,
        validate_hwx=True,
    )

    # Chain 2: Mini Face/Landmark chain (opset 24)
    #   Conv(3x3 p=1) -> BatchNorm -> PRelu([8,1,1]) -> [skip]
    #   -> dw Conv(3x3 s=2 p=1) -> Elu(0.5) -> Resize(nearest 2x) -> Add(skip, up) -> Swish
    f_x = _canon_ne_norm(rng.uniform(-1.5, 1.5, (1, 4, 8, 8)))
    f_inits = [
        ("w1", _canon_ne_norm(rng.uniform(-0.3, 0.3, (8, 4, 3, 3)))),
        ("b1", _canon_ne_norm(rng.uniform(-0.2, 0.2, (8,)))),
        ("bn_s", _canon_ne_norm(rng.uniform(0.7, 1.3, (8,)))),
        ("bn_b", _canon_ne_norm(rng.uniform(-0.2, 0.2, (8,)))),
        ("bn_m", _canon_ne_norm(rng.uniform(-0.3, 0.3, (8,)))),
        ("bn_v", _canon_ne_norm(rng.uniform(0.5, 1.5, (8,)))),
        ("pr_s", _canon_ne_norm(rng.uniform(0.05, 0.35, (8, 1, 1)))),
        ("w_dw", _canon_ne_norm(rng.uniform(-0.3, 0.3, (8, 1, 3, 3)))),
        ("b_dw", _canon_ne_norm(rng.uniform(-0.2, 0.2, (8,)))),
    ]
    f_nodes = [
        _pb_node("Conv", "c1", ["x", "w1", "b1"], ["h1"], [_pb_attr_ints("pads", [1, 1, 1, 1])]),
        _pb_node("BatchNormalization", "bn1", ["h1", "bn_s", "bn_b", "bn_m", "bn_v"], ["h2"], [_pb_attr_float("epsilon", 1e-4)]),
        _pb_node("PRelu", "pr1", ["h2", "pr_s"], ["skip"]),
        _pb_node("Conv", "dw1", ["skip", "w_dw", "b_dw"], ["h3"], [_pb_attr_int("group", 8), _pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [1, 1, 1, 1])]),
        _pb_node("Elu", "elu1", ["h3"], ["h4"], [_pb_attr_float("alpha", 0.5)]),
        _pb_node(
            "Resize",
            "rsz1",
            ["h4", "", "sc2x"],
            ["up"],
            [_pb_attr_str("mode", "nearest"), _pb_attr_str("coordinate_transformation_mode", "half_pixel")],
        ),
        _pb_node("Add", "add1", ["skip", "up"], ["h5"]),
        _pb_node("Swish", "sw1", ["h5"], ["y"]),
    ]
    run_and_record(
        "M18 Mini Face/Landmark Chain (Conv+BN+PRelu -> dwConv -> Elu -> Resize(nn) + skip Add -> Swish)",
        _pb_model(
            "m18_mini_face_chain",
            [("x", [1, 4, 8, 8])],
            [("y", [1, 8, 8, 8])],
            f_nodes,
            initializers=f_inits,
            extra_initializers=[_pb_tensor_f32("sc2x", np.array([1.0, 1.0, 2.0, 2.0], dtype="<f4"))],
            opset=24,
        ),
        [("x", f_x)],
        [1, 8, 8, 8],
        max_abs_limit=3.5e-2,
        rmse_limit=2.0e-2,
        validate_hwx=True,
    )

    # ------------------------------------------------------------------
    # 15. Audio / TTS neural vocoder ops (M19): Sin, Cos, Snake1d,
    #     Pad(reflect), dilated 1D Conv, scalable ConvTranspose1D, and
    #     multi-op ISTFTNet ResBlock chain (h16 + h17, validate_hwx=True)
    # ------------------------------------------------------------------
    # 15a. Sin & Cos (4D, 3D, 2D over [-pi, pi] & wide [-6pi, 6pi]; ARM64-safe LUT tolerances)
    pi_val = float(np.pi)
    m19_trig_shapes = [
        ("4D", [1, 8, 4, 8]),
        ("3D", [1, 8, 16]),
        ("2D", [4, 8]),
    ]
    for range_tag, lo, hi, max_lim, rmse_lim in [
        ("pi", -pi_val, pi_val, 3.5e-2, 1.2e-2),
        ("6pi", -6.0 * pi_val, 6.0 * pi_val, 1.2e-1, 3.5e-2),
    ]:
        for sh_tag, sh in m19_trig_shapes:
            x_trig = _canon_ne_norm(rng.uniform(lo, hi, sh))
            for op_name in ("Sin", "Cos"):
                run_and_record(
                    f"M19 {op_name} {sh_tag} {sh} [{range_tag}]",
                    _pb_model(
                        f"m19_{op_name.lower()}_{sh_tag.lower()}_{range_tag}",
                        [("x", sh)],
                        [("y", sh)],
                        [_pb_node(op_name, "trig", ["x"], ["y"])],
                        opset=20,
                    ),
                    [("x", x_trig)],
                    sh,
                    max_abs_limit=max_lim,
                    rmse_limit=rmse_lim,
                    validate_hwx=True,
                )

    # Snake1d pattern: x + (1/alpha) * Sin(alpha * x)^2 with realistic alpha = 0.75 and 2.0
    m19_snake_x = _canon_ne_norm(rng.uniform(-3.0, 3.0, (1, 8, 16)))
    for alpha_tag, alpha_val in [("a0p75", 0.75), ("a2p0", 2.0)]:
        alpha_arr = _canon_ne_norm(np.full((1, 8, 1), alpha_val, dtype=np.float32))
        inv_alpha_arr = _canon_ne_norm(np.full((1, 8, 1), 1.0 / alpha_val, dtype=np.float32))
        two_arr = _canon_ne_norm(np.array([2.0], dtype=np.float32))
        run_and_record(
            f"M19 Snake1d 3D [1,8,16] alpha={alpha_val}",
            _pb_model(
                f"m19_snake1d_{alpha_tag}",
                [("x", [1, 8, 16])],
                [("y", [1, 8, 16])],
                [
                    _pb_node("Mul", "sn_m1", ["x", "alpha"], ["ax"]),
                    _pb_node("Sin", "sn_sin", ["ax"], ["sax"]),
                    _pb_node("Pow", "sn_pow2", ["sax", "two"], ["s2"]),
                    _pb_node("Mul", "sn_m2", ["s2", "inv_alpha"], ["scaled"]),
                    _pb_node("Add", "sn_add", ["x", "scaled"], ["y"]),
                ],
                initializers=[
                    ("alpha", alpha_arr),
                    ("inv_alpha", inv_alpha_arr),
                    ("two", two_arr),
                ],
                opset=20,
            ),
            [("x", m19_snake_x)],
            [1, 8, 16],
            max_abs_limit=8e-2,
            rmse_limit=2.5e-2,
            validate_hwx=True,
        )

    # 15b. Pad(mode="reflect"): 3D, 4D (H-only, W-only, H+W), zero-pad identity,
    #      extreme FP16 magnitudes + subnormals (0 ULP exact), and fail-closed rejects
    m19_pad3 = _canon_ne_norm(rng.uniform(-4.0, 4.0, (1, 4, 8)))
    m19_pad4 = _canon_ne_norm(rng.uniform(-4.0, 4.0, (1, 4, 5, 6)))
    for tag, x_arr, in_sh, out_sh, pads in [
        ("3D_pL1_pR0_kokoro", m19_pad3, [1, 4, 8], [1, 4, 9], [0, 0, 1, 0, 0, 0]),
        ("3D_pL3_pR2", m19_pad3, [1, 4, 8], [1, 4, 13], [0, 0, 3, 0, 0, 2]),
        ("4D_H_only", m19_pad4, [1, 4, 5, 6], [1, 4, 8, 6], [0, 0, 1, 0, 0, 0, 2, 0]),
        ("4D_W_only", m19_pad4, [1, 4, 5, 6], [1, 4, 5, 9], [0, 0, 0, 2, 0, 0, 0, 1]),
        ("4D_HW", m19_pad4, [1, 4, 5, 6], [1, 4, 10, 9], [0, 0, 2, 2, 0, 0, 3, 1]),
    ]:
        run_and_record(
            f"M19 Pad(reflect) {tag} {in_sh}->{out_sh}",
            _pb_model(
                f"m19_pad_reflect_{tag}",
                [("x", in_sh)],
                [("y", out_sh)],
                [_pb_node("Pad", "p", ["x", "pads"], ["y"], [_pb_attr_str("mode", "reflect")])],
                extra_initializers=[_pb_tensor_i64("pads", pads)],
                opset=20,
            ),
            [("x", x_arr)],
            out_sh,
            bit_exact=True,
            max_abs_limit=0.0,
            rmse_limit=0.0,
            validate_hwx=True,
        )

    # Zero-pad identity (3D & 4D composed with Relu)
    for tag, x_arr, sh, z_pads in [
        ("3D", m19_pad3, [1, 4, 8], [0, 0, 0, 0, 0, 0]),
        ("4D", m19_pad4, [1, 4, 5, 6], [0, 0, 0, 0, 0, 0, 0, 0]),
    ]:
        run_and_record(
            f"M19 Pad(reflect) {tag} zero-pad identity {sh}",
            _pb_model(
                f"m19_pad_reflect_zero_{tag}",
                [("x", sh)],
                [("y", sh)],
                [
                    _pb_node("Pad", "p", ["x", "pads"], ["p0"], [_pb_attr_str("mode", "reflect")]),
                    _pb_node("Relu", "r", ["p0"], ["y"]),
                ],
                extra_initializers=[_pb_tensor_i64("pads", z_pads)],
                opset=20,
            ),
            [("x", x_arr)],
            sh,
            bit_exact=True,
            max_abs_limit=0.0,
            rmse_limit=0.0,
            validate_hwx=True,
        )

    # Extreme FP16 magnitudes (40000.0, -49984.0, +-65504.0, 0.001, +-1e-5, subnormals 0x0001/0x8001/0x03ff)
    m19_ext_words = np.array(
        [0x78E2, 0xFA1A, 0x7BFF, 0xFBFF, 0x1419, 0x00A8, 0x80A8, 0x0001, 0x8001, 0x03FF, 0x3C00, 0x0000],
        dtype=np.uint16,
    )
    m19_pad3_ext = np.resize(m19_ext_words, (1, 4, 8)).view("<f2").copy()
    m19_pad4_ext = np.resize(m19_ext_words, (1, 4, 5, 6)).view("<f2").copy()
    run_and_record(
        "M19 Pad(reflect) Extreme FP16 Magnitudes & Subnormals 3D [1,4,8]->[1,4,13]",
        _pb_model(
            "m19_pad_reflect_ext_3d",
            [("x", [1, 4, 8])],
            [("y", [1, 4, 13])],
            [_pb_node("Pad", "p", ["x", "pads"], ["y"], [_pb_attr_str("mode", "reflect")])],
            extra_initializers=[_pb_tensor_i64("pads", [0, 0, 3, 0, 0, 2])],
            opset=20,
        ),
        [("x", m19_pad3_ext)],
        [1, 4, 13],
        bit_exact=True,
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )
    run_and_record(
        "M19 Pad(reflect) Extreme FP16 Magnitudes & Subnormals 4D [1,4,5,6]->[1,4,9,9]",
        _pb_model(
            "m19_pad_reflect_ext_4d",
            [("x", [1, 4, 5, 6])],
            [("y", [1, 4, 9, 9])],
            [_pb_node("Pad", "p", ["x", "pads"], ["y"], [_pb_attr_str("mode", "reflect")])],
            extra_initializers=[_pb_tensor_i64("pads", [0, 0, 2, 2, 0, 0, 2, 1])],
            opset=20,
        ),
        [("x", m19_pad4_ext)],
        [1, 4, 9, 9],
        bit_exact=True,
        max_abs_limit=0.0,
        rmse_limit=0.0,
        validate_hwx=True,
    )

    # Pad(reflect) fail-closed rejects
    run_and_record_reject(
        "M19 Pad(reflect) Reject pL >= W",
        _pb_model(
            "m19_pad_reflect_reject_pl_ge_w",
            [("x", [1, 4, 8])],
            [("y", [1, 4, 16])],
            [_pb_node("Pad", "p", ["x", "pads"], ["y"], [_pb_attr_str("mode", "reflect")])],
            extra_initializers=[_pb_tensor_i64("pads", [0, 0, 8, 0, 0, 0])],
            opset=20,
        ),
        expected_substr="Pad",
    )
    run_and_record_reject(
        "M19 Pad(reflect) Reject non-empty constant_value",
        _pb_model(
            "m19_pad_reflect_reject_cv",
            [("x", [1, 4, 8])],
            [("y", [1, 4, 9])],
            [_pb_node("Pad", "p", ["x", "pads", "cv"], ["y"], [_pb_attr_str("mode", "reflect")])],
            initializers=[("cv", _canon_ne_norm(np.array(1.0, dtype=np.float32)))],
            extra_initializers=[_pb_tensor_i64("pads", [0, 0, 1, 0, 0, 0])],
            opset=20,
        ),
        expected_substr="Pad",
    )
    run_and_record_reject(
        "M19 Pad Reject unsupported mode='edge'",
        _pb_model(
            "m19_pad_reject_edge",
            [("x", [1, 4, 8])],
            [("y", [1, 4, 10])],
            [_pb_node("Pad", "p", ["x", "pads"], ["y"], [_pb_attr_str("mode", "edge")])],
            extra_initializers=[_pb_tensor_i64("pads", [0, 0, 1, 0, 0, 1])],
            opset=20,
        ),
        expected_substr="Pad",
    )

    # 15c. Dilated 1D Conv (general, blocked-32 fast path, 9<=K<=16, depthwise, bias/nobias, SAME_UPPER/SAME_LOWER)
    m19_dconv_cases = [
        (
            "general_w12_k3_d3_bias",
            [1, 4, 12],
            [8, 4, 3],
            [1, 8, 12],
            True,
            [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("dilations", [3]), _pb_attr_ints("pads", [3, 3])],
        ),
        (
            "general_w12_k3_d3_nobias",
            [1, 4, 12],
            [8, 4, 3],
            [1, 8, 12],
            False,
            [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("dilations", [3]), _pb_attr_ints("pads", [3, 3])],
        ),
        (
            "fast32_w192_k3_d3",
            [1, 4, 192],
            [8, 4, 3],
            [1, 8, 192],
            True,
            [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("dilations", [3]), _pb_attr_ints("pads", [3, 3])],
        ),
        (
            "fast32_w160_k7_d5",
            [1, 4, 160],
            [8, 4, 7],
            [1, 8, 160],
            True,
            [_pb_attr_ints("kernel_shape", [7]), _pb_attr_ints("dilations", [5]), _pb_attr_ints("pads", [15, 15])],
        ),
        (
            "largek_w96_k11_d3_kokoro",
            [1, 4, 96],
            [8, 4, 11],
            [1, 8, 96],
            True,
            [_pb_attr_ints("kernel_shape", [11]), _pb_attr_ints("dilations", [3]), _pb_attr_ints("pads", [15, 15])],
        ),
        (
            "dw_g8_w18_k3_d3",
            [1, 8, 18],
            [8, 1, 3],
            [1, 8, 18],
            True,
            [
                _pb_attr_int("group", 8),
                _pb_attr_ints("kernel_shape", [3]),
                _pb_attr_ints("dilations", [3]),
                _pb_attr_ints("pads", [3, 3]),
            ],
        ),
        (
            "valid_w18_k3_d3",
            [1, 4, 18],
            [8, 4, 3],
            [1, 8, 12],
            False,
            [_pb_attr_ints("dilations", [3]), _pb_attr_str("auto_pad", "VALID")],
            None,
        ),
        # ORT's CPU Conv rejects dilation > 1 with auto_pad=SAME_{UPPER,LOWER}; compare Vane's
        # auto_pad lowering against ORT executing the exact equivalent explicit pads=[3, 3].
        (
            "same_upper_w18_k3_d3",
            [1, 4, 18],
            [8, 4, 3],
            [1, 8, 18],
            True,
            [_pb_attr_ints("dilations", [3]), _pb_attr_str("auto_pad", "SAME_UPPER")],
            [_pb_attr_ints("dilations", [3]), _pb_attr_ints("pads", [3, 3])],
        ),
        (
            "same_lower_w18_k3_d3",
            [1, 4, 18],
            [8, 4, 3],
            [1, 8, 18],
            False,
            [_pb_attr_ints("dilations", [3]), _pb_attr_str("auto_pad", "SAME_LOWER")],
            [_pb_attr_ints("dilations", [3]), _pb_attr_ints("pads", [3, 3])],
        ),
    ]
    for item in m19_dconv_cases:
        if len(item) == 6:
            tag, in_sh, w_sh, out_sh, with_bias, attrs = item
            ort_attrs = None
        else:
            tag, in_sh, w_sh, out_sh, with_bias, attrs, ort_attrs = item
        dc_x = _canon_ne_norm(rng.uniform(-1.0, 1.0, in_sh))
        dc_w = _canon_ne_norm(rng.uniform(-0.25, 0.25, w_sh))
        inits = [("w", dc_w)]
        ins = ["x", "w"]
        if with_bias:
            dc_b = _canon_ne_norm(rng.uniform(-0.2, 0.2, (out_sh[1],)))
            inits.append(("b", dc_b))
            ins.append("b")
        ort_ref_bytes = (
            _pb_model(
                f"m19_dconv1d_{tag}_ort_ref",
                [("x", in_sh)],
                [("y", out_sh)],
                [_pb_node("Conv", "dc", ins, ["y"], ort_attrs)],
                initializers=inits,
                opset=20,
            )
            if ort_attrs is not None
            else None
        )
        run_and_record(
            f"M19 Dilated Conv1D {tag} {in_sh}->{out_sh}",
            _pb_model(
                f"m19_dconv1d_{tag}",
                [("x", in_sh)],
                [("y", out_sh)],
                [_pb_node("Conv", "dc", ins, ["y"], attrs)],
                initializers=inits,
                opset=20,
            ),
            [("x", dc_x)],
            out_sh,
            # ARM64 ORT executes FP16 Conv with native FP16 FMA accumulation (vs x86_64 FP32
            # accumulation), reaching max_abs=0.004883 (rmse=5.6e-4) on 44-MAC K=11 dilated conv.
            max_abs_limit=1.2e-2,
            rmse_limit=2.5e-3,
            validate_hwx=True,
            ort_model_bytes=ort_ref_bytes,
        )

    # Dilated 1D Conv fail-closed reject (dilations = [0])
    run_and_record_reject(
        "M19 Dilated Conv1D Reject dilations=[0]",
        _pb_model(
            "m19_dconv1d_reject_d0",
            [("x", [1, 4, 12])],
            [("y", [1, 8, 12])],
            [_pb_node("Conv", "dc", ["x", "w"], ["y"], [_pb_attr_ints("dilations", [0])])],
            initializers=[("w", _canon_ne_norm(rng.uniform(-0.25, 0.25, (8, 4, 3))))],
            opset=20,
        ),
        expected_substr="dilation",
    )

    # 15d. Scalable ConvTranspose1D (Kokoro s=6 & s=10 blocked-32 flatten + chunked trBackNd qConvX=160>128)
    m19_ct1_cases = [
        (
            "kokoro_s6_k12_q64_fast32",
            [1, 4, 64],
            [4, 8, 12],
            [1, 8, 384],
            [_pb_attr_ints("strides", [6]), _pb_attr_ints("pads", [3, 3])],
        ),
        (
            "kokoro_s10_k20_q64_fast32",
            [1, 4, 64],
            [4, 8, 20],
            [1, 8, 640],
            [_pb_attr_ints("strides", [10]), _pb_attr_ints("pads", [5, 5])],
        ),
        (
            "chunked_trback_kfx10_s3_q160",
            [1, 4, 160],
            [4, 8, 30],
            [1, 8, 480],
            [_pb_attr_ints("strides", [3]), _pb_attr_ints("pads", [13, 14])],
        ),
    ]
    for tag, in_sh, w_sh, out_sh, attrs in m19_ct1_cases:
        ct_x = _canon_ne_norm(rng.uniform(-1.0, 1.0, in_sh))
        ct_w = _canon_ne_norm(rng.uniform(-0.2, 0.2, w_sh))
        ct_b = _canon_ne_norm(rng.uniform(-0.2, 0.2, (out_sh[1],)))
        run_and_record(
            f"M19 Scalable ConvTranspose1D {tag} {in_sh}->{out_sh}",
            _pb_model(
                f"m19_ct1d_{tag}",
                [("x", in_sh)],
                [("y", out_sh)],
                [_pb_node("ConvTranspose", "ct1d", ["x", "w", "b"], ["y"], attrs)],
                initializers=[("w", ct_w), ("b", ct_b)],
                opset=20,
            ),
            [("x", ct_x)],
            out_sh,
            # Match ARM64 ORT FP16 FMA headroom for 40-MAC ConvTranspose1D (chunked kfx=10).
            max_abs_limit=1.2e-2,
            rmse_limit=2.5e-3,
            validate_hwx=True,
        )

    # 15e. Multi-op ISTFTNet ResBlock chain:
    #      ConvTranspose1d(s=6) -> Snake1d(Mul+Sin+Pow2+Mul+Add)
    #      -> Dilated Conv1d(k=7,d=3) -> Dilated Conv1d(k=11,d=5)
    #      -> Pad(reflect,[1,0]) -> Conv1d(k=7)
    istft_x = _canon_ne_norm(rng.uniform(-1.0, 1.0, (1, 4, 10)))
    istft_alpha = _canon_ne_norm(rng.uniform(0.6, 1.8, (1, 8, 1)))
    istft_inv_alpha = _canon_ne_norm(1.0 / istft_alpha.astype(np.float32))
    istft_inits = [
        ("w_up", _canon_ne_norm(rng.uniform(-0.2, 0.2, (4, 8, 12)))),
        ("b_up", _canon_ne_norm(rng.uniform(-0.15, 0.15, (8,)))),
        ("alpha", istft_alpha),
        ("inv_alpha", istft_inv_alpha),
        ("two", _canon_ne_norm(np.array([2.0], dtype=np.float32))),
        ("w_d3", _canon_ne_norm(rng.uniform(-0.18, 0.18, (8, 8, 7)))),
        ("b_d3", _canon_ne_norm(rng.uniform(-0.15, 0.15, (8,)))),
        ("w_d5", _canon_ne_norm(rng.uniform(-0.15, 0.15, (8, 8, 11)))),
        ("b_d5", _canon_ne_norm(rng.uniform(-0.15, 0.15, (8,)))),
        ("w_out", _canon_ne_norm(rng.uniform(-0.18, 0.18, (4, 8, 7)))),
        ("b_out", _canon_ne_norm(rng.uniform(-0.15, 0.15, (4,)))),
    ]
    istft_nodes = [
        _pb_node(
            "ConvTranspose",
            "up",
            ["x", "w_up", "b_up"],
            ["h0"],
            [_pb_attr_ints("strides", [6]), _pb_attr_ints("pads", [3, 3])],
        ),
        _pb_node("Mul", "sn_m1", ["h0", "alpha"], ["sn1"]),
        _pb_node("Sin", "sn_sin", ["sn1"], ["sn2"]),
        _pb_node("Pow", "sn_p2", ["sn2", "two"], ["sn3"]),
        _pb_node("Mul", "sn_m2", ["sn3", "inv_alpha"], ["sn4"]),
        _pb_node("Add", "sn_add", ["h0", "sn4"], ["h1"]),
        _pb_node(
            "Conv",
            "dc_k7_d3",
            ["h1", "w_d3", "b_d3"],
            ["h2"],
            [_pb_attr_ints("kernel_shape", [7]), _pb_attr_ints("dilations", [3]), _pb_attr_ints("pads", [9, 9])],
        ),
        _pb_node(
            "Conv",
            "dc_k11_d5",
            ["h2", "w_d5", "b_d5"],
            ["h3"],
            [_pb_attr_ints("kernel_shape", [11]), _pb_attr_ints("dilations", [5]), _pb_attr_ints("pads", [25, 25])],
        ),
        _pb_node("Pad", "ref_pad", ["h3", "ref_pads"], ["h4"], [_pb_attr_str("mode", "reflect")]),
        _pb_node(
            "Conv",
            "conv_post",
            ["h4", "w_out", "b_out"],
            ["y"],
            [_pb_attr_ints("kernel_shape", [7]), _pb_attr_ints("strides", [1]), _pb_attr_ints("pads", [3, 2])],
        ),
    ]
    run_and_record(
        "M19 ISTFTNet ResBlock Chain (ConvT1D s=6 -> Snake1d -> Dilated Conv1D k=7,d=3 & k=11,d=5 -> Pad reflect -> Conv1D k=7)",
        _pb_model(
            "m19_istftnet_resblock_chain",
            [("x", [1, 4, 10])],
            [("y", [1, 4, 60])],
            istft_nodes,
            initializers=istft_inits,
            extra_initializers=[_pb_tensor_i64("ref_pads", [0, 0, 1, 0, 0, 0])],
            opset=20,
        ),
        [("x", istft_x)],
        [1, 4, 60],
        max_abs_limit=4e-2,
        rmse_limit=1.5e-2,
        validate_hwx=True,
    )

    print(f"\nORT differential tests: {len(results)} passed, 0 failed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
