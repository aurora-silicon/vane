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
  - Milestone 7.2 ops: Reshape (4D/3D/2D + row<->channel CLS bridges, int64_data & raw_data),
    Transpose (4D explicit, H>128 chunked, 3D, default reverse perm), Slice (opset >= 10,
    3D H=1 CLS extraction, negative indices/INT64_MAX/steps, optional axes/steps, 2D o0=1),
    Concat with static-const FP16 operands (3D H=1 axis=1 & 4D axis=3 W=197), dynamic batched
    MatMul (2D/3D/4D, fused trA & trB attention patterns, act x FP16 initializer), and
    const-operand Add/Sub/Mul/Div (uniform scalar fast path & constants.bin) + dynamic Div
  - Milestone 7.3 ops: Gelu (opset 20), Reciprocal, Sqrt, ReduceMean (opset < 18 attr &
    opset >= 18 input axes), Softmax (opset >= 13), LayerNormalization (opset >= 17), and
    an end-to-end compact single-input opset-20 1-block channels-first ViT fixture
"""

from __future__ import annotations

import argparse
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Iterable, List, Optional, Sequence, Tuple

import numpy as np
import onnxruntime as ort

ONNX_INT64 = 7
ONNX_FLOAT16 = 10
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


def run_vane(
    vane_bin: Path,
    model_path: Path,
    target: str,
    inputs: Sequence[np.ndarray],
    out_shape: Sequence[int],
    work_dir: Path,
    *,
    partition: Optional[str] = None,
) -> Tuple[np.ndarray, dict]:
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

    def resolve_stage_output(stage_name: str, out_idx: int) -> bytes:
        raw_out = stage_outputs[stage_name]
        st_m = stage_manifests[stage_name]
        outs_meta = st_m.get("outputs", [])
        if outs_meta:
            slot = outs_meta[out_idx]
            off = int(slot["offset"])
            nbytes = int(slot["bytes"])
            return raw_out[off : off + nbytes]
        assert out_idx == 0, f"stage {stage_name} missing outputs metadata for output {out_idx}"
        return raw_out

    for st_idx, st in enumerate(stages):
        st_name = st["name"]
        st_hwx = out_dir / st["hwx"]
        st_manifest_path = out_dir / st.get("manifest", "manifest.json")
        st_manifest = json.loads(st_manifest_path.read_text())
        stage_manifests[st_name] = st_manifest

        in_surfs_meta = [s for s in st_manifest.get("surfaces", []) if s.get("direction") == "input"]
        sim_cmd = [str(vane_bin), "sim-hwx", "--hwx", str(st_hwx)]
        for in_idx, src in enumerate(st["inputs"]):
            kind = src["from"]
            if kind == "input":
                payload = graph_in_bytes[int(src["index"])]
            elif kind == "const":
                off = int(src["offset"])
                nbytes = int(src["bytes"])
                payload = constants_bytes[off : off + nbytes]
            elif kind == "stage":
                payload = resolve_stage_output(src["stage"], int(src.get("output", 0)))
            elif kind == "packed":
                span = int(in_surfs_meta[in_idx]["span"])
                buf = bytearray(span)
                for slot in src["slots"]:
                    skind = slot["from"]
                    if skind == "input":
                        sbytes = graph_in_bytes[int(slot["index"])]
                    elif skind == "stage":
                        sbytes = resolve_stage_output(slot["stage"], int(slot.get("output", 0)))
                    else:
                        raise AssertionError(f"unsupported packed slot source: {slot}")
                    dst_off = int(slot["dst_offset"])
                    nbytes = int(slot["bytes"])
                    assert len(sbytes) == nbytes, f"packed slot length {len(sbytes)} != {nbytes}"
                    buf[dst_off : dst_off + nbytes] = sbytes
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
    assert len(chain_outs) == 1, f"expected 1 chain output, got {chain_outs}"
    final_bytes = resolve_stage_output(chain_outs[0]["stage"], int(chain_outs[0].get("output", 0)))
    return unpack_surface(final_bytes, out_shape), chain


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
    targets: Sequence[str] = ("h16", "h17"),
) -> str:
    with tempfile.TemporaryDirectory(prefix="vane_ort_diff_") as td:
        work = Path(td)
        if model_file is not None:
            mpath = model_file
        else:
            assert model_bytes is not None
            mpath = work / "model.onnx"
            mpath.write_bytes(model_bytes)

        ort_outs = run_ort(mpath, {k: v for k, v in feeds})
        assert len(ort_outs) == 1, f"{label}: expected 1 ORT output, got {len(ort_outs)}"
        ort_y = ort_outs[0]
        assert list(ort_y.shape) == list(out_shape), f"{label}: ORT shape {ort_y.shape} != {out_shape}"

        prev_y: Optional[np.ndarray] = None
        summary = ""
        for tgt in targets:
            vane_y, chain = run_vane(
                vane_bin, mpath, tgt, [v for _, v in feeds], out_shape, work, partition=partition
            )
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
            if prev_y is not None:
                if not np.array_equal(prev_y.view(np.uint16), vane_y.view(np.uint16)):
                    raise AssertionError(f"{label}: h16 vs h17 output mismatch")
            prev_y = vane_y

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
                        f"{label}/{tgt}: 0-ULP bit mismatch at {t}: vane=0x{int(au[t]):04x} ort=0x{int(bu[t]):04x}"
                    )
                neg_zero_canon = int(np.sum((au == 0x0000) & (bu == 0x8000)))
                summary = f"0 ULP bit-exact ({neg_zero_canon} -0.0->+0.0 canon)" if neg_zero_canon else "bit-exact (0 ULP)"
            else:
                if np.any(~np.isfinite(vane_y)) or np.any(~np.isfinite(ort_y)):
                    raise AssertionError(f"{label}/{tgt}: non-finite output detected")
                diff = np.abs(vane_y.astype(np.float32) - ort_y.astype(np.float32))
                max_abs = float(np.max(diff))
                rmse = float(np.sqrt(np.mean(diff * diff)))
                ulp = max_fp16_ulp(vane_y, ort_y)
                if max_ulp_limit is not None and ulp > max_ulp_limit:
                    raise AssertionError(f"{label}/{tgt}: max_ulp={ulp} > limit {max_ulp_limit} (max_abs={max_abs:.6g})")
                if max_abs_limit is not None and max_abs > max_abs_limit:
                    raise AssertionError(f"{label}/{tgt}: max_abs={max_abs:.6g} > limit {max_abs_limit} (rmse={rmse:.6g}, ulp={ulp})")
                if rmse_limit is not None and rmse > rmse_limit:
                    raise AssertionError(f"{label}/{tgt}: rmse={rmse:.6g} > limit {rmse_limit} (max_abs={max_abs:.6g})")
                if check_top1:
                    ort_top1 = int(np.argmax(ort_y))
                    vane_top1 = int(np.argmax(vane_y))
                    if ort_top1 != vane_top1:
                        raise AssertionError(f"{label}/{tgt}: top-1 mismatch vane={vane_top1} != ort={ort_top1}")
                    summary = f"max_abs={max_abs:.4g}, rmse={rmse:.4g}, max_ulp={ulp}, top1={vane_top1}"
                else:
                    summary = f"max_abs={max_abs:.4g}, rmse={rmse:.4g}, max_ulp={ulp}"
        return summary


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
        info = verify_case(
            f"Relu random+edges {shape}",
            vane_bin,
            m,
            None,
            [("x", x)],
            shape,
            bit_exact=True,
            expect_non_nan_flag=True,
        )
        record(f"Relu random+edges {shape}", info)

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
        info = verify_case(
            f"Sub {desc}",
            vane_bin,
            m,
            None,
            [("a", a), ("b", b)],
            y_sh,
            max_ulp_limit=1,
            expect_non_nan_flag=False,
        )
        record(f"Sub {desc}", info)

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
        info = verify_case(
            f"Add {desc}",
            vane_bin,
            m,
            None,
            [("a", a), ("b", b)],
            y_sh,
            max_ulp_limit=1,
            expect_non_nan_flag=False,
        )
        record(f"Add {desc}", info)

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
    info = verify_case(
        "Sub(a, Relu(b))",
        vane_bin,
        m_sub_relu,
        None,
        [("a", a), ("b", b)],
        sh,
        max_ulp_limit=1,
        expect_non_nan_flag=True,
    )
    record("Sub(a, Relu(b))", info)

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
        info = verify_case(
            f"Conv {desc}",
            vane_bin,
            m,
            None,
            [("x", x)],
            y_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )
        record(f"Conv {desc}", info)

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
    info = verify_case(
        "Residual Conv->Relu->Conv->Sub",
        vane_bin,
        m_res,
        None,
        [("x", x)],
        res_sh,
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )
    record("Residual Conv->Relu->Conv->Sub", info)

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
        info = verify_case(
            f"Clip {clip_desc}",
            vane_bin,
            m_clip,
            None,
            [("x", cx)],
            [1, 4, 4, 8],
            bit_exact=True,
            expect_non_nan_flag=True,
        )
        record(f"Clip {clip_desc}", info)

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
    info = verify_case(
        "MobileNetV2 InvRes (PW1x1+ReLU6->DW3x3+ReLU6->PW1x1->Add)",
        vane_bin,
        m_ir,
        None,
        [("x", ir_x)],
        ir_sh,
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )
    record("MobileNetV2 InvRes (PW1x1+ReLU6->DW3x3+ReLU6->PW1x1->Add)", info)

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
        info = verify_case(
            f"GlobalAveragePool {gap_desc}",
            vane_bin,
            m_gap,
            None,
            [("x", gx)],
            out_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=gap_non_nan,
        )
        record(f"GlobalAveragePool {gap_desc}", info)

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
    info = verify_case(
        "Conv1x1+ReLU6->GlobalAveragePool [1,8,7,7]->[1,16,1,1]",
        vane_bin,
        m_cg,
        None,
        [("x", cg_x)],
        [1, 16, 1, 1],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )
    record("Conv1x1+ReLU6->GlobalAveragePool [1,8,7,7]->[1,16,1,1]", info)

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
        info = verify_case(
            fl_desc,
            vane_bin,
            m_fl,
            None,
            [("x", fx)],
            out_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=False,
        )
        record(fl_desc, info)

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
    info = verify_case(
        "Conv1x1+ReLU6->GlobalAveragePool->Flatten [1,8,7,7]->[1,16]",
        vane_bin,
        m_cgf,
        None,
        [("x", cg_x)],
        [1, 16],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )
    record("Conv1x1+ReLU6->GlobalAveragePool->Flatten [1,8,7,7]->[1,16]", info)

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
        info = verify_case(
            g_desc,
            vane_bin,
            m_gm,
            None,
            [("x", gx)],
            [1, 10],
            max_abs_limit=1.5e-2,
            rmse_limit=4e-3,
            expect_non_nan_flag=True,
        )
        record(g_desc, info)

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
    info = verify_case(
        "MobileNetV2 head: Conv1x1+ReLU6->GAP->Flatten->Gemm [1,8,7,7]->[1,10]",
        vane_bin,
        m_head,
        None,
        [("x", cg_x)],
        [1, 10],
        max_abs_limit=2e-2,
        rmse_limit=5e-3,
        expect_non_nan_flag=True,
    )
    record("MobileNetV2 head: Conv1x1+ReLU6->GAP->Flatten->Gemm [1,8,7,7]->[1,10]", info)

    # ------------------------------------------------------------------
    # 3c. MaxPool & AveragePool (Milestone 5)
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
    info = verify_case(
        "MaxPool 3x3 s2 p1 all-negative + -0.0 [1,16,14,14]->[1,16,7,7]",
        vane_bin,
        m_mp33,
        None,
        [("x", mp_neg_x)],
        [1, 16, 7, 7],
        bit_exact=True,
        expect_non_nan_flag=False,
    )
    record("MaxPool 3x3 s2 p1 all-negative + -0.0 [1,16,14,14]->[1,16,7,7]", info)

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
    info = verify_case(
        "MaxPool 3x3 s1 asym pads=[1,0,0,1] [1,8,5,6]->[1,8,4,5]",
        vane_bin,
        m_mp_asym,
        None,
        [("x", mp_asym_x)],
        [1, 8, 4, 5],
        bit_exact=True,
        expect_non_nan_flag=False,
    )
    record("MaxPool 3x3 s1 asym pads=[1,0,0,1] [1,8,5,6]->[1,8,4,5]", info)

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
        info = verify_case(
            f"MaxPool 3x3 s2 auto_pad={auto_pad} [1,8,6,7]->[1,8,3,4]",
            vane_bin,
            m_mp_same,
            None,
            [("x", mp_same_x)],
            [1, 8, 3, 4],
            bit_exact=True,
            expect_non_nan_flag=False,
        )
        record(f"MaxPool 3x3 s2 auto_pad={auto_pad} [1,8,6,7]->[1,8,3,4]", info)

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
    info = verify_case(
        "MaxPool nePool 6x6 s2 p1 all-negative [1,8,12,12]->[1,8,5,5]",
        vane_bin,
        m_mp66,
        None,
        [("x", mp66_x)],
        [1, 8, 5, 5],
        bit_exact=True,
        expect_non_nan_flag=True,
    )
    record("MaxPool nePool 6x6 s2 p1 all-negative [1,8,12,12]->[1,8,5,5]", info)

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
    info = verify_case(
        "MaxPool 7x7 global valid [1,8,7,7]->[1,8,1,1]",
        vane_bin,
        m_mp77,
        None,
        [("x", mp77_x)],
        [1, 8, 1, 1],
        bit_exact=True,
        expect_non_nan_flag=False,
    )
    record("MaxPool 7x7 global valid [1,8,7,7]->[1,8,1,1]", info)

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
        info = verify_case(
            f"AveragePool 3x3 s2 p1 count_include_pad={cip} [1,16,14,14]->[1,16,7,7]",
            vane_bin,
            m_ap33,
            None,
            [("x", ap33_x)],
            [1, 16, 7, 7],
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=False,
        )
        record(f"AveragePool 3x3 s2 p1 count_include_pad={cip} [1,16,14,14]->[1,16,7,7]", info)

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
    info = verify_case(
        "AveragePool nePool 6x6 s2 p1 count_include_pad=1 [1,8,12,12]->[1,8,5,5]",
        vane_bin,
        m_ap66,
        None,
        [("x", ap66_x)],
        [1, 8, 5, 5],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )
    record("AveragePool nePool 6x6 s2 p1 count_include_pad=1 [1,8,12,12]->[1,8,5,5]", info)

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
    info = verify_case(
        "AveragePool 7x7 global valid [1,8,7,7]->[1,8,1,1]",
        vane_bin,
        m_ap77,
        None,
        [("x", ap77_x)],
        [1, 8, 1, 1],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=False,
    )
    record("AveragePool 7x7 global valid [1,8,7,7]->[1,8,1,1]", info)

    # ------------------------------------------------------------------
    # 3d. Milestone 6: Mul, Sigmoid, HardSigmoid, HardSwish, Concat, Pool ceil_mode=1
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
        info = verify_case(
            f"Mul {desc}",
            vane_bin,
            m_mul,
            None,
            [("a", a), ("b", b)],
            y_sh,
            max_ulp_limit=1,
            expect_non_nan_flag=False,
        )
        record(f"Mul {desc}", info)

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
        info = verify_case(
            f"Sigmoid {sig_desc}",
            vane_bin,
            m_sig,
            None,
            [("x", sx)],
            sig_sh,
            max_abs_limit=5e-3,
            rmse_limit=1.5e-3,
            expect_non_nan_flag=True,
        )
        record(f"Sigmoid {sig_desc}", info)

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
    info = verify_case(
        "Conv + Sigmoid (fused) [1,4,6,6]->[1,6,6,6]",
        vane_bin,
        m_conv_sig,
        None,
        [("x", act_cx)],
        [1, 6, 6, 6],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )
    record("Conv + Sigmoid (fused) [1,4,6,6]->[1,6,6,6]", info)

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
        info = verify_case(
            f"HardSigmoid {hs_desc}",
            vane_bin,
            m_hs,
            None,
            [("x", hx)],
            hs_sh,
            max_abs_limit=5e-3,
            rmse_limit=1.5e-3,
            expect_non_nan_flag=True,
        )
        record(f"HardSigmoid {hs_desc}", info)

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
        info = verify_case(
            f"{chs_desc} [1,4,6,6]->[1,6,6,6]",
            vane_bin,
            m_chs,
            None,
            [("x", act_cx)],
            [1, 6, 6, 6],
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )
        record(f"{chs_desc} [1,4,6,6]->[1,6,6,6]", info)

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
        info = verify_case(
            f"HardSwish {hsw_desc}",
            vane_bin,
            m_hsw,
            None,
            [("x", hsw_x)],
            hsw_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )
        record(f"HardSwish {hsw_desc}", info)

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
    info = verify_case(
        "Conv + HardSwish [1,4,6,6]->[1,6,6,6]",
        vane_bin,
        m_conv_hsw,
        None,
        [("x", act_cx)],
        [1, 6, 6, 6],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )
    record("Conv + HardSwish [1,4,6,6]->[1,6,6,6]", info)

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
        info = verify_case(
            f"Concat {cc_desc}",
            vane_bin,
            m_cc,
            None,
            cc_feeds,
            cc_out_sh,
            bit_exact=True,
        )
        record(f"Concat {cc_desc}", info)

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
    info = verify_case(
        "Concat 4-way Inception axis=1 [4,6,3,5]->18",
        vane_bin,
        m_inc4,
        None,
        [("x", inc4_x)],
        [1, sum(inc4_chs), 4, 6],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=True,
    )
    record("Concat 4-way Inception axis=1 [4,6,3,5]->18", info)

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
    info = verify_case(
        "MaxPool 3x3 s2 p0 ceil_mode=1 (ceil!=floor) [1,8,8,8]->[1,8,4,4]",
        vane_bin,
        m_mp_ceil,
        None,
        [("x", mp_ceil_x)],
        [1, 8, 4, 4],
        bit_exact=True,
        expect_non_nan_flag=False,
    )
    record("MaxPool 3x3 s2 p0 ceil_mode=1 (ceil!=floor) [1,8,8,8]->[1,8,4,4]", info)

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
    info = verify_case(
        "MaxPool 2x2 s2 p1 ceil_mode=1 (trailing-window clamp) [1,8,5,5]->[1,8,3,3]",
        vane_bin,
        m_mp_clamp,
        None,
        [("x", mp_clamp_x)],
        [1, 8, 3, 3],
        bit_exact=True,
        expect_non_nan_flag=False,
    )
    record("MaxPool 2x2 s2 p1 ceil_mode=1 (trailing-window clamp) [1,8,5,5]->[1,8,3,3]", info)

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
    info = verify_case(
        "AveragePool 3x3 s2 p0 ceil_mode=1 count_include_pad=0 [1,8,8,8]->[1,8,4,4]",
        vane_bin,
        m_ap_ceil,
        None,
        [("x", ap_ceil_x)],
        [1, 8, 4, 4],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_non_nan_flag=False,
    )
    record("AveragePool 3x3 s2 p0 ceil_mode=1 count_include_pad=0 [1,8,8,8]->[1,8,4,4]", info)

    # ------------------------------------------------------------------
    # 4. Real Pinned Models: relu, dncnn20, mobilenetv2_compact, resnet18_compact,
    #    mobilenet_v3_compact, inception_compact
    # ------------------------------------------------------------------
    relu_model = repo_root / "tests" / "models" / "relu_fp16.onnx"
    relu_x = rng.uniform(-10.0, 10.0, size=(1, 16, 8, 8)).astype("<f2")
    relu_bits = relu_x.view(np.uint16).copy()
    relu_bits.reshape(-1)[: len(edge_bits)] = edge_bits
    relu_x = relu_bits.view("<f2")
    info = verify_case(
        "Pinned tests/models/relu_fp16.onnx",
        vane_bin,
        None,
        relu_model,
        [("x", relu_x)],
        [1, 16, 8, 8],
        bit_exact=True,
        expect_non_nan_flag=True,
    )
    record("Pinned tests/models/relu_fp16.onnx", info)

    dncnn_model = repo_root / "tests" / "models" / "dncnn20_fp16.onnx"
    for s_idx in range(3):
        dx = rng.uniform(0.0, 1.0, size=(1, 3, 32, 32)).astype("<f2")
        info = verify_case(
            f"Pinned tests/models/dncnn20_fp16.onnx (seed {s_idx})",
            vane_bin,
            None,
            dncnn_model,
            [("x", dx)],
            [1, 3, 32, 32],
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            expect_non_nan_flag=True,
        )
        record(f"Pinned tests/models/dncnn20_fp16.onnx (seed {s_idx})", info)

    mbv2_model = repo_root / "tests" / "models" / "mobilenetv2_compact_fp16.onnx"
    for s_idx in range(3):
        mx = rng.uniform(-1.0, 1.0, size=(1, 3, 28, 28)).astype("<f2")
        info = verify_case(
            f"Pinned tests/models/mobilenetv2_compact_fp16.onnx (seed {s_idx})",
            vane_bin,
            None,
            mbv2_model,
            [("x", mx)],
            [1, 16],
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            expect_non_nan_flag=True,
        )
        record(f"Pinned tests/models/mobilenetv2_compact_fp16.onnx (seed {s_idx})", info)

    rn18_model = repo_root / "tests" / "models" / "resnet18_compact_fp16.onnx"
    for s_idx in range(2):
        rx = rng.uniform(-1.0, 1.0, size=(1, 3, 224, 224)).astype("<f2")
        info = verify_case(
            f"Pinned tests/models/resnet18_compact_fp16.onnx (seed {s_idx})",
            vane_bin,
            None,
            rn18_model,
            [("x", rx)],
            [1, 16],
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            check_top1=True,
            expect_non_nan_flag=True,
        )
        record(f"Pinned tests/models/resnet18_compact_fp16.onnx (seed {s_idx})", info)

    mv3_model = repo_root / "tests" / "models" / "mobilenet_v3_compact_fp16.onnx"
    for s_idx in range(3):
        vx = rng.uniform(-1.0, 1.0, size=(1, 3, 16, 16)).astype("<f2")
        info = verify_case(
            f"Pinned tests/models/mobilenet_v3_compact_fp16.onnx (seed {s_idx})",
            vane_bin,
            None,
            mv3_model,
            [("x", vx)],
            [1, 10],
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            check_top1=True,
            expect_non_nan_flag=True,
        )
        record(f"Pinned tests/models/mobilenet_v3_compact_fp16.onnx (seed {s_idx})", info)

    inc_model = repo_root / "tests" / "models" / "inception_compact_fp16.onnx"
    for s_idx in range(3):
        ix = rng.uniform(-1.0, 1.0, size=(1, 3, 16, 16)).astype("<f2")
        info = verify_case(
            f"Pinned tests/models/inception_compact_fp16.onnx (seed {s_idx})",
            vane_bin,
            None,
            inc_model,
            [("x", ix)],
            [1, 10],
            max_abs_limit=2e-2,
            rmse_limit=5e-3,
            check_top1=True,
            expect_non_nan_flag=True,
        )
        record(f"Pinned tests/models/inception_compact_fp16.onnx (seed {s_idx})", info)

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
        info = verify_case(
            f"2D Dynamic Gemm {dg_desc}",
            vane_bin,
            m_dg,
            None,
            [("a", dg_a), ("b", dg_b)],
            [m_dim, n_dim],
            max_abs_limit=1.5e-2,
            rmse_limit=4e-3,
            expect_non_nan_flag=True,
        )
        record(f"2D Dynamic Gemm {dg_desc}", info)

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
    info = verify_case(
        "2D Dynamic Gemm->Relu [4,8]@[8,16] alpha=0.03125",
        vane_bin,
        m_dgr,
        None,
        [("a", dgr_a), ("b", dgr_b)],
        [4, 16],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
        expect_non_nan_flag=True,
    )
    record("2D Dynamic Gemm->Relu [4,8]@[8,16] alpha=0.03125", info)

    # ------------------------------------------------------------------
    # 6. Milestone 7.2: Reshape, Transpose, Slice, Concat (static-const),
    #    Dynamic Batched MatMul (2D/3D/4D + fused trA/trB), Const Binary & Div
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
        info = verify_case(
            f"M7.2 Reshape 4D<->3D<->2D ({enc_tag})",
            vane_bin,
            m_rsh,
            None,
            [("x", rx)],
            [1, 4, 2, 8],
            bit_exact=True,
        )
        record(f"M7.2 Reshape 4D<->3D<->2D ({enc_tag})", info)

    r42_x = _canon_ne_norm(rng.uniform(-6.0, 6.0, size=(1, 4, 2, 8)))
    m_r42 = _pb_model(
        "reshape_4d_to_2d",
        [("x", [1, 4, 2, 8])],
        [("y", [8, 8])],
        [_pb_node("Reshape", "r0", ["x", "sh"], ["y"])],
        extra_initializers=[_pb_tensor_i64("sh", [8, -1])],
    )
    info = verify_case(
        "M7.2 Reshape 4D->2D [1,4,2,8]->[8,8]",
        vane_bin,
        m_r42,
        None,
        [("x", r42_x)],
        [8, 8],
        bit_exact=True,
    )
    record("M7.2 Reshape 4D->2D [1,4,2,8]->[8,8]", info)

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
        info = verify_case(
            f"M7.2 Reshape {br_desc}",
            vane_bin,
            m_br,
            None,
            [("x", bx)],
            out_sh,
            bit_exact=True,
        )
        record(f"M7.2 Reshape {br_desc}", info)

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
        info = verify_case(
            f"M7.2 Transpose {tr_desc}",
            vane_bin,
            m_tr,
            None,
            [("x", tx)],
            tr_out,
            bit_exact=True,
        )
        record(f"M7.2 Transpose {tr_desc}", info)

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
    info = verify_case(
        "M7.2 Slice opset13 3D H=1 CLS [1,16,32]->[1,1,32]",
        vane_bin,
        m_sl_cls,
        None,
        [("x", sl_cls_x)],
        [1, 1, 32],
        bit_exact=True,
    )
    record("M7.2 Slice opset13 3D H=1 CLS [1,16,32]->[1,1,32]", info)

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
    info = verify_case(
        "M7.2 Slice opset13 4D neg/INT64_MAX/step2 [1,4,6,96]->[1,4,2,32]",
        vane_bin,
        m_sl_neg,
        None,
        [("x", sl_neg_x)],
        [1, 4, 2, 32],
        bit_exact=True,
    )
    record("M7.2 Slice opset13 4D neg/INT64_MAX/step2 [1,4,6,96]->[1,4,2,32]", info)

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
    info = verify_case(
        "M7.2 Slice opset13 3-input opt axes/steps [1,12,16]->[1,8,16]",
        vane_bin,
        m_sl_opt,
        None,
        [("x", sl_opt_x)],
        [1, 8, 16],
        bit_exact=True,
    )
    record("M7.2 Slice opset13 3-input opt axes/steps [1,12,16]->[1,8,16]", info)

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
    info = verify_case(
        "M7.2 Slice opset13 2D o0=1 [4,16]->[1,16]",
        vane_bin,
        m_sl_2d,
        None,
        [("x", sl_2d_x)],
        [1, 16],
        bit_exact=True,
    )
    record("M7.2 Slice opset13 2D o0=1 [4,16]->[1,16]", info)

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
    info = verify_case(
        "M7.2 Concat 3D H=1 axis=1 static cls_token [1,1,32]+[1,15,32]->[1,16,32]",
        vane_bin,
        m_cc_cls3d,
        None,
        [("x", cls3d_x)],
        [1, 16, 32],
        bit_exact=True,
        expect_constants=True,
    )
    record("M7.2 Concat 3D H=1 axis=1 static cls_token [1,1,32]+[1,15,32]->[1,16,32]", info)

    cls4d_const = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 16, 1, 1)))
    cls4d_x = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=(1, 16, 1, 196)))
    m_cc_cls4d = _pb_model(
        "concat_4d_w197_const",
        [("x", [1, 16, 1, 196])],
        [("y", [1, 16, 1, 197])],
        [_pb_node("Concat", "cat0", ["cls_token", "x"], ["y"], [_pb_attr_int("axis", 3)])],
        initializers=[("cls_token", cls4d_const)],
    )
    info = verify_case(
        "M7.2 Concat 4D axis=3 static cls_token W=197 [1,16,1,1]+[1,16,1,196]->[1,16,1,197]",
        vane_bin,
        m_cc_cls4d,
        None,
        [("x", cls4d_x)],
        [1, 16, 1, 197],
        bit_exact=True,
        expect_constants=True,
    )
    record("M7.2 Concat 4D axis=3 static cls_token W=197 [1,16,1,1]+[1,16,1,196]->[1,16,1,197]", info)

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
        info = verify_case(
            f"M7.2 MatMul {mm_desc}",
            vane_bin,
            m_mm,
            None,
            [("a", ma), ("b", mb)],
            y_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
        )
        record(f"M7.2 MatMul {mm_desc}", info)

    mm_init_x = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(1, 8, 16)))
    mm_init_w = _canon_ne_norm(rng.uniform(-0.5, 0.5, size=(16, 32)))
    m_mm_init = _pb_model(
        "matmul_3d_act_init",
        [("x", [1, 8, 16])],
        [("y", [1, 8, 32])],
        [_pb_node("MatMul", "mm0", ["x", "w"], ["y"])],
        initializers=[("w", mm_init_w)],
    )
    info = verify_case(
        "M7.2 MatMul 3D act x FP16 init [1,8,16]@[16,32]",
        vane_bin,
        m_mm_init,
        None,
        [("x", mm_init_x)],
        [1, 8, 32],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
        expect_constants=True,
    )
    record("M7.2 MatMul 3D act x FP16 init [1,8,16]@[16,32]", info)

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
    info = verify_case(
        "M7.2 MatMul 4D Q@Transpose(K) (fused trB) [1,3,16,64]->[1,3,16,16]",
        vane_bin,
        m_qkt,
        None,
        [("q", qk_q), ("k", qk_k)],
        [1, 3, 16, 16],
        max_abs_limit=1.5e-2,
        rmse_limit=4e-3,
    )
    record("M7.2 MatMul 4D Q@Transpose(K) (fused trB) [1,3,16,64]->[1,3,16,16]", info)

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
    info = verify_case(
        "M7.2 MatMul 4D Transpose(Q)@K (fused trA) [1,3,8,17]->[1,3,17,17]",
        vane_bin,
        m_qtk,
        None,
        [("q", qt_q), ("k", qt_k)],
        [1, 3, 17, 17],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )
    record("M7.2 MatMul 4D Transpose(Q)@K (fused trA) [1,3,8,17]->[1,3,17,17]", info)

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
        info = verify_case(
            f"M7.2 {desc}",
            vane_bin,
            m_sc,
            None,
            [("x", sc_x)],
            [1, 3, 16, 16],
            max_ulp_limit=1,
            expect_constants=False,
        )
        record(f"M7.2 {desc}", info)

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
        info = verify_case(
            f"M7.2 Const Add {order_tag} [1,32,1,16]",
            vane_bin,
            m_pos,
            None,
            [("x", pos_x)],
            [1, 32, 1, 16],
            max_ulp_limit=1,
            expect_constants=True,
        )
        record(f"M7.2 Const Add {order_tag} [1,32,1,16]", info)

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
        info = verify_case(
            f"M7.2 Const channel {op_name} ({order_tag}) [1,16,1,16]",
            vane_bin,
            m_ch,
            None,
            [("x", x_arr)],
            [1, 16, 1, 16],
            expect_constants=True,
            **tol_kw,
        )
        record(f"M7.2 Const channel {op_name} ({order_tag}) [1,16,1,16]", info)

    for div_desc, div_sh in (("4D [1,4,8,8]", [1, 4, 8, 8]), ("2D [4,8]", [4, 8])):
        da = _canon_ne_norm(rng.uniform(-4.0, 4.0, size=div_sh))
        db = _canon_ne_norm(rng.uniform(0.5, 4.0, size=div_sh))
        m_div = _pb_model(
            "div_act_act",
            [("a", div_sh), ("b", div_sh)],
            [("y", div_sh)],
            [_pb_node("Div", "d0", ["a", "b"], ["y"])],
        )
        info = verify_case(
            f"M7.2 Dynamic Div {div_desc}",
            vane_bin,
            m_div,
            None,
            [("a", da), ("b", db)],
            div_sh,
            max_abs_limit=1.5e-2,
            rmse_limit=4e-3,
        )
        record(f"M7.2 Dynamic Div {div_desc}", info)

    # ------------------------------------------------------------------
    # 7. Milestone 7.3: Gelu, Reciprocal, Sqrt, ReduceMean, Softmax,
    #    LayerNormalization, and 1-Block Channels-First ViT Fixture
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
        info = verify_case(
            f"M7.3 Gelu opset20 {g_desc}",
            vane_bin,
            m_gelu,
            None,
            [("x", gx)],
            g_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
            expect_non_nan_flag=True,
        )
        record(f"M7.3 Gelu opset20 {g_desc}", info)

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
            info = verify_case(
                f"M7.3 {op_name} {u_desc}",
                vane_bin,
                m_u,
                None,
                [("x", ux)],
                u_sh,
                max_abs_limit=1e-2,
                rmse_limit=3e-3,
                expect_non_nan_flag=True,
            )
            record(f"M7.3 {op_name} {u_desc}", info)

    # 7c. ReduceMean (opset 13 attr axes & opset 18 input axes: ViT channel, spatial keepdims=1/0, 3D)
    rm_vit_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 192, 1, 16)))
    m_rm13 = _pb_model(
        "rm_vit_op13",
        [("x", [1, 192, 1, 16])],
        [("y", [1, 1, 1, 16])],
        [_pb_node("ReduceMean", "rm0", ["x"], ["y"], [_pb_attr_ints("axes", [1]), _pb_attr_int("keepdims", 1)])],
        opset=13,
    )
    info = verify_case(
        "M7.3 ReduceMean opset13 attr axes=[1] ViT [1,192,1,16]->[1,1,1,16]",
        vane_bin,
        m_rm13,
        None,
        [("x", rm_vit_x)],
        [1, 1, 1, 16],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )
    record("M7.3 ReduceMean opset13 attr axes=[1] ViT [1,192,1,16]->[1,1,1,16]", info)

    m_rm18 = _pb_model(
        "rm_vit_op18",
        [("x", [1, 192, 1, 16])],
        [("y", [1, 1, 1, 16])],
        [_pb_node("ReduceMean", "rm0", ["x", "axes"], ["y"], [_pb_attr_int("keepdims", 1)])],
        opset=18,
        extra_initializers=[_pb_tensor_i64("axes", [1])],
    )
    info = verify_case(
        "M7.3 ReduceMean opset18 input axes=[1] ViT [1,192,1,16]->[1,1,1,16]",
        vane_bin,
        m_rm18,
        None,
        [("x", rm_vit_x)],
        [1, 1, 1, 16],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )
    record("M7.3 ReduceMean opset18 input axes=[1] ViT [1,192,1,16]->[1,1,1,16]", info)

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
        info = verify_case(
            f"M7.3 ReduceMean opset18 spatial axes=[2,3] keepdims={kd} -> {out_sh}",
            vane_bin,
            m_rm_sp,
            None,
            [("x", rm_sp_x)],
            out_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
        )
        record(f"M7.3 ReduceMean opset18 spatial axes=[2,3] keepdims={kd} -> {out_sh}", info)

    rm_3d_x = _canon_ne_norm(rng.uniform(-2.0, 2.0, size=(1, 16, 32)))
    m_rm3d = _pb_model(
        "rm_3d_op18",
        [("x", [1, 16, 32])],
        [("y", [1, 16, 1])],
        [_pb_node("ReduceMean", "rm0", ["x", "axes"], ["y"], [_pb_attr_int("keepdims", 1)])],
        opset=18,
        extra_initializers=[_pb_tensor_i64("axes", [-1])],
    )
    info = verify_case(
        "M7.3 ReduceMean opset18 3D axes=[-1] [1,16,32]->[1,16,1]",
        vane_bin,
        m_rm3d,
        None,
        [("x", rm_3d_x)],
        [1, 16, 1],
        max_abs_limit=1e-2,
        rmse_limit=3e-3,
    )
    record("M7.3 ReduceMean opset18 3D axes=[-1] [1,16,32]->[1,16,1]", info)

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
        info = verify_case(
            f"M7.3 Softmax {sm_desc}",
            vane_bin,
            m_sm,
            None,
            [("x", smx)],
            sm_sh,
            max_abs_limit=1e-2,
            rmse_limit=3e-3,
        )
        record(f"M7.3 Softmax {sm_desc}", info)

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
        info = verify_case(
            f"M7.3 LayerNormalization {ln_desc}",
            vane_bin,
            m_ln,
            None,
            [("x", ln_x)],
            [1, 16, 32],
            max_abs_limit=2.5e-2,
            rmse_limit=8e-3,
            expect_constants=True,
        )
        record(f"M7.3 LayerNormalization {ln_desc}", info)

    # 7f. End-to-end compact single-input opset-20 1-block channels-first ViT fixture
    #     [1, 3, 16, 16] -> 2x Conv(2x2, s=2) -> [1, 24, 4, 4] -> 4x Slice H -> Concat(cls, axis=3)
    #     -> [1, 24, 1, 17] -> Add(pos_embed) -> LN1 -> MHSA(3x8, fused Q^T@K, Softmax) -> Res1
    #     -> LN2 -> MLP(24->48->Gelu->24) -> Res2 -> Final LN -> Slice CLS -> Reshape -> Gemm [1, 10]
    vit_inits: List[Tuple[str, np.ndarray]] = []
    vit_i64: List[bytes] = [
        _pb_tensor_i64("axes_ch1", [1]),
        _pb_tensor_i64("slice_ax_h", [2]),
        _pb_tensor_i64("slice_ax_w", [3]),
        _pb_tensor_i64("slice_step1", [1]),
        _pb_tensor_i64("sh_heads", [1, 3, 8, 17]),
        _pb_tensor_i64("sh_flat", [1, 24, 1, 17]),
        _pb_tensor_i64("sh_cls_2d", [1, 24]),
    ] + [_pb_tensor_i64(f"idx_{i}", [i]) for i in range(5)]
    vit_nodes: List[bytes] = []

    vit_inits += [
        ("ln_eps", _canon_ne_norm(np.array([1e-3], dtype="<f2"))),
        ("qk_scale", _canon_ne_norm(np.array([8.0 ** -0.5], dtype="<f2"))),
        ("patch_w1", _canon_ne_norm(rng.uniform(-0.35, 0.35, size=(12, 3, 2, 2)))),
        ("patch_b1", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(12,)))),
        ("patch_w2", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(24, 12, 2, 2)))),
        ("patch_b2", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(24,)))),
        ("cls_token", _canon_ne_norm(rng.uniform(-0.3, 0.3, size=(1, 24, 1, 1)))),
        ("pos_embed", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(1, 24, 1, 17)))),
    ]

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

    def _emit_cf_ln(pfx: str, inp: str, out: str) -> None:
        g_nm, b_nm = f"{pfx}_g", f"{pfx}_b"
        vit_inits.append((g_nm, _canon_ne_norm(rng.uniform(0.8, 1.2, size=(1, 24, 1, 1)))))
        vit_inits.append((b_nm, _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(1, 24, 1, 1)))))
        vit_nodes.extend([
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

    vit_nodes.append(_pb_node("Conv", "p1", ["input", "patch_w1", "patch_b1"], ["ps1"], conv2x2_attrs))
    vit_nodes.append(_pb_node("Conv", "p2", ["ps1", "patch_w2", "patch_b2"], ["pgrid"], conv2x2_attrs))
    row_names = []
    for r in range(4):
        rn = f"prow_{r}"
        vit_nodes.append(_pb_node("Slice", f"psl_{r}", ["pgrid", f"idx_{r}", f"idx_{r + 1}", "slice_ax_h", "slice_step1"], [rn]))
        row_names.append(rn)
    vit_nodes.append(_pb_node("Concat", "cat_cls", ["cls_token"] + row_names, ["tok0"], [_pb_attr_int("axis", 3)]))
    vit_nodes.append(_pb_node("Add", "add_pos", ["tok0", "pos_embed"], ["x0"]))

    _emit_cf_ln("ln1", "x0", "ln1_out")
    for tag in ("q", "k", "v"):
        vit_inits.append((f"w_{tag}", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(24, 24, 1, 1)))))
        vit_inits.append((f"b_{tag}", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(24,)))))
        vit_nodes.append(_pb_node("Conv", f"c_{tag}", ["ln1_out", f"w_{tag}", f"b_{tag}"], [f"{tag}_p"], conv1x1_attrs))
        vit_nodes.append(_pb_node("Reshape", f"r_{tag}", [f"{tag}_p", "sh_heads"], [f"{tag}_h"]))

    vit_nodes.extend([
        _pb_node("Transpose", "tr_q", ["q_h"], ["q_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "mm_qk", ["q_t", "k_h"], ["qk"]),
        _pb_node("Mul", "sc_qk", ["qk", "qk_scale"], ["qks"]),
        _pb_node("Softmax", "sm_attn", ["qks"], ["attn"], [_pb_attr_int("axis", -1)]),
        _pb_node("Transpose", "tr_v", ["v_h"], ["v_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("MatMul", "mm_av", ["attn", "v_t"], ["av_t"]),
        _pb_node("Transpose", "tr_av", ["av_t"], ["av_h"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "r_av", ["av_h", "sh_flat"], ["av_flat"]),
    ])
    vit_inits += [
        ("w_out", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(24, 24, 1, 1)))),
        ("b_out", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(24,)))),
        ("w_fc1", _canon_ne_norm(rng.uniform(-0.25, 0.25, size=(48, 24, 1, 1)))),
        ("b_fc1", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(48,)))),
        ("w_fc2", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(24, 48, 1, 1)))),
        ("b_fc2", _canon_ne_norm(rng.uniform(-0.1, 0.1, size=(24,)))),
        ("w_head", _canon_ne_norm(rng.uniform(-0.3, 0.3, size=(10, 24)))),
        ("b_head", _canon_ne_norm(rng.uniform(-0.2, 0.2, size=(10,)))),
    ]
    vit_nodes.append(_pb_node("Conv", "c_out", ["av_flat", "w_out", "b_out"], ["attn_out"], conv1x1_attrs))
    vit_nodes.append(_pb_node("Add", "res1", ["x0", "attn_out"], ["x1"]))

    _emit_cf_ln("ln2", "x1", "ln2_out")
    vit_nodes.extend([
        _pb_node("Conv", "fc1", ["ln2_out", "w_fc1", "b_fc1"], ["m1"], conv1x1_attrs),
        _pb_node("Gelu", "gelu", ["m1"], ["m2"]),
        _pb_node("Conv", "fc2", ["m2", "w_fc2", "b_fc2"], ["mout"], conv1x1_attrs),
        _pb_node("Add", "res2", ["x1", "mout"], ["x2"]),
    ])
    _emit_cf_ln("lnf", "x2", "lnf_out")
    vit_nodes.extend([
        _pb_node("Slice", "sl_cls", ["lnf_out", "idx_0", "idx_1", "slice_ax_w", "slice_step1"], ["cls_4d"]),
        _pb_node("Reshape", "r_cls", ["cls_4d", "sh_cls_2d"], ["cls_2d"]),
        _pb_node("Gemm", "head", ["cls_2d", "w_head", "b_head"], ["logits"], [_pb_attr_int("transB", 1)]),
    ])

    m_vit1 = _pb_model(
        "vit_1block_cf_opset20",
        [("input", [1, 3, 16, 16])],
        [("logits", [1, 10])],
        vit_nodes,
        initializers=vit_inits,
        opset=20,
        extra_initializers=vit_i64,
    )
    for part_mode, part_tag in ((None, "1-stage"), ("2", "2-stage partition")):
        vx = _canon_ne_norm(rng.uniform(-1.0, 1.0, size=(1, 3, 16, 16)))
        info = verify_case(
            f"M7.3 Compact 1-Block Channels-First ViT [1,3,16,16]->[1,10] ({part_tag})",
            vane_bin,
            m_vit1,
            None,
            [("input", vx)],
            [1, 10],
            max_abs_limit=4e-2,
            rmse_limit=1.5e-2,
            check_top1=True,
            expect_constants=True,
            partition=part_mode,
        )
        record(f"M7.3 Compact 1-Block Channels-First ViT [1,3,16,16]->[1,10] ({part_tag})", info)

    print(f"\nORT differential tests: {len(results)} passed, 0 failed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
