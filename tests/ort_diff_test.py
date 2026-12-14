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
) -> bytes:
    g_parts = [_field_bytes(1, nd) for nd in nodes]
    g_parts.append(_field_str(2, graph_name))
    g_parts += [_field_bytes(5, _pb_tensor_fp16(nm, arr)) for nm, arr in initializers]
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
    res = subprocess.run(compile_cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"vane compile-onnx failed ({target}):\n{res.stderr}\n{res.stdout}")

    chain = json.loads((out_dir / "chain.json").read_text())
    if chain.get("version") != 2 or chain.get("verification") != "semantic":
        raise AssertionError(f"unexpected chain.json metadata: {chain}")

    sim_cmd = [str(vane_bin), "sim-hwx", "--hwx", str(out_dir / "program.hwx")]
    for idx, arr in enumerate(inputs):
        in_path = work_dir / f"in_{target}_{idx}.bin"
        in_path.write_bytes(pack_surface(arr))
        sim_cmd += ["--input", str(in_path)]
    out_path = work_dir / f"out_{target}.bin"
    sim_cmd += ["--out", str(out_path)]

    res2 = subprocess.run(sim_cmd, capture_output=True, text=True)
    if res2.returncode != 0:
        raise RuntimeError(f"vane sim-hwx failed ({target}):\n{res2.stderr}\n{res2.stdout}")

    return unpack_surface(out_path.read_bytes(), out_shape), chain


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
            vane_y, chain = run_vane(vane_bin, mpath, tgt, [v for _, v in feeds], out_shape, work)
            if expect_non_nan_flag is not None:
                got_flag = bool(chain.get("requires_non_nan_inputs"))
                if got_flag != expect_non_nan_flag:
                    raise AssertionError(
                        f"{label}/{tgt}: requires_non_nan_inputs={got_flag}, expected {expect_non_nan_flag}"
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

    print(f"\nORT differential tests: {len(results)} passed, 0 failed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
