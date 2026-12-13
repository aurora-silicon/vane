#!/usr/bin/env python3
"""Randomized ONNX Runtime (ORT) differential tests for Vane's v3 E2E pipeline.

Cross-checks Vane's compiled + formally verified HWX execution (`vane compile-onnx`
-> `vane sim-hwx`, which is proved bit-equal to `Vane.Spec.evalOnnxBytes` by
`Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`) against ONNX Runtime
(`CPUExecutionProvider`) on the declared valid FP16 input domain for every
supported Milestone 2 operator and real pinned model:
  - Relu (0 ULP bit-exact on all non-NaN FP16 values incl. -0.0, subnormals, +-Inf)
  - Sub (same-shape & NumPy broadcast, <= 1 ULP vs IEEE-754 RNE ORT on finite inputs)
  - Conv (dense 1x1, dense 3x3, depthwise 3x3, bias/no-bias, NOTSET/VALID/
          SAME_UPPER/SAME_LOWER, strides (1,1)/(2,2)/(1,2), plus Conv->Relu->Sub)
  - Real pinned models: tests/models/relu_fp16.onnx (0 ULP) and
    tests/models/dncnn20_fp16.onnx (multi-seed FP16 parity vs ORT)
"""

from __future__ import annotations

import argparse
import json
import os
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
    arr16 = np.ascontiguousarray(arr, dtype="<f2")
    parts = [_field_varint(1, int(d)) for d in arr16.shape]
    parts.append(_field_varint(2, ONNX_FLOAT16))
    parts.append(_field_str(8, name))
    parts.append(_field_bytes(9, arr16.tobytes()))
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
        return sh[0], sh[1], sh[2]
    if len(sh) == 2:
        return 1, sh[0], sh[1]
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
                summary = f"max_abs={max_abs:.4g}, rmse={rmse:.4g}, max_ulp={ulp}"
        return summary


def main() -> int:
    ap = argparse.ArgumentParser(description="ORT differential tests for Vane Milestone 2")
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
    # 4. Real Pinned Models: relu_fp16.onnx & dncnn20_fp16.onnx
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

    print(f"\nORT differential tests: {len(results)} passed, 0 failed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
