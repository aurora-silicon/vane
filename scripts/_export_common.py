# SPDX-License-Identifier: MIT
"""Shared ONNX protobuf, quantization, safetensors, and Vane compile helpers.

Imported by both `scripts/export_llm_decoder.py` and `scripts/export_whisper.py`.
Dependencies: Python 3 stdlib + NumPy only (optional `huggingface_hub` for
cached downloads, falling back to `urllib.request`).
"""

from __future__ import annotations

import json
import os
import shutil
import struct
import subprocess
import tempfile
import time
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

ONNX_UINT8 = 2
ONNX_INT8 = 3
ONNX_INT64 = 7
ONNX_FLOAT16 = 10
ONNX_UINT4 = 21
ONNX_INT4 = 22

INT4_CLIP_CHOICES = ("max", "mse")
INT4_MSE_ALPHA_MIN = 0.70
INT4_MSE_GRID_POINTS = 11
DEFAULT_MASK_VALUE = -1000.0


# ============================================================================
# Minimal Self-Contained ONNX Protobuf Encoder (IR v9)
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
    dims_pb = b"".join(_field_bytes(1, _field_varint(1, int(d))) for d in shape)
    tensor_type = _field_varint(1, ONNX_FLOAT16) + _field_bytes(2, dims_pb)
    type_proto = _field_bytes(1, tensor_type)
    return _field_str(1, name) + _field_bytes(2, type_proto)


def _pb_tensor_raw(name: str, data_type: int, dims: Sequence[int], raw: bytes) -> bytes:
    parts = [_field_varint(1, int(d)) for d in dims]
    parts.append(_field_varint(2, data_type))
    parts.append(_field_str(8, name))
    parts.append(_field_bytes(9, raw))
    return b"".join(parts)


def _pb_tensor_fp16(name: str, arr: np.ndarray) -> bytes:
    arr16 = np.ascontiguousarray(arr, dtype="<f2")
    return _pb_tensor_raw(name, ONNX_FLOAT16, arr16.shape, arr16.tobytes(order="C"))


def _pb_tensor_i64(name: str, vals: Sequence[int], dims: Optional[Sequence[int]] = None) -> bytes:
    shape = list(dims) if dims is not None else [len(vals)]
    arr = np.asarray(vals, dtype="<i8")
    return _pb_tensor_raw(name, ONNX_INT64, shape, arr.tobytes(order="C"))


def _pb_attr_int(name: str, val: int) -> bytes:
    return _field_str(1, name) + _field_varint(3, int(val)) + _field_varint(20, 2)


def _pb_attr_float(name: str, val: float) -> bytes:
    return (
        _field_str(1, name)
        + _encode_varint((2 << 3) | 5)
        + struct.pack("<f", float(val))
        + _field_varint(20, 1)
    )


def _pb_attr_ints(name: str, vals: Sequence[int]) -> bytes:
    return (
        _field_str(1, name)
        + b"".join(_field_varint(8, int(v)) for v in vals)
        + _field_varint(20, 7)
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
    extra_initializers: Sequence[bytes] = (),
    opset: int = 23,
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
# FP16 Canonicalization, Quantization & Palettization Helpers
# ============================================================================


def _cast_fp16_no_warn(val: float) -> Optional[float]:
    """Cast a Python float to IEEE-754 binary16 without NumPy overflow warnings.

    Returns None when val is non-finite or overflows binary16.
    """
    if not np.isfinite(val):
        return None
    with np.errstate(over="ignore"):
        f16 = np.float16(val)
    if not np.isfinite(f16):
        return None
    return float(f16)


def canonicalize_fp16(arr: np.ndarray, name: str = "tensor") -> np.ndarray:
    """Convert array to finite little-endian FP16 with -0.0 canonicalized to +0.0."""
    with np.errstate(over="ignore"):
        arr16 = np.ascontiguousarray(arr, dtype="<f2")
    if not np.all(np.isfinite(arr16)):
        raise ValueError(f"Initializer '{name}' contains non-finite values after FP16 cast")
    u = arr16.view(np.uint16).copy()
    u[u == 0x8000] = 0x0000
    return u.view("<f2").reshape(arr16.shape)


def pack_4bit_nibbles_lsb(nibbles: np.ndarray) -> bytes:
    """Pack 4-bit nibbles (0..15) LSB-first, 2 elements per byte (ONNX INT4/UINT4)."""
    flat = np.asarray(nibbles, dtype=np.uint8).ravel() & 0x0F
    if flat.size % 2 == 1:
        flat = np.concatenate([flat, np.zeros(1, dtype=np.uint8)])
    return (flat[0::2] | (flat[1::2] << 4)).astype(np.uint8).tobytes()


def quantize_sym_per_ch(
    w_f32: np.ndarray,
    qmax: int,
    name: str,
    clip_mode: str = "max",
) -> Tuple[np.ndarray, np.ndarray]:
    """Per-output-channel symmetric quantization matching ANE hardware scaling.

    When `clip_mode == "mse"` and `qmax == 7` (INT4), runs a deterministic,
    vectorized pure-NumPy grid search over `alpha in [0.70, 1.00]` per output
    channel minimizing `||w - s * clip(round(w / s), -7, 7)||_2^2` with `s`
    quantized to normal FP16 (`>= 2^-14`).
    """
    if clip_mode not in INT4_CLIP_CHOICES:
        raise ValueError(f"unsupported int4 clip mode: {clip_mode}")
    cout = w_f32.shape[0]
    flat = np.ascontiguousarray(w_f32, dtype=np.float32).reshape(cout, -1)
    absmax = np.max(np.abs(flat), axis=1)
    min_scale = float(np.float16(2.0 ** -14))  # smallest positive normal FP16 (0x0400)
    if clip_mode == "max" or qmax != 7:
        scales_f16 = canonicalize_fp16(np.maximum(absmax / float(qmax), min_scale), f"{name}_scale")
        q = np.clip(
            np.round(flat / scales_f16.astype(np.float32)[:, None]), -qmax, qmax
        ).astype(np.int16)
        return q.reshape(w_f32.shape), scales_f16

    base_scale = absmax / float(qmax)
    alphas = np.linspace(INT4_MSE_ALPHA_MIN, 1.0, INT4_MSE_GRID_POINTS, dtype=np.float32)
    best_scales_f16 = np.empty(cout, dtype="<f2")
    best_q = np.empty(flat.shape, dtype=np.int16)

    chunk_rows = 2048
    for r0 in range(0, cout, chunk_rows):
        r1 = min(r0 + chunk_rows, cout)
        w_blk = flat[r0:r1]
        bs_blk = base_scale[r0:r1]
        rows = r1 - r0

        best_obj = np.full(rows, np.inf, dtype=np.float32)
        with np.errstate(over="ignore"):
            best_s = np.maximum(bs_blk, min_scale).astype("<f2")
        for alpha in alphas:
            with np.errstate(over="ignore", invalid="ignore"):
                s_f16 = np.maximum(bs_blk * alpha, min_scale).astype("<f2")
                s_f32 = s_f16.astype(np.float32)
                # Minimize ||w - s*q||_2^2 = ||w||_2^2 + s * (s * sum(q^2) - 2 * sum(w * q))
                q_cand = np.clip(np.rint(w_blk * (1.0 / s_f32)[:, None]), -float(qmax), float(qmax))
                q2 = np.einsum("ij,ij->i", q_cand, q_cand)
                wq = np.einsum("ij,ij->i", w_blk, q_cand)
                obj = s_f32 * (s_f32 * q2 - 2.0 * wq)
                better = obj < best_obj
            best_obj = np.where(better, obj, best_obj)
            best_s = np.where(better, s_f16, best_s)

        best_s = canonicalize_fp16(best_s, f"{name}_scale")
        best_scales_f16[r0:r1] = best_s
        best_q[r0:r1] = np.clip(
            np.round(w_blk / best_s.astype(np.float32)[:, None]), -qmax, qmax
        ).astype(np.int16)

    return best_q.reshape(w_f32.shape), best_scales_f16


def lloyd_max_1d(arr: np.ndarray, k: int, iters: int = 16, name: str = "palette") -> Tuple[np.ndarray, np.ndarray]:
    """Deterministic 1D Lloyd-Max k-means palettization with quantile midpoint initialization."""
    flat = np.ascontiguousarray(arr, dtype=np.float32).ravel()
    qs = np.linspace(0.5 / k, 1.0 - 0.5 / k, k)
    centers = np.sort(np.quantile(flat, qs).astype(np.float32))
    for _ in range(iters):
        midpoints = 0.5 * (centers[:-1] + centers[1:])
        idx = np.searchsorted(midpoints, flat)
        counts = np.bincount(idx, minlength=k)
        sums = np.bincount(idx, weights=flat, minlength=k)
        new_centers = np.where(counts > 0, sums / np.maximum(counts, 1), centers).astype(np.float32)
        new_centers.sort()
        if np.array_equal(new_centers, centers):
            break
        centers = new_centers
    cb_f16 = canonicalize_fp16(centers, f"{name}_cb")
    cb_f32 = cb_f16.astype(np.float32)
    order = np.argsort(cb_f32, kind="stable")
    cb_f16 = cb_f16[order]
    cb_f32 = cb_f32[order]
    midpoints = 0.5 * (cb_f32[:-1] + cb_f32[1:])
    idx = np.searchsorted(midpoints, flat).astype(np.uint8)
    return cb_f16, idx.reshape(arr.shape)


def emit_conv_pointwise(
    pfx: str,
    inp: str,
    out: str,
    weight_2d: np.ndarray,
    bias_1d: Optional[np.ndarray],
    quant: str,
    inits: List[Tuple[str, np.ndarray]],
    extra: List[bytes],
    nodes: List[bytes],
    *,
    is_1d: bool = False,
    int4_clip: str = "max",
) -> None:
    """Emit a pointwise Conv (1D `[Cout, Cin, 1]` or 2D `[Cout, Cin, 1, 1]`) with optional bias."""
    cout, cin = weight_2d.shape
    dims = [cout, cin, 1] if is_1d else [cout, cin, 1, 1]
    w_nd = np.ascontiguousarray(weight_2d, dtype=np.float32).reshape(dims)
    w_nm = f"{pfx}_w"

    if quant == "fp16":
        inits.append((w_nm, canonicalize_fp16(w_nd, w_nm)))
    elif quant in ("int8", "int4"):
        qmax = 127 if quant == "int8" else 7
        q, scales = quantize_sym_per_ch(w_nd, qmax, pfx, clip_mode=int4_clip if quant == "int4" else "max")
        if quant == "int8":
            extra.append(_pb_tensor_raw(f"{pfx}_wq", ONNX_INT8, dims, q.astype(np.int8).tobytes(order="C")))
        else:
            nibbles = np.where(q < 0, q + 16, q).astype(np.uint8) & 0x0F
            extra.append(_pb_tensor_raw(f"{pfx}_wq", ONNX_INT4, dims, pack_4bit_nibbles_lsb(nibbles)))
        inits.append((f"{pfx}_ws", scales))
        nodes.append(
            _pb_node("DequantizeLinear", f"{pfx}_deq", [f"{pfx}_wq", f"{pfx}_ws"], [w_nm], [_pb_attr_int("axis", 0)])
        )
    elif quant in ("pal4", "pal8"):
        k = 16 if quant == "pal4" else 256
        cb, idx = lloyd_max_1d(w_nd, k, name=pfx)
        inits.append((f"{pfx}_cb", cb))
        if quant == "pal4":
            extra.append(_pb_tensor_raw(f"{pfx}_iq", ONNX_UINT4, dims, pack_4bit_nibbles_lsb(idx)))
        else:
            extra.append(_pb_tensor_raw(f"{pfx}_iq", ONNX_UINT8, dims, idx.tobytes(order="C")))
        nodes.append(_pb_node("Cast", f"{pfx}_cast", [f"{pfx}_iq"], [f"{pfx}_i64"], [_pb_attr_int("to", ONNX_INT64)]))
        nodes.append(_pb_node("Gather", f"{pfx}_gath", [f"{pfx}_cb", f"{pfx}_i64"], [w_nm], [_pb_attr_int("axis", 0)]))
    else:
        raise ValueError(f"unsupported quant format: {quant}")

    conv_ins = [inp, w_nm]
    if bias_1d is not None:
        b_nm = f"{pfx}_b"
        inits.append((b_nm, canonicalize_fp16(bias_1d.reshape(cout), b_nm)))
        conv_ins.append(b_nm)

    if is_1d:
        conv_attrs = [
            _pb_attr_ints("kernel_shape", [1]),
            _pb_attr_ints("strides", [1]),
            _pb_attr_ints("pads", [0, 0]),
        ]
    else:
        conv_attrs = [
            _pb_attr_ints("kernel_shape", [1, 1]),
            _pb_attr_ints("strides", [1, 1]),
            _pb_attr_ints("pads", [0, 0, 0, 0]),
        ]
    nodes.append(_pb_node("Conv", f"{pfx}_conv", conv_ins, [out], conv_attrs))


def emit_conv1x1(
    pfx: str,
    inp: str,
    out: str,
    weight_2d: np.ndarray,
    bias_1d: Optional[np.ndarray],
    quant: str,
    inits: List[Tuple[str, np.ndarray]],
    extra: List[bytes],
    nodes: List[bytes],
    int4_clip: str = "max",
) -> None:
    """Emit a 2D 1x1 Conv `[Cout, Cin, 1, 1]` with optional bias and weight quantization."""
    emit_conv_pointwise(
        pfx, inp, out, weight_2d, bias_1d, quant, inits, extra, nodes, is_1d=False, int4_clip=int4_clip
    )


# ============================================================================
# Pure-Python Safetensors Reader + HuggingFace Resolver
# ============================================================================


@dataclass
class TensorMeta:
    shard: Path
    dtype: str
    shape: Tuple[int, ...]
    data_start: int
    data_end: int


class SafetensorsStore:
    """Minimal zero-dependency reader for single-file and sharded safetensors."""

    def __init__(self, model_dir: Path) -> None:
        self.model_dir = model_dir
        self.meta: Dict[str, TensorMeta] = {}
        index_path = model_dir / "model.safetensors.index.json"
        if index_path.exists():
            index = json.loads(index_path.read_text(encoding="utf-8"))
            shard_names = sorted(set(index["weight_map"].values()))
            shard_paths = [model_dir / s for s in shard_names]
        else:
            single = model_dir / "model.safetensors"
            if not single.exists():
                raise FileNotFoundError(f"No model.safetensors or model.safetensors.index.json in {model_dir}")
            shard_paths = [single]

        for sp in shard_paths:
            file_size = sp.stat().st_size
            if file_size < 8:
                raise ValueError(f"Safetensors shard '{sp}' too small ({file_size} bytes)")
            with sp.open("rb") as f:
                header_len = struct.unpack("<Q", f.read(8))[0]
                if header_len > file_size - 8:
                    raise ValueError(
                        f"Safetensors shard '{sp}' header_len {header_len} exceeds file size {file_size}"
                    )
                header = json.loads(f.read(header_len).decode("utf-8"))
            base_off = 8 + header_len
            data_size = file_size - base_off
            for name, info in header.items():
                if name == "__metadata__":
                    continue
                s0, s1 = int(info["data_offsets"][0]), int(info["data_offsets"][1])
                if not (0 <= s0 <= s1 <= data_size):
                    raise ValueError(
                        f"Safetensors tensor '{name}' in '{sp}' has out-of-bounds slice [{s0}, {s1}) for {data_size} data bytes"
                    )
                self.meta[name] = TensorMeta(
                    shard=sp,
                    dtype=info["dtype"],
                    shape=tuple(int(d) for d in info["shape"]),
                    data_start=base_off + s0,
                    data_end=base_off + s1,
                )

    def has(self, name: str) -> bool:
        return name in self.meta

    def get_f32(self, name: str) -> np.ndarray:
        if name not in self.meta:
            raise KeyError(f"Missing tensor '{name}' in safetensors checkpoint")
        m = self.meta[name]
        with m.shard.open("rb") as f:
            f.seek(m.data_start)
            raw = f.read(m.data_end - m.data_start)
        if m.dtype == "BF16":
            u16 = np.frombuffer(raw, dtype="<u2")
            arr = (u16.astype(np.uint32) << 16).view(np.float32)
        elif m.dtype == "F16":
            arr = np.frombuffer(raw, dtype="<f2").astype(np.float32)
        elif m.dtype == "F32":
            arr = np.frombuffer(raw, dtype="<f4").copy()
        else:
            raise ValueError(f"Unsupported safetensors dtype '{m.dtype}' for '{name}'")
        return arr.reshape(m.shape)


def _download_hf_file(
    repo_id: str,
    filename: str,
    local_dir: Path,
    *,
    optional: bool = False,
    user_agent: str = "vane-exporter/1.0",
) -> Optional[Path]:
    dst = local_dir / filename
    if dst.exists():
        return dst
    try:
        from huggingface_hub import hf_hub_download

        return Path(hf_hub_download(repo_id=repo_id, filename=filename, local_dir=str(local_dir)))
    except ImportError:
        pass
    except Exception:
        if optional:
            return None
        raise

    url = f"https://huggingface.co/{repo_id}/resolve/main/{filename}"
    dst.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": user_agent})
    try:
        with urllib.request.urlopen(req) as resp, dst.open("wb") as out_f:
            shutil.copyfileobj(resp, out_f)
        return dst
    except Exception:
        if dst.exists():
            dst.unlink()
        if optional:
            return None
        raise


def resolve_hf_model_dir(
    model_arg: str,
    cache_root: Path,
    *,
    user_agent: str = "vane-exporter/1.0",
) -> Path:
    p = Path(model_arg)
    if p.exists() and p.is_dir():
        return p.resolve()

    local_dir = cache_root / model_arg.replace("/", "__")
    local_dir.mkdir(parents=True, exist_ok=True)
    for fn in ("config.json", "tokenizer.json"):
        _download_hf_file(model_arg, fn, local_dir, optional=False, user_agent=user_agent)
    for fn in ("generation_config.json", "tokenizer_config.json"):
        _download_hf_file(model_arg, fn, local_dir, optional=True, user_agent=user_agent)

    idx = _download_hf_file(model_arg, "model.safetensors.index.json", local_dir, optional=True, user_agent=user_agent)
    if idx is not None:
        index = json.loads(idx.read_text(encoding="utf-8"))
        for shard in sorted(set(index["weight_map"].values())):
            _download_hf_file(model_arg, shard, local_dir, optional=False, user_agent=user_agent)
    else:
        _download_hf_file(model_arg, "model.safetensors", local_dir, optional=False, user_agent=user_agent)
    return local_dir


# ============================================================================
# Vane Compilation & Validation Driver
# ============================================================================


@dataclass
class CompileJob:
    label: str
    onnx_bytes: bytes
    out_dir: Path
    keep_onnx_path: Optional[Path] = None


def compile_and_validate_job(
    job: CompileJob,
    vane_bin: Path,
    target: str,
    skip_validate: bool,
) -> Tuple[str, int, int, int, float]:
    """Compile one ONNX model to a verified chain directory and validate all HWX stages.

    Returns (label, num_stages, total_tasks, total_hwx_bytes, elapsed_s).
    """
    t0 = time.monotonic()
    job.out_dir.mkdir(parents=True, exist_ok=True)
    if job.keep_onnx_path is not None:
        onnx_path = job.keep_onnx_path
        cleanup_onnx = False
    else:
        fd, tmp_name = tempfile.mkstemp(prefix=f"vane_{job.label.replace('/', '_')}_", suffix=".onnx")
        os.close(fd)
        onnx_path = Path(tmp_name)
        cleanup_onnx = True

    try:
        onnx_path.write_bytes(job.onnx_bytes)
        cmd = [
            str(vane_bin),
            "compile-onnx",
            "--target",
            target,
            "--partition",
            "auto",
            "--model",
            str(onnx_path),
            "--out-dir",
            str(job.out_dir),
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(
                f"vane compile-onnx failed for {job.label}:\nSTDERR:\n{res.stderr}\nSTDOUT:\n{res.stdout}"
            )
    finally:
        if cleanup_onnx and onnx_path.exists():
            onnx_path.unlink()

    chain_path = job.out_dir / "chain.json"
    chain = json.loads(chain_path.read_text(encoding="utf-8"))
    if chain.get("version") != 2 or chain.get("verification") != "semantic":
        raise RuntimeError(f"{job.label}: unexpected chain.json verification metadata: {chain}")

    stages = chain.get("stages", [])
    if not stages:
        raise RuntimeError(f"{job.label}: chain.json has no stages")

    total_tasks = 0
    total_hwx_bytes = 0
    for st in stages:
        hwx_path = job.out_dir / st["hwx"]
        total_hwx_bytes += hwx_path.stat().st_size
        manifest_path = job.out_dir / st.get("manifest", "manifest.json")
        if manifest_path.exists():
            m = json.loads(manifest_path.read_text(encoding="utf-8"))
            total_tasks += int(m.get("task_count", len(m.get("tasks", []))))
        if not skip_validate:
            vres = subprocess.run(
                [str(vane_bin), "validate", "--hwx", str(hwx_path), "--check-tasks"],
                capture_output=True,
                text=True,
            )
            if vres.returncode != 0:
                raise RuntimeError(
                    f"vane validate --check-tasks failed for {job.label}/{st['hwx']}:\n{vres.stderr}\n{vres.stdout}"
                )

    elapsed = time.monotonic() - t0
    return job.label, len(stages), total_tasks, total_hwx_bytes, elapsed


def compile_server_elf_job(
    job: CompileJob,
    vane_bin: Path,
    target: str,
) -> Tuple[str, int, int, int, float]:
    """Compile one ONNX model to a verified static VaneServer ELF64 binary + .meta.json sidecar.

    Writes `<job.out_dir>.elf` (mode 0755) and `<job.out_dir>.meta.json`.
    Returns (label, num_stages, 0, elf_bytes, elapsed_s).
    """
    t0 = time.monotonic()
    elf_path = Path(f"{job.out_dir}.elf")
    meta_path = Path(f"{job.out_dir}.meta.json")
    elf_path.parent.mkdir(parents=True, exist_ok=True)
    if job.keep_onnx_path is not None:
        onnx_path = job.keep_onnx_path
        onnx_path.parent.mkdir(parents=True, exist_ok=True)
        cleanup_onnx = False
    else:
        fd, tmp_name = tempfile.mkstemp(prefix=f"vane_{job.label.replace('/', '_')}_", suffix=".onnx")
        os.close(fd)
        onnx_path = Path(tmp_name)
        cleanup_onnx = True

    try:
        onnx_path.write_bytes(job.onnx_bytes)
        cmd = [
            str(vane_bin),
            "compile-server-elf",
            "--target",
            target,
            "--partition",
            "auto",
            "--model",
            str(onnx_path),
            "-o",
            str(elf_path),
            "--json",
        ]
        res = subprocess.run(cmd, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(
                f"vane compile-server-elf failed for {job.label}:\nSTDERR:\n{res.stderr}\nSTDOUT:\n{res.stdout}"
            )
    finally:
        if cleanup_onnx and onnx_path.exists():
            onnx_path.unlink()

    if not elf_path.exists():
        raise RuntimeError(f"{job.label}: compile-server-elf succeeded but did not produce {elf_path}")

    try:
        meta = json.loads(res.stdout)
    except json.JSONDecodeError as exc:
        raise RuntimeError(
            f"vane compile-server-elf emitted invalid JSON for {job.label}: {exc}\nSTDOUT:\n{res.stdout}"
        ) from exc

    if not isinstance(meta, dict):
        raise RuntimeError(f"{job.label}: compile-server-elf JSON must be an object, got {type(meta).__name__}")

    required_keys = (
        "target",
        "stages",
        "num_slots",
        "in_offset",
        "in_bytes",
        "out_offset",
        "out_bytes",
        "slot_stride",
        "total_size",
        "req_non_nan",
        "req_ne_norm",
        "inputs",
        "outputs",
    )
    for key in required_keys:
        if key not in meta:
            raise RuntimeError(f"{job.label}: compile-server-elf JSON missing required key {key!r}: {meta}")
    if not isinstance(meta["inputs"], list) or len(meta["inputs"]) == 0:
        raise RuntimeError(f"{job.label}: compile-server-elf JSON must include non-empty 'inputs': {meta}")
    if not isinstance(meta["outputs"], list) or len(meta["outputs"]) == 0:
        raise RuntimeError(f"{job.label}: compile-server-elf JSON must include non-empty 'outputs': {meta}")

    # Strip host build directory paths from metadata sidecars.
    meta["out"] = elf_path.name

    os.chmod(elf_path, 0o755)
    meta_path.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    elapsed = time.monotonic() - t0
    return job.label, int(meta["stages"]), 0, elf_path.stat().st_size, elapsed


def detect_vane_bin(explicit: Optional[str]) -> Path:
    if explicit:
        p = Path(explicit).resolve()
        if not p.exists():
            raise FileNotFoundError(f"vane binary not found: {p}")
        return p
    repo_root = Path(__file__).resolve().parent.parent
    candidate = repo_root / ".lake" / "build" / "bin" / "vane"
    if candidate.exists():
        return candidate
    which = shutil.which("vane")
    if which:
        return Path(which)
    raise FileNotFoundError(
        f"Could not find vane binary (checked {candidate} and PATH); pass --vane or run `lake build vane`"
    )
