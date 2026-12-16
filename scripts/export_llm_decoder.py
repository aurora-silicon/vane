#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Offline verified ANE exporter for Llama / SmolLM2 / Qwen2.5 decoder models.

Loads a HuggingFace safetensors checkpoint (local directory or Hub repo ID),
writes `embed.bin` (raw little-endian FP16, `-0.0` canonicalized to `+0.0`),
copies `tokenizer.json`, emits self-contained opset-23 channels-first FP16 /
quantized / palettized ONNX graphs for:
  - `decode/chunk_XX/`   (W=1 single-token decode chunks with host KV cache)
  - `prefill/chunk_XX/`  (optional W=prefill_len multi-token prefill chunks)
  - `final_norm/`        (final RMSNormalization on `[1, D, 1, 1]`)
  - `lm_head/chunk_XX/`  (chunked vocabulary projection `[1, D, 1, 1] -> [1, Vc, 1, 1]`)
compiles every graph with `vane compile-onnx --partition auto`, verifies
`verification == "semantic"` and `vane validate --check-tasks`, and writes
`model.json` matching `cmd/vane-llm/manifest.go`.

Dependencies: Python 3 stdlib + NumPy only (optional `huggingface_hub` for
cached downloads, falling back to `urllib.request`).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
import urllib.request
from dataclasses import dataclass
from pathlib import Path
from typing import AbstractSet, Dict, FrozenSet, List, Optional, Sequence, Tuple

import numpy as np

ONNX_UINT8 = 2
ONNX_INT8 = 3
ONNX_INT64 = 7
ONNX_FLOAT16 = 10
ONNX_UINT4 = 21
ONNX_INT4 = 22

QUANT_CHOICES = ("int4", "pal4", "int8", "pal8", "fp16")
INT4_CLIP_CHOICES = ("max", "mse")
INT4_MSE_ALPHA_MIN = 0.70
INT4_MSE_GRID_POINTS = 11
DEFAULT_MASK_VALUE = -1000.0


# ============================================================================
# Minimal Self-Contained ONNX Protobuf Encoder (IR v9, Opset 23)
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


def _prescaled_rms_eps(rms_norm_eps: float, rms_prescale: float) -> float:
    """Compute FP16-clamped epsilon for scale-invariant RMSNorm pre-scaling."""
    return float(np.float16(max(rms_norm_eps * rms_prescale * rms_prescale, 2.0 ** -24)))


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


def parse_layer_spec(spec: Optional[str], num_layers: Optional[int] = None) -> FrozenSet[int]:
    """Parse a comma-separated list of layer indices / inclusive ranges (e.g. '0-2,21-23').

    Validates syntax strictly and, when `num_layers` is provided, requires `0 <= li < num_layers`.
    When `num_layers` is None, validates syntax and `lo <= hi` without materializing ranges.
    """
    if spec is None:
        return frozenset()
    if not spec or not spec.strip():
        raise ValueError("--int8-layers cannot be empty (omit the flag for none)")
    layers = set()
    for raw_part in spec.split(","):
        part = raw_part.strip()
        if not part:
            raise ValueError(f"invalid --int8-layers spec {spec!r}: empty entry")
        m_single = re.fullmatch(r"[0-9]+", part)
        if m_single is not None:
            li = int(part)
            if num_layers is not None:
                if not (0 <= li < num_layers):
                    raise ValueError(f"--int8-layers index {li} out of range [0, {num_layers - 1}]")
                layers.add(li)
            continue
        m_range = re.fullmatch(r"([0-9]+)-([0-9]+)", part)
        if m_range is not None:
            lo = int(m_range.group(1))
            hi = int(m_range.group(2))
            if lo > hi:
                raise ValueError(f"invalid --int8-layers range {part!r}: start {lo} > end {hi}")
            if num_layers is not None:
                if lo < 0 or hi >= num_layers:
                    raise ValueError(f"--int8-layers range {part!r} out of range [0, {num_layers - 1}]")
                layers.update(range(lo, hi + 1))
            continue
        raise ValueError(
            f"invalid --int8-layers token {part!r} in {spec!r} (expected non-negative index or inclusive range a-b)"
        )
    return frozenset(layers)


def format_layer_spec(layers: AbstractSet[int]) -> str:
    """Format a set of layer indices into compact comma-separated indices/ranges."""
    if not layers:
        return "none"
    ordered = sorted(layers)
    parts: List[str] = []
    start = prev = ordered[0]
    for li in ordered[1:]:
        if li == prev + 1:
            prev = li
        else:
            parts.append(f"{start}" if start == prev else f"{start}-{prev}")
            start = prev = li
    parts.append(f"{start}" if start == prev else f"{start}-{prev}")
    return ",".join(parts)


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
    """Emit a 1x1 Conv `[Cout, Cin, 1, 1]` with optional bias and weight quantization."""
    cout, cin = weight_2d.shape
    w4 = np.ascontiguousarray(weight_2d, dtype=np.float32).reshape(cout, cin, 1, 1)
    dims = [cout, cin, 1, 1]
    w_nm = f"{pfx}_w"

    if quant == "fp16":
        inits.append((w_nm, canonicalize_fp16(w4, w_nm)))
    elif quant in ("int8", "int4"):
        qmax = 127 if quant == "int8" else 7
        q, scales = quantize_sym_per_ch(w4, qmax, pfx, clip_mode=int4_clip if quant == "int4" else "max")
        if quant == "int8":
            extra.append(_pb_tensor_raw(f"{pfx}_wq", ONNX_INT8, dims, q.astype(np.int8).tobytes(order="C")))
        else:
            nibbles = np.where(q < 0, q + 16, q).astype(np.uint8) & 0x0F
            extra.append(_pb_tensor_raw(f"{pfx}_wq", ONNX_INT4, dims, pack_4bit_nibbles_lsb(nibbles)))
        inits.append((f"{pfx}_ws", scales))
        nodes.append(_pb_node("DequantizeLinear", f"{pfx}_deq", [f"{pfx}_wq", f"{pfx}_ws"], [w_nm], [_pb_attr_int("axis", 0)]))
    elif quant in ("pal4", "pal8"):
        k = 16 if quant == "pal4" else 256
        cb, idx = lloyd_max_1d(w4, k, name=pfx)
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

    conv_attrs = [
        _pb_attr_ints("kernel_shape", [1, 1]),
        _pb_attr_ints("strides", [1, 1]),
        _pb_attr_ints("pads", [0, 0, 0, 0]),
    ]
    nodes.append(_pb_node("Conv", f"{pfx}_conv", conv_ins, [out], conv_attrs))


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


def _download_hf_file(repo_id: str, filename: str, local_dir: Path, *, optional: bool = False) -> Optional[Path]:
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
    req = urllib.request.Request(url, headers={"User-Agent": "vane-exporter/1.0"})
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


def resolve_hf_model_dir(model_arg: str, cache_root: Path) -> Path:
    p = Path(model_arg)
    if p.exists() and p.is_dir():
        return p.resolve()

    local_dir = cache_root / model_arg.replace("/", "__")
    local_dir.mkdir(parents=True, exist_ok=True)
    for fn in ("config.json", "tokenizer.json"):
        _download_hf_file(model_arg, fn, local_dir, optional=False)
    for fn in ("generation_config.json", "tokenizer_config.json"):
        _download_hf_file(model_arg, fn, local_dir, optional=True)

    idx = _download_hf_file(model_arg, "model.safetensors.index.json", local_dir, optional=True)
    if idx is not None:
        index = json.loads(idx.read_text(encoding="utf-8"))
        for shard in sorted(set(index["weight_map"].values())):
            _download_hf_file(model_arg, shard, local_dir, optional=False)
    else:
        _download_hf_file(model_arg, "model.safetensors", local_dir, optional=False)
    return local_dir


# ============================================================================
# Model Config Parsing
# ============================================================================


@dataclass
class DecoderConfig:
    arch: str
    hidden_size: int
    intermediate_size: int
    num_layers: int
    num_heads: int
    num_kv_heads: int
    head_dim: int
    vocab_size: int
    rms_norm_eps: float
    rope_theta: float
    bos_token_id: int
    eos_token_ids: List[int]
    chat_template: str


def load_decoder_config(model_dir: Path) -> DecoderConfig:
    cfg = json.loads((model_dir / "config.json").read_text(encoding="utf-8"))
    model_type = str(cfg.get("model_type", "llama")).lower()
    if model_type in ("llama", "smollm2", "mistral"):
        arch = "llama"
    elif model_type in ("qwen2", "qwen2_5"):
        arch = "qwen2"
    else:
        raise ValueError(f"Unsupported model_type '{model_type}' (expected llama or qwen2)")

    if cfg.get("rope_interleaved", False):
        raise ValueError("rope_interleaved=true is not supported (expected half-split RoPE)")
    hidden_act = str(cfg.get("hidden_act", "silu")).lower()
    if hidden_act != "silu":
        raise ValueError(f"Unsupported hidden_act '{hidden_act}' (expected silu)")

    hidden_size = int(cfg["hidden_size"])
    intermediate_size = int(cfg["intermediate_size"])
    num_layers = int(cfg["num_hidden_layers"])
    num_heads = int(cfg["num_attention_heads"])
    if num_heads <= 0:
        raise ValueError(f"num_attention_heads must be positive, got {num_heads}")
    raw_kv_heads = cfg.get("num_key_value_heads")
    num_kv_heads = int(raw_kv_heads) if raw_kv_heads is not None else num_heads
    if num_kv_heads <= 0 or num_heads % num_kv_heads != 0:
        raise ValueError(
            f"num_key_value_heads ({num_kv_heads}) must be positive and divide num_attention_heads ({num_heads})"
        )
    raw_head_dim = cfg.get("head_dim")
    head_dim = int(raw_head_dim) if raw_head_dim is not None else (hidden_size // num_heads)
    if head_dim <= 0 or head_dim % 2 != 0:
        raise ValueError(f"head_dim must be a positive even integer, got {head_dim}")
    vocab_size = int(cfg["vocab_size"])
    rms_norm_eps = float(cfg.get("rms_norm_eps", 1e-5))
    rope_theta = float(cfg.get("rope_theta", 10000.0))

    eos_ids: List[int] = []
    for src_file in ("generation_config.json", "config.json"):
        fp = model_dir / src_file
        if not fp.exists():
            continue
        doc = json.loads(fp.read_text(encoding="utf-8"))
        val = doc.get("eos_token_id")
        if isinstance(val, int) and val >= 0 and val not in eos_ids:
            eos_ids.append(val)
        elif isinstance(val, list):
            for x in val:
                if isinstance(x, int) and x >= 0 and x not in eos_ids:
                    eos_ids.append(x)
    if not eos_ids:
        eos_ids = [2]

    chat_template = ""
    tok_cfg_path = model_dir / "tokenizer_config.json"
    if tok_cfg_path.exists():
        tok_cfg = json.loads(tok_cfg_path.read_text(encoding="utf-8"))
        ct = str(tok_cfg.get("chat_template", ""))
        if "<|im_start|>" in ct and "<|im_end|>" in ct:
            chat_template = "chatml"

    # Determine whether tokenizer post_processor adds BOS automatically; for
    # GPT2/ChatML byte-level BPE models (SmolLM2, Qwen2.5) post_processor is null
    # and ChatML prompts already begin with <|im_start|>.
    bos_token_id = -1
    tok_path = model_dir / "tokenizer.json"
    if tok_path.exists():
        tok_doc = json.loads(tok_path.read_text(encoding="utf-8"))
        pp = tok_doc.get("post_processor")
        if isinstance(pp, dict) and pp.get("type") == "TemplateProcessing":
            raw_bos = cfg.get("bos_token_id")
            if isinstance(raw_bos, int) and raw_bos >= 0:
                bos_token_id = raw_bos

    return DecoderConfig(
        arch=arch,
        hidden_size=hidden_size,
        intermediate_size=intermediate_size,
        num_layers=num_layers,
        num_heads=num_heads,
        num_kv_heads=num_kv_heads,
        head_dim=head_dim,
        vocab_size=vocab_size,
        rms_norm_eps=rms_norm_eps,
        rope_theta=rope_theta,
        bos_token_id=bos_token_id,
        eos_token_ids=eos_ids,
        chat_template=chat_template,
    )


# ============================================================================
# ONNX Graph Builders (Matching cmd/vane-llm/engine.go Surface Contracts)
# ============================================================================


def build_decoder_chunk_onnx(
    cfg: DecoderConfig,
    store: SafetensorsStore,
    layer_start: int,
    layer_count: int,
    w_len: int,
    ctx_len: int,
    quant: str,
    graph_name: str,
    rms_prescale: float = 1.0 / 128.0,
    attn_quant: Optional[str] = None,
    ffn_gate_up_quant: Optional[str] = None,
    ffn_down_quant: Optional[str] = None,
    int8_layers: Optional[AbstractSet[int]] = None,
    int4_clip: str = "max",
) -> bytes:
    """Build a multi-layer channels-first opset-23 LLM decoder chunk ONNX graph.

    Inputs (4 + 2*L):
      0: x           [1, D, 1, W]
      1: cos         [1, 1, d_h/2, W]
      2: sin         [1, 1, d_h/2, W]
      3: mask        [1, 1, W, ctx_len]
      4+2k: k_cache  [1, H_kv, ctx_len - W, d_h]
      5+2k: v_cache  [1, H_kv, ctx_len - W, d_h]

    Outputs (1 + 2*L):
      0: y           [1, D, 1, W]
      1+2k: k_new    [1, H_kv, W, d_h]
      2+2k: v_new    [1, H_kv, W, d_h]

    When `rms_prescale != 1.0`, layers `li >= 1` apply exact scale-invariant
    pre-scaling (`x_s = x * alpha`, `eps_s = max(eps * alpha^2, 2^-24)`) inside
    RMSNorm so BF16-trained outlier activations (up to |x| ~ 32,000) never
    overflow FP16 during `x * x`.
    """
    assert layer_count >= 1
    assert 1 <= w_len < ctx_len
    d_model = cfg.hidden_size
    h_q = cfg.num_heads
    h_kv = cfg.num_kv_heads
    head_dim = cfg.head_dim
    half_d = head_dim // 2
    q_dim = h_q * head_dim
    kv_dim = h_kv * head_dim
    gqa_rep = h_q // h_kv
    p_len = ctx_len - w_len

    use_prescale = rms_prescale != 1.0 and (layer_start + layer_count - 1) >= 1
    eps_prescaled = _prescaled_rms_eps(cfg.rms_norm_eps, rms_prescale)

    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", canonicalize_fp16(np.array([head_dim ** -0.5], dtype="<f2"), "attn_scale")),
    ]
    if use_prescale:
        inits.append(("rms_alpha", canonicalize_fp16(np.array([rms_prescale], dtype="<f2"), "rms_alpha")))
    if w_len > 1:
        inits.append(("rms_eps", canonicalize_fp16(np.array([cfg.rms_norm_eps], dtype="<f2"), "rms_eps")))
        if use_prescale:
            inits.append(("rms_eps_s", canonicalize_fp16(np.array([eps_prescaled], dtype="<f2"), "rms_eps_s")))
    extra: List[bytes] = [
        _pb_tensor_i64("c0", [0]),
        _pb_tensor_i64("c1", [1]),
        _pb_tensor_i64("c_half", [half_d]),
        _pb_tensor_i64("c_hd", [head_dim]),
        _pb_tensor_i64("ax1", [1]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_qh", [1, h_q, head_dim, w_len]),
        _pb_tensor_i64("sh_kvh", [1, h_kv, head_dim, w_len]),
        _pb_tensor_i64("sh_flat", [1, q_dim, 1, w_len]),
    ]
    if gqa_rep > 1:
        extra.extend(_pb_tensor_i64(f"hidx_{i}", [i]) for i in range(h_kv + 1))

    kv_tr_chunks: List[Tuple[int, int]] = []
    if w_len > 1 and head_dim > w_len:
        for s0 in range(0, head_dim, w_len):
            s1 = min(s0 + w_len, head_dim)
            kv_tr_chunks.append((s0, s1))
        for bnd in sorted({v for pair in kv_tr_chunks for v in pair}):
            extra.append(_pb_tensor_i64(f"hd_bnd_{bnd}", [bnd]))

    nodes: List[bytes] = []

    def emit_kv_transpose(pfx: str, inp: str, out: str) -> None:
        # Transpose [1, H_kv, head_dim, W] -> [1, H_kv, W, head_dim].
        # For W > 1 and head_dim > W, chunk along axis 2 into <= W slices so every
        # T-mode transpose satisfies the Linux kernel ane_hx_dma_tile destination bound.
        if not kv_tr_chunks:
            nodes.append(_pb_node("Transpose", f"{pfx}_tr", [inp], [out], [_pb_attr_ints("perm", [0, 1, 3, 2])]))
            return
        parts: List[str] = []
        for idx, (s0, s1) in enumerate(kv_tr_chunks):
            sl = f"{pfx}_sl{idx}"
            tr = f"{pfx}_tr{idx}"
            nodes.append(_pb_node("Slice", f"{pfx}_s{idx}", [inp, f"hd_bnd_{s0}", f"hd_bnd_{s1}", "ax2", "c1"], [sl]))
            nodes.append(_pb_node("Transpose", f"{pfx}_t{idx}", [sl], [tr], [_pb_attr_ints("perm", [0, 1, 3, 2])]))
            parts.append(tr)
        nodes.append(_pb_node("Concat", f"{pfx}_cat", parts, [out], [_pb_attr_int("axis", 3)]))

    def emit_cf_rmsnorm(pfx: str, inp: str, out: str, scale_w: np.ndarray, prescale: bool) -> None:
        rms_in = inp
        if prescale:
            rms_in = f"{pfx}_xs"
            nodes.append(_pb_node("Mul", f"{pfx}_pre", [inp, "rms_alpha"], [rms_in]))
        eps_val = eps_prescaled if prescale else cfg.rms_norm_eps
        eps_nm = "rms_eps_s" if prescale else "rms_eps"
        if w_len == 1:
            # For W=1 ([1, D, 1, 1]), opset-23 RMSNormalization(axis=1) reduces
            # directly over D with zero transposes (6 tasks, native rsqrt LUT).
            inits.append((f"{pfx}_sc", canonicalize_fp16(scale_w.reshape(d_model, 1, 1), f"{pfx}_sc")))
            nodes.append(
                _pb_node(
                    "RMSNormalization",
                    f"{pfx}_rms",
                    [rms_in, f"{pfx}_sc"],
                    [out],
                    [_pb_attr_int("axis", 1), _pb_attr_float("epsilon", eps_val)],
                )
            )
        else:
            # For W>1 ([1, D, 1, W]), channels-first ReduceMean(axes=[1]) reduces
            # across D per token without any C>128 transpose (7 tasks).
            inits.append((f"{pfx}_sc", canonicalize_fp16(scale_w.reshape(1, d_model, 1, 1), f"{pfx}_sc")))
            nodes.extend([
                _pb_node("Mul", f"{pfx}_sq", [rms_in, rms_in], [f"{pfx}_x2"]),
                _pb_node("ReduceMean", f"{pfx}_rm", [f"{pfx}_x2", "ax1"], [f"{pfx}_msq"], [_pb_attr_int("keepdims", 1)]),
                _pb_node("Add", f"{pfx}_ae", [f"{pfx}_msq", eps_nm], [f"{pfx}_msqe"]),
                _pb_node("Sqrt", f"{pfx}_sr", [f"{pfx}_msqe"], [f"{pfx}_rms"]),
                _pb_node("Reciprocal", f"{pfx}_rcp", [f"{pfx}_rms"], [f"{pfx}_irms"]),
                _pb_node("Mul", f"{pfx}_nm", [rms_in, f"{pfx}_irms"], [f"{pfx}_xn"]),
                _pb_node("Mul", f"{pfx}_sc_m", [f"{pfx}_xn", f"{pfx}_sc"], [out]),
            ])

    def emit_rope(pfx: str, inp: str, out: str) -> None:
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

    graph_inputs: List[Tuple[str, Sequence[int]]] = [
        ("x", [1, d_model, 1, w_len]),
        ("cos", [1, 1, half_d, w_len]),
        ("sin", [1, 1, half_d, w_len]),
        ("mask", [1, 1, w_len, ctx_len]),
    ]
    graph_outputs: List[Tuple[str, Sequence[int]]] = [
        ("y", [1, d_model, 1, w_len]),
    ]

    cur_x = "x"
    for k in range(layer_count):
        li = layer_start + k
        lp = f"l{li}"
        kc_in = f"k_cache_{k}"
        vc_in = f"v_cache_{k}"
        kn_out = f"k_new_{k}"
        vn_out = f"v_new_{k}"

        graph_inputs.append((kc_in, [1, h_kv, p_len, head_dim]))
        graph_inputs.append((vc_in, [1, h_kv, p_len, head_dim]))
        graph_outputs.append((kn_out, [1, h_kv, w_len, head_dim]))
        graph_outputs.append((vn_out, [1, h_kv, w_len, head_dim]))

        base = f"model.layers.{li}"
        rms1_w = store.get_f32(f"{base}.input_layernorm.weight")
        q_w = store.get_f32(f"{base}.self_attn.q_proj.weight")
        k_w = store.get_f32(f"{base}.self_attn.k_proj.weight")
        v_w = store.get_f32(f"{base}.self_attn.v_proj.weight")
        o_w = store.get_f32(f"{base}.self_attn.o_proj.weight")
        q_b = store.get_f32(f"{base}.self_attn.q_proj.bias") if store.has(f"{base}.self_attn.q_proj.bias") else None
        k_b = store.get_f32(f"{base}.self_attn.k_proj.bias") if store.has(f"{base}.self_attn.k_proj.bias") else None
        v_b = store.get_f32(f"{base}.self_attn.v_proj.bias") if store.has(f"{base}.self_attn.v_proj.bias") else None
        o_b = store.get_f32(f"{base}.self_attn.o_proj.bias") if store.has(f"{base}.self_attn.o_proj.bias") else None

        rms2_w = store.get_f32(f"{base}.post_attention_layernorm.weight")
        gate_w = store.get_f32(f"{base}.mlp.gate_proj.weight")
        up_w = store.get_f32(f"{base}.mlp.up_proj.weight")
        down_w = store.get_f32(f"{base}.mlp.down_proj.weight")

        assert q_w.shape == (q_dim, d_model), f"layer {li} q_proj shape {q_w.shape}"
        assert k_w.shape == (kv_dim, d_model), f"layer {li} k_proj shape {k_w.shape}"
        assert v_w.shape == (kv_dim, d_model), f"layer {li} v_proj shape {v_w.shape}"
        assert o_w.shape == (d_model, q_dim), f"layer {li} o_proj shape {o_w.shape}"
        assert gate_w.shape == (cfg.intermediate_size, d_model), f"layer {li} gate_proj shape {gate_w.shape}"
        assert up_w.shape == (cfg.intermediate_size, d_model), f"layer {li} up_proj shape {up_w.shape}"
        assert down_w.shape == (d_model, cfg.intermediate_size), f"layer {li} down_proj shape {down_w.shape}"

        # 1. Pre-attention RMSNorm + Q/K/V projections
        if int8_layers and li in int8_layers:
            layer_attn_q = "int8"
            layer_ffn_gu_q = "int8"
            layer_ffn_dn_q = "int8"
        else:
            layer_attn_q = attn_quant or quant
            layer_ffn_gu_q = ffn_gate_up_quant or quant
            layer_ffn_dn_q = ffn_down_quant or quant

        layer_prescale = rms_prescale != 1.0 and li >= 1
        emit_cf_rmsnorm(f"{lp}_rms1", cur_x, f"{lp}_xn1", rms1_w, layer_prescale)
        emit_conv1x1(f"{lp}_q", f"{lp}_xn1", f"{lp}_qp", q_w, q_b, layer_attn_q, inits, extra, nodes, int4_clip)
        emit_conv1x1(f"{lp}_k", f"{lp}_xn1", f"{lp}_kp", k_w, k_b, layer_attn_q, inits, extra, nodes, int4_clip)
        emit_conv1x1(f"{lp}_v", f"{lp}_xn1", f"{lp}_vp", v_w, v_b, layer_attn_q, inits, extra, nodes, int4_clip)
        nodes.extend([
            _pb_node("Reshape", f"{lp}_rq", [f"{lp}_qp", "sh_qh"], [f"{lp}_qh"]),
            _pb_node("Reshape", f"{lp}_rk", [f"{lp}_kp", "sh_kvh"], [f"{lp}_kh"]),
            _pb_node("Reshape", f"{lp}_rv", [f"{lp}_vp", "sh_kvh"], [f"{lp}_vh"]),
        ])

        # 2. Half-split RoPE on Q and K
        emit_rope(f"{lp}_ropeq", f"{lp}_qh", f"{lp}_qrot")
        emit_rope(f"{lp}_ropek", f"{lp}_kh", f"{lp}_krot")

        # 3. Emit new K/V [1, H_kv, W, d_h] and concatenate with KV cache -> [1, H_kv, ctx_len, d_h]
        emit_kv_transpose(f"{lp}_kn", f"{lp}_krot", kn_out)
        emit_kv_transpose(f"{lp}_vn", f"{lp}_vh", vn_out)
        nodes.extend([
            _pb_node("Concat", f"{lp}_cat_k", [kc_in, kn_out], [f"{lp}_kfull"], [_pb_attr_int("axis", 2)]),
            _pb_node("Concat", f"{lp}_cat_v", [vc_in, vn_out], [f"{lp}_vfull"], [_pb_attr_int("axis", 2)]),
        ])

        # 4. GQA head repeat (contiguous per KV head: [k0,...,k0, k1,...,k1, ...])
        if gqa_rep > 1:
            k_rep_ins: List[str] = []
            v_rep_ins: List[str] = []
            for h in range(h_kv):
                nodes.append(_pb_node("Slice", f"{lp}_slk_{h}", [f"{lp}_kfull", f"hidx_{h}", f"hidx_{h + 1}", "ax1", "c1"], [f"{lp}_kh_{h}"]))
                nodes.append(_pb_node("Slice", f"{lp}_slv_{h}", [f"{lp}_vfull", f"hidx_{h}", f"hidx_{h + 1}", "ax1", "c1"], [f"{lp}_vh_{h}"]))
                k_rep_ins.extend([f"{lp}_kh_{h}"] * gqa_rep)
                v_rep_ins.extend([f"{lp}_vh_{h}"] * gqa_rep)
            nodes.append(_pb_node("Concat", f"{lp}_cat_krep", k_rep_ins, [f"{lp}_krep"], [_pb_attr_int("axis", 1)]))
            nodes.append(_pb_node("Concat", f"{lp}_cat_vrep", v_rep_ins, [f"{lp}_vrep"], [_pb_attr_int("axis", 1)]))
            k_attn = f"{lp}_krep"
            v_attn = f"{lp}_vrep"
        else:
            k_attn = f"{lp}_kfull"
            v_attn = f"{lp}_vfull"

        # 5. Scaled dot-product attention + causal mask + Softmax + O-proj + residual
        nodes.extend([
            _pb_node("Transpose", f"{lp}_trq", [f"{lp}_qrot"], [f"{lp}_qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Transpose", f"{lp}_trk", [k_attn], [f"{lp}_kt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", f"{lp}_mmqk", [f"{lp}_qt", f"{lp}_kt"], [f"{lp}_qk"]),
            _pb_node("Mul", f"{lp}_muls", [f"{lp}_qk", "attn_scale"], [f"{lp}_qks"]),
            _pb_node("Add", f"{lp}_addm", [f"{lp}_qks", "mask"], [f"{lp}_qkm"]),
            _pb_node("Softmax", f"{lp}_sm", [f"{lp}_qkm"], [f"{lp}_probs"], [_pb_attr_int("axis", -1)]),
            _pb_node("MatMul", f"{lp}_mmav", [f"{lp}_probs", v_attn], [f"{lp}_avt"]),
            _pb_node("Transpose", f"{lp}_trav", [f"{lp}_avt"], [f"{lp}_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rav", [f"{lp}_avh", "sh_flat"], [f"{lp}_avf"]),
        ])
        emit_conv1x1(f"{lp}_o", f"{lp}_avf", f"{lp}_aout", o_w, o_b, layer_attn_q, inits, extra, nodes, int4_clip)
        nodes.append(_pb_node("Add", f"{lp}_res1", [cur_x, f"{lp}_aout"], [f"{lp}_x1"]))

        # 6. Post-attention RMSNorm + SwiGLU FFN + residual
        emit_cf_rmsnorm(f"{lp}_rms2", f"{lp}_x1", f"{lp}_xn2", rms2_w, layer_prescale)
        emit_conv1x1(f"{lp}_gate", f"{lp}_xn2", f"{lp}_glin", gate_w, None, layer_ffn_gu_q, inits, extra, nodes, int4_clip)
        nodes.extend([
            _pb_node("Sigmoid", f"{lp}_gsig", [f"{lp}_glin"], [f"{lp}_gs"]),
            _pb_node("Mul", f"{lp}_gsilu", [f"{lp}_glin", f"{lp}_gs"], [f"{lp}_gact"]),
        ])
        emit_conv1x1(f"{lp}_up", f"{lp}_xn2", f"{lp}_ulin", up_w, None, layer_ffn_gu_q, inits, extra, nodes, int4_clip)
        nodes.append(_pb_node("Mul", f"{lp}_swiglu", [f"{lp}_gact", f"{lp}_ulin"], [f"{lp}_ffnh"]))
        emit_conv1x1(f"{lp}_down", f"{lp}_ffnh", f"{lp}_ffnout", down_w, None, layer_ffn_dn_q, inits, extra, nodes, int4_clip)
        next_x = "y" if k == layer_count - 1 else f"{lp}_x2"
        nodes.append(_pb_node("Add", f"{lp}_res2", [f"{lp}_x1", f"{lp}_ffnout"], [next_x]))
        cur_x = next_x

    return _pb_model(
        graph_name,
        graph_inputs,
        graph_outputs,
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=23,
    )


def build_final_norm_onnx(
    cfg: DecoderConfig,
    store: SafetensorsStore,
    rms_prescale: float = 1.0 / 128.0,
) -> bytes:
    """Build final RMSNormalization graph: [1, D, 1, 1] -> [1, D, 1, 1]."""
    d_model = cfg.hidden_size
    norm_w = store.get_f32("model.norm.weight")
    assert norm_w.shape == (d_model,), f"model.norm.weight shape {norm_w.shape}"
    inits: List[Tuple[str, np.ndarray]] = [("norm_sc", canonicalize_fp16(norm_w.reshape(d_model, 1, 1), "norm_sc"))]
    nodes: List[bytes] = []
    rms_in = "x"
    eps_val = cfg.rms_norm_eps
    if rms_prescale != 1.0:
        inits.append(("rms_alpha", canonicalize_fp16(np.array([rms_prescale], dtype="<f2"), "rms_alpha")))
        nodes.append(_pb_node("Mul", "fn_pre", ["x", "rms_alpha"], ["x_s"]))
        rms_in = "x_s"
        eps_val = _prescaled_rms_eps(cfg.rms_norm_eps, rms_prescale)
    nodes.append(
        _pb_node(
            "RMSNormalization",
            "fn_rms",
            [rms_in, "norm_sc"],
            ["y"],
            [_pb_attr_int("axis", 1), _pb_attr_float("epsilon", eps_val)],
        )
    )
    return _pb_model(
        "final_norm",
        [("x", [1, d_model, 1, 1])],
        [("y", [1, d_model, 1, 1])],
        nodes,
        initializers=inits,
        opset=23,
    )


def build_lm_head_chunk_onnx(
    cfg: DecoderConfig,
    lm_weight_slice: np.ndarray,
    vocab_start: int,
    quant: str,
    int4_clip: str = "max",
) -> bytes:
    """Build one LM-head projection chunk: [1, D, 1, 1] -> [1, vocab_count, 1, 1]."""
    vocab_count, d_model = lm_weight_slice.shape
    assert d_model == cfg.hidden_size
    inits: List[Tuple[str, np.ndarray]] = []
    extra: List[bytes] = []
    nodes: List[bytes] = []
    emit_conv1x1(f"lm_{vocab_start}", "x", "logits", lm_weight_slice, None, quant, inits, extra, nodes, int4_clip)
    return _pb_model(
        f"lm_head_{vocab_start}",
        [("x", [1, d_model, 1, 1])],
        [("logits", [1, vocab_count, 1, 1])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=23,
    )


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
        onnx_path.write_bytes(job.onnx_bytes)
        cleanup_onnx = False
    else:
        fd, tmp_name = tempfile.mkstemp(prefix=f"vane_{job.label.replace('/', '_')}_", suffix=".onnx")
        os.close(fd)
        onnx_path = Path(tmp_name)
        onnx_path.write_bytes(job.onnx_bytes)
        cleanup_onnx = True

    try:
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


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Offline verified ANE exporter for Llama / SmolLM2 / Qwen2.5 decoder models."
    )
    ap.add_argument(
        "--model",
        default="HuggingFaceTB/SmolLM2-135M-Instruct",
        help="HuggingFace repo ID or local checkpoint directory (default: HuggingFaceTB/SmolLM2-135M-Instruct)",
    )
    ap.add_argument("--out", required=True, help="Output bundle directory")
    ap.add_argument("--target", choices=("h16", "h17"), default="h17", help="ANE target chip (default: h17)")
    ap.add_argument("--ctx-len", type=int, default=256, help="Total attention context length (default: 256)")
    ap.add_argument(
        "--prefill-len",
        type=int,
        default=32,
        help="Multi-token prefill block width (0 to skip prefill chains; multiple of 32 when < head_dim, default: 32)",
    )
    ap.add_argument(
        "--layers-per-chunk",
        type=int,
        default=2,
        help="Decoder layers per compiled chain chunk (1..6, default: 2)",
    )
    ap.add_argument(
        "--quant",
        choices=QUANT_CHOICES,
        default="int8",
        help="Default weight quantization for decoder projections (default: int8)",
    )
    ap.add_argument(
        "--attn-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight quantization for attention q/k/v/o projections (default: inherits --quant)",
    )
    ap.add_argument(
        "--ffn-gate-up-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight quantization for FFN gate_proj and up_proj (default: inherits --quant)",
    )
    ap.add_argument(
        "--ffn-down-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight quantization for FFN down_proj (default: inherits --quant)",
    )
    ap.add_argument(
        "--int8-layers",
        default=None,
        help="Comma-separated layer indices or inclusive ranges (e.g. '0-2,21-23') forced to int8 for all projections",
    )
    ap.add_argument(
        "--int4-clip",
        choices=INT4_CLIP_CHOICES,
        default="max",
        help="Per-channel INT4 scale calibration: 'max' (absmax/7, default) or 'mse' (weight-only MSE-optimal clipping)",
    )
    ap.add_argument(
        "--lm-head-quant",
        choices=QUANT_CHOICES,
        default="int8",
        help="Weight quantization for lm_head chunks (default: int8)",
    )
    ap.add_argument(
        "--lm-head-chunk-size",
        type=int,
        default=8192,
        help="Vocabulary entries per lm_head chunk (default: 8192)",
    )
    ap.add_argument(
        "--rms-prescale",
        type=float,
        default=1.0 / 128.0,
        help="Exact scale-invariant RMSNorm pre-scale for layers >= 1 and final_norm (default: 0.0078125 = 2^-7; 1.0 disables)",
    )
    ap.add_argument(
        "--mask-value",
        type=float,
        default=DEFAULT_MASK_VALUE,
        help="Additive FP16 attention mask value written to model.json (default: -1000.0; e.g. -10000.0 for Qwen2.5)",
    )
    ap.add_argument("--vane", default=None, help="Path to vane binary (auto-detected from .lake/build/bin/vane)")
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(os.cpu_count() or 4, 8),
        help="Parallel vane compile-onnx worker threads",
    )
    ap.add_argument(
        "--skip-validate",
        action="store_true",
        help="Skip `vane validate --check-tasks` after compilation (default: false)",
    )
    ap.add_argument(
        "--keep-onnx",
        action="store_true",
        help="Retain intermediate .onnx files in each compiled chunk directory",
    )
    ap.add_argument(
        "--cache-dir",
        default=None,
        help="Optional local cache directory when downloading from HuggingFace",
    )
    args = ap.parse_args(argv)

    if args.ctx_len < 2:
        ap.error("--ctx-len must be >= 2")
    if args.prefill_len < 0 or (args.prefill_len > 0 and (args.prefill_len <= 1 or args.prefill_len >= args.ctx_len)):
        ap.error("--prefill-len must be 0 or satisfy 1 < prefill_len < ctx_len")
    if not (1 <= args.layers_per_chunk <= 6):
        ap.error("--layers-per-chunk must be in 1..6 (maxStageInputs=16 -> 4 + 2*L <= 16)")
    if args.lm_head_chunk_size <= 0:
        ap.error("--lm-head-chunk-size must be positive")
    rms_prescale_f16 = _cast_fp16_no_warn(args.rms_prescale)
    if rms_prescale_f16 is None or rms_prescale_f16 <= 0.0:
        ap.error("--rms-prescale must be a finite positive FP16-representable float")
    mask_value_f16 = _cast_fp16_no_warn(args.mask_value)
    if mask_value_f16 is None or mask_value_f16 >= 0.0:
        ap.error("--mask-value must be a finite negative FP16-representable float")
    if args.jobs <= 0:
        ap.error("--jobs must be positive")
    try:
        parse_layer_spec(args.int8_layers)
    except ValueError as exc:
        ap.error(str(exc))

    attn_quant = args.attn_quant or args.quant
    ffn_gate_up_quant = args.ffn_gate_up_quant or args.quant
    ffn_down_quant = args.ffn_down_quant or args.quant

    vane_bin = detect_vane_bin(args.vane)
    out_dir = Path(args.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    t_all = time.monotonic()
    tmp_cache: Optional[tempfile.TemporaryDirectory[str]] = None
    if args.cache_dir:
        cache_root = Path(args.cache_dir).resolve()
    else:
        tmp_cache = tempfile.TemporaryDirectory(prefix="vane_hf_cache_")
        cache_root = Path(tmp_cache.name)

    try:
        model_dir = resolve_hf_model_dir(args.model, cache_root)
        cfg = load_decoder_config(model_dir)
        int8_layers = parse_layer_spec(args.int8_layers, cfg.num_layers)
        if args.prefill_len > 0 and args.prefill_len < cfg.head_dim and args.prefill_len % 32 != 0:
            raise ValueError(
                f"--prefill-len {args.prefill_len} < head_dim ({cfg.head_dim}) must be a multiple of 32 "
                f"for 64-byte DMA-aligned KV transpose concat (try --prefill-len 32 or 64)"
            )
        store = SafetensorsStore(model_dir)

        print(
            f"[export] model={args.model} arch={cfg.arch} L={cfg.num_layers} D={cfg.hidden_size} "
            f"Hq={cfg.num_heads} Hkv={cfg.num_kv_heads} dh={cfg.head_dim} MLP={cfg.intermediate_size} "
            f"V={cfg.vocab_size} ctx={args.ctx_len} prefill={args.prefill_len} "
            f"lpc={args.layers_per_chunk} attn_quant={attn_quant} "
            f"ffn_gate_up_quant={ffn_gate_up_quant} ffn_down_quant={ffn_down_quant} "
            f"lm_head_quant={args.lm_head_quant} int4_clip={args.int4_clip} "
            f"int8_layers={format_layer_spec(int8_layers)}",
            flush=True,
        )

        # 1. Export embedding table (embed.bin) and copy tokenizer.json
        embed_f32 = store.get_f32("model.embed_tokens.weight")
        if embed_f32.shape != (cfg.vocab_size, cfg.hidden_size):
            raise ValueError(
                f"model.embed_tokens.weight shape {embed_f32.shape} != ({cfg.vocab_size}, {cfg.hidden_size})"
            )
        embed_f16 = canonicalize_fp16(embed_f32, "model.embed_tokens.weight")
        (out_dir / "embed.bin").write_bytes(embed_f16.tobytes(order="C"))
        shutil.copy2(model_dir / "tokenizer.json", out_dir / "tokenizer.json")
        print(f"[export] wrote embed.bin ({embed_f16.nbytes:,} B) + tokenizer.json", flush=True)

        if store.has("lm_head.weight"):
            lm_head_w = store.get_f32("lm_head.weight")
        else:
            lm_head_w = embed_f32
        if lm_head_w.shape != (cfg.vocab_size, cfg.hidden_size):
            raise ValueError(f"lm_head weight shape {lm_head_w.shape} != ({cfg.vocab_size}, {cfg.hidden_size})")

        # 2. Build ONNX graphs for all chunks
        jobs: List[CompileJob] = []
        decode_refs: List[dict] = []
        prefill_refs: List[dict] = []
        lm_head_refs: List[dict] = []

        def add_job(label: str, onnx_bytes: bytes) -> None:
            cdir = out_dir / label
            jobs.append(CompileJob(
                label=label,
                onnx_bytes=onnx_bytes,
                out_dir=cdir,
                keep_onnx_path=(cdir / "model.onnx") if args.keep_onnx else None,
            ))

        layer_ranges: List[Tuple[int, int]] = [
            (ls, min(args.layers_per_chunk, cfg.num_layers - ls))
            for ls in range(0, cfg.num_layers, args.layers_per_chunk)
        ]

        for ci, (ls, lc) in enumerate(layer_ranges):
            rel = f"decode/chunk_{ci:02d}"
            add_job(
                rel,
                build_decoder_chunk_onnx(
                    cfg,
                    store,
                    ls,
                    lc,
                    1,
                    args.ctx_len,
                    args.quant,
                    f"decode_chunk_{ci:02d}",
                    args.rms_prescale,
                    attn_quant=attn_quant,
                    ffn_gate_up_quant=ffn_gate_up_quant,
                    ffn_down_quant=ffn_down_quant,
                    int8_layers=int8_layers,
                    int4_clip=args.int4_clip,
                ),
            )
            decode_refs.append({"chain": f"{rel}/chain.json", "layer_start": ls, "layer_count": lc})

        if args.prefill_len > 0:
            for ci, (ls, lc) in enumerate(layer_ranges):
                rel = f"prefill/chunk_{ci:02d}"
                add_job(
                    rel,
                    build_decoder_chunk_onnx(
                        cfg,
                        store,
                        ls,
                        lc,
                        args.prefill_len,
                        args.ctx_len,
                        args.quant,
                        f"prefill_chunk_{ci:02d}",
                        args.rms_prescale,
                        attn_quant=attn_quant,
                        ffn_gate_up_quant=ffn_gate_up_quant,
                        ffn_down_quant=ffn_down_quant,
                        int8_layers=int8_layers,
                        int4_clip=args.int4_clip,
                    ),
                )
                prefill_refs.append({"chain": f"{rel}/chain.json", "layer_start": ls, "layer_count": lc})

        add_job("final_norm", build_final_norm_onnx(cfg, store, args.rms_prescale))

        for ci, vs in enumerate(range(0, cfg.vocab_size, args.lm_head_chunk_size)):
            vc = min(args.lm_head_chunk_size, cfg.vocab_size - vs)
            rel = f"lm_head/chunk_{ci:02d}"
            add_job(
                rel,
                build_lm_head_chunk_onnx(cfg, lm_head_w[vs : vs + vc], vs, args.lm_head_quant, int4_clip=args.int4_clip),
            )
            lm_head_refs.append({"chain": f"{rel}/chain.json", "vocab_start": vs, "vocab_count": vc})

        print(f"[export] built {len(jobs)} ONNX graphs; compiling with {args.jobs} workers...", flush=True)

        # 3. Compile & validate all chains in parallel
        total_stages = 0
        total_tasks = 0
        total_hwx_bytes = 0
        resident_hwx_bytes = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = [
                pool.submit(compile_and_validate_job, j, vane_bin, args.target, args.skip_validate)
                for j in jobs
            ]
            try:
                for fut in concurrent.futures.as_completed(futs):
                    label, n_st, n_tasks, n_bytes, dt = fut.result()
                    total_stages += n_st
                    total_tasks += n_tasks
                    total_hwx_bytes += n_bytes
                    if not label.startswith("prefill/"):
                        resident_hwx_bytes += n_bytes
                    vtag = "skipped" if args.skip_validate else "PASS"
                    print(
                        f"  [ok] {label:18s} stages={n_st} tasks={n_tasks:4d} "
                        f"hwx={n_bytes / (1024 * 1024):6.2f} MiB validate={vtag} ({dt:.2f}s)",
                        flush=True,
                    )
            except Exception:
                for f in futs:
                    f.cancel()
                raise

        # 4. Write model.json matching cmd/vane-llm/manifest.go
        manifest: dict = {
            "version": 1,
            "arch": cfg.arch,
            "hidden_size": cfg.hidden_size,
            "num_layers": cfg.num_layers,
            "num_heads": cfg.num_heads,
            "num_kv_heads": cfg.num_kv_heads,
            "head_dim": cfg.head_dim,
            "vocab_size": cfg.vocab_size,
            "ctx_len": args.ctx_len,
            "rope_theta": cfg.rope_theta,
            "mask_value": mask_value_f16,
            "bos_token_id": cfg.bos_token_id,
            "eos_token_ids": cfg.eos_token_ids,
            "embed_path": "embed.bin",
            "tokenizer_path": "tokenizer.json",
            "decode_chunks": decode_refs,
            "final_norm_chain": "final_norm/chain.json",
            "lm_head_chunks": lm_head_refs,
        }
        if cfg.chat_template:
            manifest["chat_template"] = cfg.chat_template
        if args.prefill_len > 0:
            manifest["prefill_len"] = args.prefill_len
            manifest["prefill_chunks"] = prefill_refs

        (out_dir / "model.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

        elapsed_all = time.monotonic() - t_all
        print(
            f"[done] exported {out_dir} in {elapsed_all:.1f}s: "
            f"{len(jobs)} chains, {total_stages} stages, {total_tasks} tasks, "
            f"{total_hwx_bytes / (1024 * 1024):.2f} MiB HWX total "
            f"({resident_hwx_bytes / (1024 * 1024):.2f} MiB decode+norm+lm_head resident)",
            flush=True,
        )
        return 0
    finally:
        if tmp_cache is not None:
            tmp_cache.cleanup()


if __name__ == "__main__":
    sys.exit(main())
