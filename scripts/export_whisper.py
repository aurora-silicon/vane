#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Offline verified ANE exporter for OpenAI Whisper encoder-decoder ASR models.

Loads a HuggingFace Whisper safetensors checkpoint (local directory or Hub repo ID),
writes:
  - `embed.bin`         ([vocab_size, d_model] raw little-endian FP16, -0.0 -> +0.0)
  - `dec_pos_embed.bin` ([max_target_positions, d_model] raw little-endian FP16)
  - `enc_pos_embed.bin` ([1, d_model, max_source_positions] raw little-endian FP16)
  - `tokenizer.json`    (copied from checkpoint)
emits self-contained opset-21 ONNX graphs using native 1D `Conv`, multi-output `Split`,
`Unsqueeze`, and `Squeeze` in full FP16 by default (with optional INT8/INT4/PAL4/PAL8
for pointwise K=1 projections):
  - `encoder_stem/`     ([1, 80, 3000] mel + [1, D, 1500] pos_embed -> [1, D, 1500])
  - `encoder/chunk_XX/` ([1, D, 1500] -> [1, D, 1500], final encoder LN fused on last chunk)
  - `cross_kv/`         ([1, D, 1500] -> 2 * N_dec precomputed cross-K [1, H, d_h, 1500]
                         and cross-V [1, H, 1500, d_h] tensors, run once per 30s audio clip)
  - `decoder/chunk_XX/` (W=1 autoregressive decode with host self-KV cache & fixed cross-KV)
  - `final_norm/`       (final decoder LayerNorm on [1, D, 1, 1])
  - `lm_head/chunk_XX/` (chunked tied-weight vocabulary projection [1, D, 1, 1] -> [1, V_c, 1, 1])
compiles every graph with `vane compile-onnx --partition auto`, verifies
`verification == "semantic"` and `vane validate --check-tasks`, and writes
`whisper.json`.

Dependencies: Python 3 stdlib + NumPy only (zero PyTorch required).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import shutil
import struct
import subprocess
import sys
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

QUANT_CHOICES = ("fp16", "int8", "int4", "pal4", "pal8")
DEFAULT_MASK_VALUE = -1000.0
DEFAULT_LN_EPS = 1e-5
DEFAULT_LN_PRESCALE = 1.0 / 16.0  # 2^-4: prevents FP16 (x - mean)^2 overflow up to |x - mean| = 4095


# ============================================================================
# Minimal Self-Contained ONNX Protobuf Encoder (IR v9, Opset 21)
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
    opset: int = 21,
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
    if not np.isfinite(val):
        return None
    with np.errstate(over="ignore"):
        f16 = np.float16(val)
    if not np.isfinite(f16):
        return None
    return float(f16)


def _prescaled_ln_eps(eps: float, prescale: float) -> float:
    return float(np.float16(max(eps * prescale * prescale, 2.0 ** -24)))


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
    flat = np.asarray(nibbles, dtype=np.uint8).ravel() & 0x0F
    if flat.size % 2 == 1:
        flat = np.concatenate([flat, np.zeros(1, dtype=np.uint8)])
    return (flat[0::2] | (flat[1::2] << 4)).astype(np.uint8).tobytes()


def quantize_sym_per_ch(w_f32: np.ndarray, qmax: int, name: str) -> Tuple[np.ndarray, np.ndarray]:
    cout = w_f32.shape[0]
    flat = np.ascontiguousarray(w_f32, dtype=np.float32).reshape(cout, -1)
    absmax = np.max(np.abs(flat), axis=1)
    min_scale = float(np.float16(2.0 ** -14))
    scales_f16 = canonicalize_fp16(np.maximum(absmax / float(qmax), min_scale), f"{name}_scale")
    q = np.clip(np.round(flat / scales_f16.astype(np.float32)[:, None]), -qmax, qmax).astype(np.int16)
    return q.reshape(w_f32.shape), scales_f16


def lloyd_max_1d(arr: np.ndarray, k: int, iters: int = 16, name: str = "palette") -> Tuple[np.ndarray, np.ndarray]:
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
    is_1d: bool,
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
        q, scales = quantize_sym_per_ch(w_nd, qmax, pfx)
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
                    raise ValueError(f"Safetensors shard '{sp}' header_len {header_len} exceeds file size {file_size}")
                header = json.loads(f.read(header_len).decode("utf-8"))
            base_off = 8 + header_len
            data_size = file_size - base_off
            for name, info in header.items():
                if name == "__metadata__":
                    continue
                s0, s1 = int(info["data_offsets"][0]), int(info["data_offsets"][1])
                if not (0 <= s0 <= s1 <= data_size):
                    raise ValueError(
                        f"Safetensors tensor '{name}' in '{sp}' has out-of-bounds slice [{s0}, {s1}) for {data_size} bytes"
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
    url = f"https://huggingface.co/{repo_id}/resolve/main/{filename}"
    dst.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "vane-whisper-exporter/1.0"})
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
# Whisper Config Parsing
# ============================================================================


@dataclass
class WhisperConfig:
    d_model: int
    encoder_layers: int
    decoder_layers: int
    encoder_attention_heads: int
    decoder_attention_heads: int
    encoder_ffn_dim: int
    decoder_ffn_dim: int
    num_mel_bins: int
    max_source_positions: int
    max_target_positions: int
    vocab_size: int
    head_dim: int
    bos_token_id: int
    eos_token_id: int
    decoder_start_token_id: int


def load_whisper_config(model_dir: Path) -> WhisperConfig:
    cfg = json.loads((model_dir / "config.json").read_text(encoding="utf-8"))
    model_type = str(cfg.get("model_type", "")).lower()
    if model_type != "whisper":
        raise ValueError(f"Unsupported model_type '{model_type}' (expected 'whisper')")
    act = str(cfg.get("activation_function", "gelu")).lower()
    if act != "gelu":
        raise ValueError(f"Unsupported activation_function '{act}' (expected 'gelu')")
    if cfg.get("scale_embedding", False):
        raise ValueError("scale_embedding=true is not supported")

    d_model = int(cfg["d_model"])
    enc_heads = int(cfg["encoder_attention_heads"])
    dec_heads = int(cfg["decoder_attention_heads"])
    if enc_heads != dec_heads or enc_heads <= 0 or d_model % enc_heads != 0:
        raise ValueError(
            f"Expected matching positive encoder/decoder heads dividing d_model={d_model}, got {enc_heads}/{dec_heads}"
        )
    head_dim = d_model // enc_heads

    return WhisperConfig(
        d_model=d_model,
        encoder_layers=int(cfg["encoder_layers"]),
        decoder_layers=int(cfg["decoder_layers"]),
        encoder_attention_heads=enc_heads,
        decoder_attention_heads=dec_heads,
        encoder_ffn_dim=int(cfg["encoder_ffn_dim"]),
        decoder_ffn_dim=int(cfg["decoder_ffn_dim"]),
        num_mel_bins=int(cfg["num_mel_bins"]),
        max_source_positions=int(cfg["max_source_positions"]),
        max_target_positions=int(cfg["max_target_positions"]),
        vocab_size=int(cfg["vocab_size"]),
        head_dim=head_dim,
        bos_token_id=int(cfg.get("bos_token_id", 50257)),
        eos_token_id=int(cfg.get("eos_token_id", 50257)),
        decoder_start_token_id=int(cfg.get("decoder_start_token_id", 50258)),
    )


# ============================================================================
# ONNX Graph Builders (Encoder Stem, Encoder Chunks, Cross-KV, Decoder, LM Head)
# ============================================================================


def _fused_qkv_weights_and_bias(
    store: SafetensorsStore,
    attn_prefix: str,
    d_model: int,
) -> Tuple[np.ndarray, np.ndarray]:
    """Fuse q_proj, k_proj (no bias in Whisper), and v_proj into `[3*D, D]` + `[3*D]`."""
    qw = store.get_f32(f"{attn_prefix}.q_proj.weight")
    kw = store.get_f32(f"{attn_prefix}.k_proj.weight")
    vw = store.get_f32(f"{attn_prefix}.v_proj.weight")
    qb = store.get_f32(f"{attn_prefix}.q_proj.bias")
    kb = (
        store.get_f32(f"{attn_prefix}.k_proj.bias")
        if store.has(f"{attn_prefix}.k_proj.bias")
        else np.zeros((d_model,), dtype=np.float32)
    )
    vb = store.get_f32(f"{attn_prefix}.v_proj.bias")
    assert qw.shape == (d_model, d_model) and kw.shape == (d_model, d_model) and vw.shape == (d_model, d_model)
    assert qb.shape == (d_model,) and kb.shape == (d_model,) and vb.shape == (d_model,)
    return np.concatenate([qw, kw, vw], axis=0), np.concatenate([qb, kb, vb], axis=0)


def build_encoder_stem_onnx(cfg: WhisperConfig, store: SafetensorsStore) -> bytes:
    """Build Whisper audio frontend stem:
    `mel [1, num_mel_bins, 2*S]` + `pos_embed [1, D, S]` ->
      native 1D `Conv(80->D, k=3, s=1, pad=[1,1])` + `Gelu` ->
      native 1D `Conv(D->D, k=3, s=2, pad=[1,1])` + `Gelu` ->
      `+ pos_embed` -> `[1, D, S]`.
    """
    d_model = cfg.d_model
    c_mel = cfg.num_mel_bins
    s_len = cfg.max_source_positions
    w_mel = 2 * s_len

    wc1 = store.get_f32("model.encoder.conv1.weight")
    bc1 = store.get_f32("model.encoder.conv1.bias")
    wc2 = store.get_f32("model.encoder.conv2.weight")
    bc2 = store.get_f32("model.encoder.conv2.bias")
    assert wc1.shape == (d_model, c_mel, 3) and bc1.shape == (d_model,)
    assert wc2.shape == (d_model, d_model, 3) and bc2.shape == (d_model,)

    inits = [
        ("wc1", canonicalize_fp16(wc1, "encoder.conv1.weight")),
        ("bc1", canonicalize_fp16(bc1, "encoder.conv1.bias")),
        ("wc2", canonicalize_fp16(wc2, "encoder.conv2.weight")),
        ("bc2", canonicalize_fp16(bc2, "encoder.conv2.bias")),
    ]
    nodes = [
        _pb_node(
            "Conv",
            "conv1",
            ["mel", "wc1", "bc1"],
            ["c1"],
            [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("strides", [1]), _pb_attr_ints("pads", [1, 1])],
        ),
        _pb_node("Gelu", "gelu1", ["c1"], ["g1"]),
        _pb_node(
            "Conv",
            "conv2",
            ["g1", "wc2", "bc2"],
            ["c2"],
            [_pb_attr_ints("kernel_shape", [3]), _pb_attr_ints("strides", [2]), _pb_attr_ints("pads", [1, 1])],
        ),
        _pb_node("Gelu", "gelu2", ["c2"], ["g2"]),
        _pb_node("Add", "add_pos", ["g2", "pos_embed"], ["enc_in"]),
    ]
    return _pb_model(
        "whisper_encoder_stem",
        [("mel", [1, c_mel, w_mel]), ("pos_embed", [1, d_model, s_len])],
        [("enc_in", [1, d_model, s_len])],
        nodes,
        initializers=inits,
        opset=21,
    )


def build_encoder_chunk_onnx(
    cfg: WhisperConfig,
    store: SafetensorsStore,
    layer_start: int,
    layer_count: int,
    *,
    include_final_ln: bool,
    quant: str,
    ln_prescale: float,
    graph_name: str,
) -> bytes:
    """Build one Whisper encoder chunk (`[1, D, S]` -> `[1, D, S]`) using native 1D `Conv`,
    multi-output `Split(num_outputs=3)`, `Unsqueeze`, `Squeeze`, and full `S = 1500`
    bidirectional multi-head attention.
    """
    d_model = cfg.d_model
    n_heads = cfg.encoder_attention_heads
    head_dim = cfg.head_dim
    ffn_dim = cfg.encoder_ffn_dim
    s_len = cfg.max_source_positions

    use_prescale = ln_prescale != 1.0
    eps_val = _prescaled_ln_eps(DEFAULT_LN_EPS, ln_prescale) if use_prescale else DEFAULT_LN_EPS

    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", canonicalize_fp16(np.array([head_dim ** -0.5], dtype=np.float32), "attn_scale")),
        ("ln_eps", canonicalize_fp16(np.array([eps_val], dtype=np.float32), "ln_eps")),
    ]
    if use_prescale:
        inits.append(("ln_alpha", canonicalize_fp16(np.array([ln_prescale], dtype=np.float32), "ln_alpha")))

    extra: List[bytes] = [
        _pb_tensor_i64("ax1", [1]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_h", [1, n_heads, head_dim, s_len]),
        _pb_tensor_i64("sh_3d", [1, d_model, s_len]),
    ]
    nodes: List[bytes] = []

    def emit_cf3d_ln(pfx: str, inp: str, out: str, w: np.ndarray, b: np.ndarray) -> None:
        assert w.shape == (d_model,) and b.shape == (d_model,)
        inits.append((f"{pfx}_g", canonicalize_fp16(w.reshape(1, d_model, 1, 1), f"{pfx}_g")))
        inits.append((f"{pfx}_b", canonicalize_fp16(b.reshape(1, d_model, 1, 1), f"{pfx}_b")))
        nodes.append(_pb_node("Unsqueeze", f"{pfx}_u", [inp, "ax2"], [f"{pfx}_x4"]))
        x4 = f"{pfx}_x4"
        if use_prescale:
            nodes.append(_pb_node("Mul", f"{pfx}_pre", [x4, "ln_alpha"], [f"{pfx}_xs"]))
            x4 = f"{pfx}_xs"
        nodes.extend([
            _pb_node("ReduceMean", f"{pfx}_m", [x4, "ax1"], [f"{pfx}_mean"], [_pb_attr_int("keepdims", 1)]),
            _pb_node("Sub", f"{pfx}_d", [x4, f"{pfx}_mean"], [f"{pfx}_diff"]),
            _pb_node("Mul", f"{pfx}_sq", [f"{pfx}_diff", f"{pfx}_diff"], [f"{pfx}_d2"]),
            _pb_node("ReduceMean", f"{pfx}_v", [f"{pfx}_d2", "ax1"], [f"{pfx}_var"], [_pb_attr_int("keepdims", 1)]),
            _pb_node("Add", f"{pfx}_ve", [f"{pfx}_var", "ln_eps"], [f"{pfx}_vare"]),
            _pb_node("Sqrt", f"{pfx}_sr", [f"{pfx}_vare"], [f"{pfx}_std"]),
            _pb_node("Reciprocal", f"{pfx}_rcp", [f"{pfx}_std"], [f"{pfx}_istd"]),
            _pb_node("Mul", f"{pfx}_n", [f"{pfx}_diff", f"{pfx}_istd"], [f"{pfx}_norm"]),
            _pb_node("Mul", f"{pfx}_sc", [f"{pfx}_norm", f"{pfx}_g"], [f"{pfx}_s"]),
            _pb_node("Add", f"{pfx}_bi", [f"{pfx}_s", f"{pfx}_b"], [f"{pfx}_out4"]),
            _pb_node("Squeeze", f"{pfx}_sqz", [f"{pfx}_out4", "ax2"], [out]),
        ])

    cur = "x"
    for k in range(layer_count):
        li = layer_start + k
        lp = f"e{li}"
        base = f"model.encoder.layers.{li}"

        # 1. Pre-attention LayerNorm + fused QKV 1D Conv(k=1) + Split(3)
        emit_cf3d_ln(
            f"{lp}_ln1",
            cur,
            f"{lp}_n1",
            store.get_f32(f"{base}.self_attn_layer_norm.weight"),
            store.get_f32(f"{base}.self_attn_layer_norm.bias"),
        )
        qkv_w, qkv_b = _fused_qkv_weights_and_bias(store, f"{base}.self_attn", d_model)
        emit_conv_pointwise(f"{lp}_qkv", f"{lp}_n1", f"{lp}_qkv_cat", qkv_w, qkv_b, quant, inits, extra, nodes, is_1d=True)
        nodes.extend([
            _pb_node(
                "Split",
                f"{lp}_qkv_sp",
                [f"{lp}_qkv_cat"],
                [f"{lp}_q", f"{lp}_k", f"{lp}_v"],
                [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)],
            ),
            # Scale Q before Q @ K^T (matches HuggingFace WhisperAttention & preserves FP16 headroom)
            _pb_node("Mul", f"{lp}_qsc", [f"{lp}_q", "attn_scale"], [f"{lp}_qs"]),
            _pb_node("Reshape", f"{lp}_rq", [f"{lp}_qs", "sh_h"], [f"{lp}_qh"]),
            _pb_node("Reshape", f"{lp}_rk", [f"{lp}_k", "sh_h"], [f"{lp}_kh"]),
            _pb_node("Reshape", f"{lp}_rv", [f"{lp}_v", "sh_h"], [f"{lp}_vh"]),
            _pb_node("Transpose", f"{lp}_trq", [f"{lp}_qh"], [f"{lp}_qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Transpose", f"{lp}_trv", [f"{lp}_vh"], [f"{lp}_vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", f"{lp}_mmqk", [f"{lp}_qt", f"{lp}_kh"], [f"{lp}_qk"]),
            _pb_node("Softmax", f"{lp}_sm", [f"{lp}_qk"], [f"{lp}_probs"], [_pb_attr_int("axis", -1)]),
            _pb_node("MatMul", f"{lp}_mmav", [f"{lp}_probs", f"{lp}_vt"], [f"{lp}_avt"]),
            _pb_node("Transpose", f"{lp}_trav", [f"{lp}_avt"], [f"{lp}_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rav", [f"{lp}_avh", "sh_3d"], [f"{lp}_av"]),
        ])
        emit_conv_pointwise(
            f"{lp}_o",
            f"{lp}_av",
            f"{lp}_aout",
            store.get_f32(f"{base}.self_attn.out_proj.weight"),
            store.get_f32(f"{base}.self_attn.out_proj.bias"),
            quant,
            inits,
            extra,
            nodes,
            is_1d=True,
        )
        nodes.append(_pb_node("Add", f"{lp}_res1", [cur, f"{lp}_aout"], [f"{lp}_x1"]))

        # 2. Pre-FFN LayerNorm + Gelu FFN + residual
        emit_cf3d_ln(
            f"{lp}_ln2",
            f"{lp}_x1",
            f"{lp}_n2",
            store.get_f32(f"{base}.final_layer_norm.weight"),
            store.get_f32(f"{base}.final_layer_norm.bias"),
        )
        fc1_w = store.get_f32(f"{base}.fc1.weight")
        fc1_b = store.get_f32(f"{base}.fc1.bias")
        fc2_w = store.get_f32(f"{base}.fc2.weight")
        fc2_b = store.get_f32(f"{base}.fc2.bias")
        assert fc1_w.shape == (ffn_dim, d_model) and fc2_w.shape == (d_model, ffn_dim)
        emit_conv_pointwise(f"{lp}_fc1", f"{lp}_n2", f"{lp}_f1", fc1_w, fc1_b, quant, inits, extra, nodes, is_1d=True)
        nodes.append(_pb_node("Gelu", f"{lp}_gelu", [f"{lp}_f1"], [f"{lp}_f1g"]))
        emit_conv_pointwise(f"{lp}_fc2", f"{lp}_f1g", f"{lp}_f2", fc2_w, fc2_b, quant, inits, extra, nodes, is_1d=True)

        is_last = k == layer_count - 1
        next_x = "y" if (is_last and not include_final_ln) else f"{lp}_x2"
        nodes.append(_pb_node("Add", f"{lp}_res2", [f"{lp}_x1", f"{lp}_f2"], [next_x]))
        cur = next_x

    if include_final_ln:
        emit_cf3d_ln(
            "enc_final_ln",
            cur,
            "y",
            store.get_f32("model.encoder.layer_norm.weight"),
            store.get_f32("model.encoder.layer_norm.bias"),
        )

    return _pb_model(
        graph_name,
        [("x", [1, d_model, s_len])],
        [("y", [1, d_model, s_len])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def build_cross_kv_onnx(cfg: WhisperConfig, store: SafetensorsStore, *, quant: str) -> bytes:
    """Build cross-attention K/V precomputation graph run ONCE per 30s audio clip:
    `enc_out [1, D, S]` -> `2 * N_dec` outputs:
      `k_enc_i [1, H, d_h, S]` and `v_enc_i [1, H, S, d_h]` for `i = 0 .. N_dec - 1`.
    """
    d_model = cfg.d_model
    n_heads = cfg.decoder_attention_heads
    head_dim = cfg.head_dim
    s_len = cfg.max_source_positions

    inits: List[Tuple[str, np.ndarray]] = []
    extra: List[bytes] = [_pb_tensor_i64("sh_h", [1, n_heads, head_dim, s_len])]
    nodes: List[bytes] = []
    outputs: List[Tuple[str, Sequence[int]]] = []

    for li in range(cfg.decoder_layers):
        base = f"model.decoder.layers.{li}.encoder_attn"
        kw = store.get_f32(f"{base}.k_proj.weight")
        vw = store.get_f32(f"{base}.v_proj.weight")
        kb = (
            store.get_f32(f"{base}.k_proj.bias")
            if store.has(f"{base}.k_proj.bias")
            else np.zeros((d_model,), dtype=np.float32)
        )
        vb = store.get_f32(f"{base}.v_proj.bias")
        assert kw.shape == (d_model, d_model) and vw.shape == (d_model, d_model)
        kv_w = np.concatenate([kw, vw], axis=0)
        kv_b = np.concatenate([kb, vb], axis=0)

        emit_conv_pointwise(f"xkv_{li}", "enc_out", f"xkv_cat_{li}", kv_w, kv_b, quant, inits, extra, nodes, is_1d=True)
        nodes.extend([
            _pb_node(
                "Split",
                f"xkv_sp_{li}",
                [f"xkv_cat_{li}"],
                [f"xk3_{li}", f"xv3_{li}"],
                [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 2)],
            ),
            _pb_node("Reshape", f"xrk_{li}", [f"xk3_{li}", "sh_h"], [f"k_enc_{li}"]),
            _pb_node("Reshape", f"xrv_{li}", [f"xv3_{li}", "sh_h"], [f"xvh_{li}"]),
            _pb_node("Transpose", f"xtv_{li}", [f"xvh_{li}"], [f"v_enc_{li}"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        ])
        outputs.append((f"k_enc_{li}", [1, n_heads, head_dim, s_len]))
        outputs.append((f"v_enc_{li}", [1, n_heads, s_len, head_dim]))

    return _pb_model(
        "whisper_cross_kv",
        [("enc_out", [1, d_model, s_len])],
        outputs,
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def build_decoder_chunk_onnx(
    cfg: WhisperConfig,
    store: SafetensorsStore,
    layer_start: int,
    layer_count: int,
    *,
    ctx_len: int,
    quant: str,
    ln_prescale: float,
    graph_name: str,
) -> bytes:
    """Build one single-token (`W = 1`) Whisper decoder chunk with host self-KV cache
    and precomputed fixed cross-attention K/V tensors.

    Inputs (2 + 4 * layer_count):
      - `x` `[1, D, 1, 1]`
      - `self_mask` `[1, 1, 1, ctx_len]`
      - Per layer `k`:
        `self_k_cache_{k}` `[1, H, ctx_len - 1, d_h]`
        `self_v_cache_{k}` `[1, H, ctx_len - 1, d_h]`
        `cross_k_{k}`      `[1, H, d_h, S]`
        `cross_v_{k}`      `[1, H, S, d_h]`
    Outputs (1 + 2 * layer_count):
      - `y` `[1, D, 1, 1]`
      - Per layer `k`: `self_k_new_{k}` `[1, H, 1, d_h]`, `self_v_new_{k}` `[1, H, 1, d_h]`
    """
    d_model = cfg.d_model
    n_heads = cfg.decoder_attention_heads
    head_dim = cfg.head_dim
    ffn_dim = cfg.decoder_ffn_dim
    s_len = cfg.max_source_positions
    p_len = ctx_len - 1

    use_prescale = ln_prescale != 1.0
    eps_val = _prescaled_ln_eps(DEFAULT_LN_EPS, ln_prescale) if use_prescale else DEFAULT_LN_EPS

    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", canonicalize_fp16(np.array([head_dim ** -0.5], dtype=np.float32), "attn_scale")),
    ]
    if use_prescale:
        inits.append(("ln_alpha", canonicalize_fp16(np.array([ln_prescale], dtype=np.float32), "ln_alpha")))

    extra: List[bytes] = [
        _pb_tensor_i64("sh_hd1", [1, n_heads, head_dim, 1]),
        _pb_tensor_i64("sh_d1", [1, d_model, 1, 1]),
    ]
    nodes: List[bytes] = []

    graph_inputs: List[Tuple[str, Sequence[int]]] = [
        ("x", [1, d_model, 1, 1]),
        ("self_mask", [1, 1, 1, ctx_len]),
    ]
    graph_outputs: List[Tuple[str, Sequence[int]]] = [
        ("y", [1, d_model, 1, 1]),
    ]

    def emit_w1_ln(pfx: str, inp: str, out: str, w: np.ndarray, b: np.ndarray) -> None:
        assert w.shape == (d_model,) and b.shape == (d_model,)
        inits.append((f"{pfx}_g", canonicalize_fp16(w.reshape(d_model, 1, 1), f"{pfx}_g")))
        inits.append((f"{pfx}_b", canonicalize_fp16(b.reshape(d_model, 1, 1), f"{pfx}_b")))
        ln_in = inp
        if use_prescale:
            ln_in = f"{pfx}_xs"
            nodes.append(_pb_node("Mul", f"{pfx}_pre", [inp, "ln_alpha"], [ln_in]))
        nodes.append(
            _pb_node(
                "LayerNormalization",
                f"{pfx}_ln",
                [ln_in, f"{pfx}_g", f"{pfx}_b"],
                [out],
                [_pb_attr_int("axis", 1), _pb_attr_float("epsilon", eps_val)],
            )
        )

    cur = "x"
    for k in range(layer_count):
        li = layer_start + k
        lp = f"d{li}"
        base = f"model.decoder.layers.{li}"

        sk_in = f"self_k_cache_{k}"
        sv_in = f"self_v_cache_{k}"
        ck_in = f"cross_k_{k}"
        cv_in = f"cross_v_{k}"
        sk_out = f"self_k_new_{k}"
        sv_out = f"self_v_new_{k}"

        graph_inputs.extend([
            (sk_in, [1, n_heads, p_len, head_dim]),
            (sv_in, [1, n_heads, p_len, head_dim]),
            (ck_in, [1, n_heads, head_dim, s_len]),
            (cv_in, [1, n_heads, s_len, head_dim]),
        ])
        graph_outputs.extend([
            (sk_out, [1, n_heads, 1, head_dim]),
            (sv_out, [1, n_heads, 1, head_dim]),
        ])

        # 1. Causal self-attention
        emit_w1_ln(
            f"{lp}_ln1",
            cur,
            f"{lp}_n1",
            store.get_f32(f"{base}.self_attn_layer_norm.weight"),
            store.get_f32(f"{base}.self_attn_layer_norm.bias"),
        )
        qkv_w, qkv_b = _fused_qkv_weights_and_bias(store, f"{base}.self_attn", d_model)
        emit_conv_pointwise(f"{lp}_qkv", f"{lp}_n1", f"{lp}_qkv_cat", qkv_w, qkv_b, quant, inits, extra, nodes, is_1d=False)
        nodes.extend([
            _pb_node(
                "Split",
                f"{lp}_qkv_sp",
                [f"{lp}_qkv_cat"],
                [f"{lp}_q", f"{lp}_k", f"{lp}_v"],
                [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)],
            ),
            _pb_node("Mul", f"{lp}_qsc", [f"{lp}_q", "attn_scale"], [f"{lp}_qs"]),
            _pb_node("Reshape", f"{lp}_rq", [f"{lp}_qs", "sh_hd1"], [f"{lp}_qhd"]),
            _pb_node("Transpose", f"{lp}_trq", [f"{lp}_qhd"], [f"{lp}_qh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rk", [f"{lp}_k", "sh_hd1"], [f"{lp}_khd"]),
            _pb_node("Transpose", f"{lp}_trk0", [f"{lp}_khd"], [sk_out], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rv", [f"{lp}_v", "sh_hd1"], [f"{lp}_vhd"]),
            _pb_node("Transpose", f"{lp}_trv0", [f"{lp}_vhd"], [sv_out], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Concat", f"{lp}_catk", [sk_in, sk_out], [f"{lp}_kfull"], [_pb_attr_int("axis", 2)]),
            _pb_node("Concat", f"{lp}_catv", [sv_in, sv_out], [f"{lp}_vfull"], [_pb_attr_int("axis", 2)]),
            _pb_node("Transpose", f"{lp}_tk", [f"{lp}_kfull"], [f"{lp}_kt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", f"{lp}_mmqk", [f"{lp}_qh", f"{lp}_kt"], [f"{lp}_qk"]),
            _pb_node("Add", f"{lp}_addm", [f"{lp}_qk", "self_mask"], [f"{lp}_qkm"]),
            _pb_node("Softmax", f"{lp}_sm", [f"{lp}_qkm"], [f"{lp}_probs"], [_pb_attr_int("axis", -1)]),
            _pb_node("MatMul", f"{lp}_mmav", [f"{lp}_probs", f"{lp}_vfull"], [f"{lp}_av"]),
            _pb_node("Transpose", f"{lp}_trav", [f"{lp}_av"], [f"{lp}_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rav", [f"{lp}_avh", "sh_d1"], [f"{lp}_avf"]),
        ])
        emit_conv_pointwise(
            f"{lp}_o",
            f"{lp}_avf",
            f"{lp}_aout",
            store.get_f32(f"{base}.self_attn.out_proj.weight"),
            store.get_f32(f"{base}.self_attn.out_proj.bias"),
            quant,
            inits,
            extra,
            nodes,
            is_1d=False,
        )
        nodes.append(_pb_node("Add", f"{lp}_res1", [cur, f"{lp}_aout"], [f"{lp}_x1"]))

        # 2. Cross-attention over precomputed fixed cross_k / cross_v
        emit_w1_ln(
            f"{lp}_ln2",
            f"{lp}_x1",
            f"{lp}_n2",
            store.get_f32(f"{base}.encoder_attn_layer_norm.weight"),
            store.get_f32(f"{base}.encoder_attn_layer_norm.bias"),
        )
        emit_conv_pointwise(
            f"{lp}_xq",
            f"{lp}_n2",
            f"{lp}_xq_p",
            store.get_f32(f"{base}.encoder_attn.q_proj.weight"),
            store.get_f32(f"{base}.encoder_attn.q_proj.bias"),
            quant,
            inits,
            extra,
            nodes,
            is_1d=False,
        )
        nodes.extend([
            _pb_node("Mul", f"{lp}_xqsc", [f"{lp}_xq_p", "attn_scale"], [f"{lp}_xqs"]),
            _pb_node("Reshape", f"{lp}_rxq", [f"{lp}_xqs", "sh_hd1"], [f"{lp}_xqhd"]),
            _pb_node("Transpose", f"{lp}_trxq", [f"{lp}_xqhd"], [f"{lp}_xqh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", f"{lp}_xmmqk", [f"{lp}_xqh", ck_in], [f"{lp}_xqk"]),
            _pb_node("Softmax", f"{lp}_xsm", [f"{lp}_xqk"], [f"{lp}_xprobs"], [_pb_attr_int("axis", -1)]),
            _pb_node("MatMul", f"{lp}_xmmav", [f"{lp}_xprobs", cv_in], [f"{lp}_xav"]),
            _pb_node("Transpose", f"{lp}_trxav", [f"{lp}_xav"], [f"{lp}_xavh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rxav", [f"{lp}_xavh", "sh_d1"], [f"{lp}_xavf"]),
        ])
        emit_conv_pointwise(
            f"{lp}_xo",
            f"{lp}_xavf",
            f"{lp}_xaout",
            store.get_f32(f"{base}.encoder_attn.out_proj.weight"),
            store.get_f32(f"{base}.encoder_attn.out_proj.bias"),
            quant,
            inits,
            extra,
            nodes,
            is_1d=False,
        )
        nodes.append(_pb_node("Add", f"{lp}_res2", [f"{lp}_x1", f"{lp}_xaout"], [f"{lp}_x2"]))

        # 3. Gelu FFN + residual
        emit_w1_ln(
            f"{lp}_ln3",
            f"{lp}_x2",
            f"{lp}_n3",
            store.get_f32(f"{base}.final_layer_norm.weight"),
            store.get_f32(f"{base}.final_layer_norm.bias"),
        )
        fc1_w = store.get_f32(f"{base}.fc1.weight")
        fc1_b = store.get_f32(f"{base}.fc1.bias")
        fc2_w = store.get_f32(f"{base}.fc2.weight")
        fc2_b = store.get_f32(f"{base}.fc2.bias")
        assert fc1_w.shape == (ffn_dim, d_model) and fc2_w.shape == (d_model, ffn_dim)
        emit_conv_pointwise(f"{lp}_fc1", f"{lp}_n3", f"{lp}_f1", fc1_w, fc1_b, quant, inits, extra, nodes, is_1d=False)
        nodes.append(_pb_node("Gelu", f"{lp}_gelu", [f"{lp}_f1"], [f"{lp}_f1g"]))
        emit_conv_pointwise(f"{lp}_fc2", f"{lp}_f1g", f"{lp}_f2", fc2_w, fc2_b, quant, inits, extra, nodes, is_1d=False)

        next_x = "y" if k == layer_count - 1 else f"{lp}_x3"
        nodes.append(_pb_node("Add", f"{lp}_res3", [f"{lp}_x2", f"{lp}_f2"], [next_x]))
        cur = next_x

    return _pb_model(
        graph_name,
        graph_inputs,
        graph_outputs,
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def build_final_norm_onnx(cfg: WhisperConfig, store: SafetensorsStore, *, ln_prescale: float) -> bytes:
    """Build final decoder LayerNorm graph: `[1, D, 1, 1] -> [1, D, 1, 1]`."""
    d_model = cfg.d_model
    w = store.get_f32("model.decoder.layer_norm.weight")
    b = store.get_f32("model.decoder.layer_norm.bias")
    assert w.shape == (d_model,) and b.shape == (d_model,)

    use_prescale = ln_prescale != 1.0
    eps_val = _prescaled_ln_eps(DEFAULT_LN_EPS, ln_prescale) if use_prescale else DEFAULT_LN_EPS

    inits: List[Tuple[str, np.ndarray]] = [
        ("fn_g", canonicalize_fp16(w.reshape(d_model, 1, 1), "decoder.layer_norm.weight")),
        ("fn_b", canonicalize_fp16(b.reshape(d_model, 1, 1), "decoder.layer_norm.bias")),
    ]
    nodes: List[bytes] = []
    ln_in = "x"
    if use_prescale:
        inits.append(("ln_alpha", canonicalize_fp16(np.array([ln_prescale], dtype=np.float32), "ln_alpha")))
        nodes.append(_pb_node("Mul", "fn_pre", ["x", "ln_alpha"], ["x_s"]))
        ln_in = "x_s"
    nodes.append(
        _pb_node(
            "LayerNormalization",
            "fn_ln",
            [ln_in, "fn_g", "fn_b"],
            ["y"],
            [_pb_attr_int("axis", 1), _pb_attr_float("epsilon", eps_val)],
        )
    )
    return _pb_model(
        "whisper_final_norm",
        [("x", [1, d_model, 1, 1])],
        [("y", [1, d_model, 1, 1])],
        nodes,
        initializers=inits,
        opset=21,
    )


def build_lm_head_chunk_onnx(
    cfg: WhisperConfig,
    lm_weight_slice: np.ndarray,
    vocab_start: int,
    *,
    quant: str,
) -> bytes:
    """Build one LM-head projection chunk: `[1, D, 1, 1] -> [1, vocab_count, 1, 1]`."""
    vocab_count, d_model = lm_weight_slice.shape
    assert d_model == cfg.d_model
    inits: List[Tuple[str, np.ndarray]] = []
    extra: List[bytes] = []
    nodes: List[bytes] = []
    emit_conv_pointwise(
        f"lm_{vocab_start}",
        "x",
        "logits",
        lm_weight_slice,
        None,
        quant,
        inits,
        extra,
        nodes,
        is_1d=False,
    )
    return _pb_model(
        f"whisper_lm_head_{vocab_start}",
        [("x", [1, d_model, 1, 1])],
        [("logits", [1, vocab_count, 1, 1])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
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
        description="Offline verified ANE exporter for OpenAI Whisper encoder-decoder ASR models."
    )
    ap.add_argument(
        "--model",
        default="openai/whisper-tiny",
        help="HuggingFace repo ID or local Whisper checkpoint directory (default: openai/whisper-tiny)",
    )
    ap.add_argument("--out", required=True, help="Output bundle directory")
    ap.add_argument("--target", choices=("h16", "h17"), default="h17", help="ANE target chip (default: h17)")
    ap.add_argument(
        "--max-target-positions",
        type=int,
        default=None,
        help="Decoder context length ctx_len (default: checkpoint config max_target_positions, typically 448)",
    )
    ap.add_argument(
        "--encoder-layers-per-chunk",
        type=int,
        default=1,
        help="Encoder layers per compiled chain chunk (default: 1)",
    )
    ap.add_argument(
        "--decoder-layers-per-chunk",
        type=int,
        default=2,
        help="Decoder layers per compiled chain chunk (1..3, default: 2)",
    )
    ap.add_argument(
        "--quant",
        choices=QUANT_CHOICES,
        default="fp16",
        help="Weight format for pointwise K=1 projections (default: fp16; int8/int4/pal4/pal8 supported)",
    )
    ap.add_argument(
        "--lm-head-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight format for lm_head chunks (default: inherits --quant)",
    )
    ap.add_argument(
        "--lm-head-chunk-size",
        type=int,
        default=16384,
        help="Vocabulary entries per lm_head chunk (default: 16384)",
    )
    ap.add_argument(
        "--ln-prescale",
        type=float,
        default=DEFAULT_LN_PRESCALE,
        help="Exact scale-invariant LayerNorm pre-scale (default: 0.0625 = 2^-4; 1.0 disables)",
    )
    ap.add_argument(
        "--mask-value",
        type=float,
        default=DEFAULT_MASK_VALUE,
        help="Additive FP16 causal attention mask value written to whisper.json (default: -1000.0)",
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

    if args.encoder_layers_per_chunk <= 0:
        ap.error("--encoder-layers-per-chunk must be positive")
    if not (1 <= args.decoder_layers_per_chunk <= 3):
        ap.error("--decoder-layers-per-chunk must be in 1..3 (maxStageInputs=16 -> 2 + 4*L <= 14)")
    if args.lm_head_chunk_size <= 0:
        ap.error("--lm-head-chunk-size must be positive")
    ln_prescale_f16 = _cast_fp16_no_warn(args.ln_prescale)
    if ln_prescale_f16 is None or ln_prescale_f16 <= 0.0:
        ap.error("--ln-prescale must be a finite positive FP16-representable float")
    mask_value_f16 = _cast_fp16_no_warn(args.mask_value)
    if mask_value_f16 is None or mask_value_f16 >= 0.0:
        ap.error("--mask-value must be a finite negative FP16-representable float")
    if args.jobs <= 0:
        ap.error("--jobs must be positive")

    lm_head_quant = args.lm_head_quant or args.quant
    vane_bin = detect_vane_bin(args.vane)
    out_dir = Path(args.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    t_all = time.monotonic()
    tmp_cache: Optional[tempfile.TemporaryDirectory[str]] = None
    if args.cache_dir:
        cache_root = Path(args.cache_dir).resolve()
    else:
        tmp_cache = tempfile.TemporaryDirectory(prefix="vane_whisper_hf_cache_")
        cache_root = Path(tmp_cache.name)

    try:
        model_dir = resolve_hf_model_dir(args.model, cache_root)
        cfg = load_whisper_config(model_dir)
        ctx_len = args.max_target_positions if args.max_target_positions is not None else cfg.max_target_positions
        if ctx_len < 2 or ctx_len > cfg.max_target_positions:
            raise ValueError(
                f"--max-target-positions {ctx_len} out of range [2, {cfg.max_target_positions}]"
            )
        store = SafetensorsStore(model_dir)

        print(
            f"[export] model={args.model} D={cfg.d_model} H={cfg.encoder_attention_heads} dh={cfg.head_dim} "
            f"encL={cfg.encoder_layers} decL={cfg.decoder_layers} F={cfg.encoder_ffn_dim} "
            f"mel={cfg.num_mel_bins}x{2 * cfg.max_source_positions} S={cfg.max_source_positions} "
            f"ctx={ctx_len} V={cfg.vocab_size} quant={args.quant} lm_head_quant={lm_head_quant} "
            f"ln_prescale={ln_prescale_f16}",
            flush=True,
        )

        # 1. Export embedding tables & copy tokenizer.json (+ optional generation_config.json)
        embed_f32 = store.get_f32("model.decoder.embed_tokens.weight")
        if embed_f32.shape != (cfg.vocab_size, cfg.d_model):
            raise ValueError(
                f"model.decoder.embed_tokens.weight shape {embed_f32.shape} != ({cfg.vocab_size}, {cfg.d_model})"
            )
        embed_f16 = canonicalize_fp16(embed_f32, "model.decoder.embed_tokens.weight")
        (out_dir / "embed.bin").write_bytes(embed_f16.tobytes(order="C"))

        dec_pos_f32 = store.get_f32("model.decoder.embed_positions.weight")
        if dec_pos_f32.shape != (cfg.max_target_positions, cfg.d_model):
            raise ValueError(
                f"model.decoder.embed_positions.weight shape {dec_pos_f32.shape} != ({cfg.max_target_positions}, {cfg.d_model})"
            )
        dec_pos_f16 = canonicalize_fp16(dec_pos_f32[:ctx_len], "model.decoder.embed_positions.weight")
        (out_dir / "dec_pos_embed.bin").write_bytes(dec_pos_f16.tobytes(order="C"))

        enc_pos_f32 = store.get_f32("model.encoder.embed_positions.weight")
        if enc_pos_f32.shape != (cfg.max_source_positions, cfg.d_model):
            raise ValueError(
                f"model.encoder.embed_positions.weight shape {enc_pos_f32.shape} != ({cfg.max_source_positions}, {cfg.d_model})"
            )
        # Channels-first [1, D, S] matching encoder_stem pos_embed input
        enc_pos_cf = canonicalize_fp16(enc_pos_f32.T.reshape(1, cfg.d_model, cfg.max_source_positions), "model.encoder.embed_positions.weight")
        (out_dir / "enc_pos_embed.bin").write_bytes(enc_pos_cf.tobytes(order="C"))

        shutil.copy2(model_dir / "tokenizer.json", out_dir / "tokenizer.json")
        gen_cfg_src = model_dir / "generation_config.json"
        if gen_cfg_src.exists():
            shutil.copy2(gen_cfg_src, out_dir / "generation_config.json")
        print(
            f"[export] wrote embed.bin ({embed_f16.nbytes:,} B), dec_pos_embed.bin ({dec_pos_f16.nbytes:,} B), "
            f"enc_pos_embed.bin ({enc_pos_cf.nbytes:,} B) + tokenizer.json",
            flush=True,
        )

        # Tied LM head (fallback to proj_out.weight if explicitly present)
        if store.has("proj_out.weight"):
            lm_head_w = store.get_f32("proj_out.weight")
        else:
            lm_head_w = embed_f32
        if lm_head_w.shape != (cfg.vocab_size, cfg.d_model):
            raise ValueError(f"lm_head weight shape {lm_head_w.shape} != ({cfg.vocab_size}, {cfg.d_model})")

        # 2. Build ONNX graphs for all chains
        jobs: List[CompileJob] = []
        encoder_refs: List[dict] = []
        decoder_refs: List[dict] = []
        lm_head_refs: List[dict] = []

        def add_job(label: str, onnx_bytes: bytes) -> None:
            cdir = out_dir / label
            jobs.append(
                CompileJob(
                    label=label,
                    onnx_bytes=onnx_bytes,
                    out_dir=cdir,
                    keep_onnx_path=(cdir / "model.onnx") if args.keep_onnx else None,
                )
            )

        add_job("encoder_stem", build_encoder_stem_onnx(cfg, store))

        enc_ranges: List[Tuple[int, int]] = [
            (ls, min(args.encoder_layers_per_chunk, cfg.encoder_layers - ls))
            for ls in range(0, cfg.encoder_layers, args.encoder_layers_per_chunk)
        ]
        for ci, (ls, lc) in enumerate(enc_ranges):
            rel = f"encoder/chunk_{ci:02d}"
            is_last = ls + lc == cfg.encoder_layers
            add_job(
                rel,
                build_encoder_chunk_onnx(
                    cfg,
                    store,
                    ls,
                    lc,
                    include_final_ln=is_last,
                    quant=args.quant,
                    ln_prescale=ln_prescale_f16,
                    graph_name=f"whisper_enc_chunk_{ci:02d}",
                ),
            )
            encoder_refs.append({"chain": f"{rel}/chain.json", "layer_start": ls, "layer_count": lc})

        add_job("cross_kv", build_cross_kv_onnx(cfg, store, quant=args.quant))

        dec_ranges: List[Tuple[int, int]] = [
            (ls, min(args.decoder_layers_per_chunk, cfg.decoder_layers - ls))
            for ls in range(0, cfg.decoder_layers, args.decoder_layers_per_chunk)
        ]
        for ci, (ls, lc) in enumerate(dec_ranges):
            rel = f"decoder/chunk_{ci:02d}"
            add_job(
                rel,
                build_decoder_chunk_onnx(
                    cfg,
                    store,
                    ls,
                    lc,
                    ctx_len=ctx_len,
                    quant=args.quant,
                    ln_prescale=ln_prescale_f16,
                    graph_name=f"whisper_dec_chunk_{ci:02d}",
                ),
            )
            decoder_refs.append({"chain": f"{rel}/chain.json", "layer_start": ls, "layer_count": lc})

        add_job("final_norm", build_final_norm_onnx(cfg, store, ln_prescale=ln_prescale_f16))

        for ci, vs in enumerate(range(0, cfg.vocab_size, args.lm_head_chunk_size)):
            vc = min(args.lm_head_chunk_size, cfg.vocab_size - vs)
            rel = f"lm_head/chunk_{ci:02d}"
            add_job(rel, build_lm_head_chunk_onnx(cfg, lm_head_w[vs : vs + vc], vs, quant=lm_head_quant))
            lm_head_refs.append({"chain": f"{rel}/chain.json", "vocab_start": vs, "vocab_count": vc})

        print(f"[export] built {len(jobs)} ONNX graphs; compiling with {args.jobs} workers...", flush=True)

        # 3. Compile & validate all chains in parallel
        total_stages = 0
        total_tasks = 0
        total_hwx_bytes = 0
        per_job_stats: List[Tuple[str, int, int, int, float]] = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = [
                pool.submit(compile_and_validate_job, j, vane_bin, args.target, args.skip_validate)
                for j in jobs
            ]
            try:
                for fut in concurrent.futures.as_completed(futs):
                    row = fut.result()
                    per_job_stats.append(row)
                    label, n_st, n_tasks, n_bytes, dt = row
                    total_stages += n_st
                    total_tasks += n_tasks
                    total_hwx_bytes += n_bytes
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

        # 4. Write whisper.json manifest
        manifest: dict = {
            "version": 1,
            "arch": "whisper",
            "model_name": str(args.model),
            "target": args.target,
            "quant": args.quant,
            "lm_head_quant": lm_head_quant,
            "d_model": cfg.d_model,
            "num_mel_bins": cfg.num_mel_bins,
            "max_source_positions": cfg.max_source_positions,
            "max_target_positions": ctx_len,
            "encoder_layers": cfg.encoder_layers,
            "decoder_layers": cfg.decoder_layers,
            "encoder_attention_heads": cfg.encoder_attention_heads,
            "decoder_attention_heads": cfg.decoder_attention_heads,
            "head_dim": cfg.head_dim,
            "encoder_ffn_dim": cfg.encoder_ffn_dim,
            "decoder_ffn_dim": cfg.decoder_ffn_dim,
            "vocab_size": cfg.vocab_size,
            "mask_value": mask_value_f16,
            "ln_prescale": ln_prescale_f16,
            "decoder_start_token_id": cfg.decoder_start_token_id,
            "bos_token_id": cfg.bos_token_id,
            "eos_token_id": cfg.eos_token_id,
            "embed_path": "embed.bin",
            "dec_pos_embed_path": "dec_pos_embed.bin",
            "enc_pos_embed_path": "enc_pos_embed.bin",
            "tokenizer_path": "tokenizer.json",
            "encoder_stem_chain": "encoder_stem/chain.json",
            "encoder_chunks": encoder_refs,
            "cross_kv_chain": "cross_kv/chain.json",
            "decoder_chunks": decoder_refs,
            "final_norm_chain": "final_norm/chain.json",
            "lm_head_chunks": lm_head_refs,
        }
        (out_dir / "whisper.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

        elapsed_all = time.monotonic() - t_all
        print(
            f"[done] exported {out_dir} in {elapsed_all:.1f}s: "
            f"{len(jobs)} chains, {total_stages} stages, {total_tasks} tasks, "
            f"{total_hwx_bytes / (1024 * 1024):.2f} MiB HWX total",
            flush=True,
        )
        return 0
    finally:
        if tmp_cache is not None:
            tmp_cache.cleanup()


if __name__ == "__main__":
    sys.exit(main())
