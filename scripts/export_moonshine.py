#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Offline verified ANE exporter for UsefulSensors Moonshine encoder-decoder ASR models.

Loads a HuggingFace Moonshine safetensors checkpoint (local directory or Hub repo ID,
e.g. `UsefulSensors/moonshine-tiny` or `UsefulSensors/moonshine-base`), writes:
  - `embed.bin`        ([vocab_size, d_model] raw little-endian FP16, -0.0 -> +0.0)
  - `tokenizer.json`   (copied from checkpoint; `generation_config.json` if present)
emits self-contained full-FP16 opset-21 ONNX graphs using native 1D `Conv` (k=1/3/7,
s=1/2/3), `Tanh`, `GroupNormalization(num_groups=1)`, `Gelu`, `Sigmoid`, weight-only
`LayerNormalization`, partial half-split RoPE (with offline interleaved->half-split
weight permutation on `self_attn.{q,k}_proj`), SwiGLU decoder MLPs, and multi-output
`Split`:
  - `encoder_stem/`     ([1, 127, t1_frames] framed raw audio -> [1, D, s_enc])
  - `encoder/chunk_XX/` ([1, D, s_enc] + enc_mask [1, 1, 1, s_enc] -> [1, D, s_enc],
                         final weight-only encoder LayerNorm fused on last chunk)
  - `cross_kv/`         ([1, D, s_enc] -> 2 * N_dec precomputed cross-K [1, H, d_h, s_enc]
                         and cross-V [1, H, s_enc, d_h] tensors, run once per utterance)
  - `decoder/chunk_XX/` (W=1 autoregressive decode with partial RoPE cos/sin
                         [1, 1, rotary_dim/2, 1], host self-KV cache, and fixed cross-KV)
  - `final_norm/`       (final weight-only decoder LayerNorm on [1, D, 1, 1])
  - `lm_head/chunk_XX/` (tied-weight vocabulary projection [1, D, 1, 1] -> [1, V_c, 1, 1];
                         single 32,768-vocab chunk by default)
compiles every graph with `vane compile-onnx --partition auto`, verifies
`verification == "semantic"` and `vane validate --check-tasks`, and writes
`manifest.json`.

Dependencies: Python 3 stdlib + NumPy only (zero PyTorch or onnxruntime required).
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import shutil
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional, Sequence, Tuple

import numpy as np

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _export_common import (  # noqa: E402
    DEFAULT_MASK_VALUE,
    CompileJob,
    SafetensorsStore,
    _cast_fp16_no_warn,
    _pb_attr_float,
    _pb_attr_int,
    _pb_attr_ints,
    _pb_model,
    _pb_node,
    _pb_tensor_i64,
    canonicalize_fp16,
    compile_and_validate_job,
    compile_server_elf_job,
    detect_vane_bin,
    emit_conv_pointwise,
    resolve_hf_model_dir as _resolve_hf_model_dir,
)

SAMPLE_RATE = 16000
CONV1_KERNEL = 127
CONV1_STRIDE = 64
CONV2_KERNEL = 7
CONV2_STRIDE = 3
CONV3_KERNEL = 3
CONV3_STRIDE = 2
DEFAULT_LN_EPS = 1e-5
DEFAULT_GN_EPS = 1e-5
# Exact power-of-two pre-scale (2^-5 = 1/32): keeps (x - mean)^2 within FP16
# up to |x - mean| = 8191 (real Moonshine encoder activations reach ~2730 before final LN).
DEFAULT_LN_PRESCALE = 1.0 / 32.0
DEFAULT_MAX_SECS = 10.0


def _prescaled_ln_eps(eps: float, prescale: float) -> float:
    """Compute FP16-floored epsilon for scale-invariant LayerNorm pre-scaling.

    Both explicit FP16 `Add` encoder LayerNorm and Vane's `LayerNormalization`
    lowering (`lowerLayerNorm` in `Vane/Frontend/Lower.lean` and
    `evalOnnxLayerNorm` in `Vane/Spec/OnnxGraphSem.lean`) quantize epsilon via
    `Float16.floatToF16CanonicalZero` into `.elemUnary (.scalarAdd epsBits)`,
    so clamping at `2^-24` prevents `epsilon < 2^-25` from underflowing to `0.0`.
    """
    eps_f = float(eps)
    pre_f = float(prescale)
    if not np.isfinite(eps_f) or eps_f <= 0.0:
        raise ValueError(f"LayerNorm eps must be positive and finite, got {eps!r}")
    if not np.isfinite(pre_f) or pre_f <= 0.0:
        raise ValueError(f"LayerNorm prescale must be positive and finite, got {prescale!r}")
    with np.errstate(over="ignore"):
        eps_f16 = np.float16(max(eps_f * pre_f * pre_f, 2.0 ** -24))
    if not np.isfinite(eps_f16):
        raise ValueError(f"prescaled LayerNorm eps ({eps_f} * {pre_f}^2) overflows finite FP16")
    return float(eps_f16)


def resolve_hf_model_dir(model_arg: str, cache_root: Path) -> Path:
    return _resolve_hf_model_dir(model_arg, cache_root, user_agent="vane-moonshine-exporter/1.0")


# ============================================================================
# Moonshine Config Parsing & RoPE Utilities
# ============================================================================


@dataclass
class MoonshineConfig:
    d_model: int
    intermediate_size: int
    encoder_layers: int
    decoder_layers: int
    num_heads: int
    head_dim: int
    rotary_dim: int
    raw_rotary_dim: int
    partial_rotary_factor: float
    rope_theta: float
    vocab_size: int
    max_position_embeddings: int
    bos_token_id: int
    eos_token_id: int
    pad_token_id: int
    decoder_start_token_id: int


def compute_stem_lengths(max_secs: float) -> Tuple[int, int, int, int]:
    """Compute `(max_samples, t1_frames, t2_frames, s_enc)` for a fixed audio window."""
    max_samples = int(round(max_secs * SAMPLE_RATE))
    if max_samples < CONV1_KERNEL:
        raise ValueError(f"max_secs={max_secs} produces {max_samples} samples < conv1_kernel={CONV1_KERNEL}")
    t1_frames = (max_samples - CONV1_KERNEL) // CONV1_STRIDE + 1
    if t1_frames < CONV2_KERNEL:
        raise ValueError(f"t1_frames={t1_frames} < conv2_kernel={CONV2_KERNEL}")
    t2_frames = (t1_frames - CONV2_KERNEL) // CONV2_STRIDE + 1
    if t2_frames < CONV3_KERNEL:
        raise ValueError(f"t2_frames={t2_frames} < conv3_kernel={CONV3_KERNEL}")
    s_enc = (t2_frames - CONV3_KERNEL) // CONV3_STRIDE + 1
    return max_samples, t1_frames, t2_frames, s_enc


def compute_rope_cos_sin(
    positions: np.ndarray,
    raw_rotary_dim: int,
    rope_theta: float,
) -> Tuple[np.ndarray, np.ndarray]:
    """Compute half-split RoPE `(cos, sin)` of shape `[1, 1, half_r, len(positions)]` in FP32."""
    inv_freq = 1.0 / (
        rope_theta ** (np.arange(0, raw_rotary_dim, 2, dtype=np.float64) / float(raw_rotary_dim))
    )
    pos = np.asarray(positions, dtype=np.float64).reshape(1, -1)
    angles = inv_freq[:, None] * pos  # [half_r, L]
    cos = np.cos(angles).astype(np.float32).reshape(1, 1, inv_freq.size, pos.shape[1])
    sin = np.sin(angles).astype(np.float32).reshape(1, 1, inv_freq.size, pos.shape[1])
    return cos, sin


def permute_interleaved_to_halfsplit(
    weight: np.ndarray,
    num_heads: int,
    head_dim: int,
    rotary_dim: int,
) -> np.ndarray:
    """Permute `[H * head_dim, D]` projection rows from HF interleaved pairs `(0,1,2,3,...)`
    into half-split pairs `(0,2,...,r-2, 1,3,...,r-1, r,...,head_dim-1)`.

    Applying the identical row permutation to both `q_proj` and `k_proj` preserves
    `Q @ K^T` identically while enabling contiguous Slice-based half-split RoPE on ANE.
    """
    out_dim, in_dim = weight.shape
    if out_dim != num_heads * head_dim:
        raise ValueError(f"Expected weight out_dim={num_heads * head_dim}, got {out_dim}")
    perm = list(range(0, rotary_dim, 2)) + list(range(1, rotary_dim, 2)) + list(range(rotary_dim, head_dim))
    return np.ascontiguousarray(weight.reshape(num_heads, head_dim, in_dim)[:, perm, :].reshape(out_dim, in_dim))


def _require_shape(arr: np.ndarray, expected: Tuple[int, ...], label: str) -> None:
    if arr.shape != expected:
        raise ValueError(f"{label} shape {arr.shape} != expected {expected}")


def load_moonshine_config(model_dir: Path) -> MoonshineConfig:
    cfg = json.loads((model_dir / "config.json").read_text(encoding="utf-8"))
    model_type = str(cfg.get("model_type", "")).lower()
    if model_type != "moonshine":
        raise ValueError(f"Unsupported model_type '{model_type}' (expected 'moonshine')")
    if cfg.get("attention_bias", False):
        raise ValueError("attention_bias=true is not supported")

    enc_act = str(cfg.get("encoder_hidden_act", "gelu")).lower()
    dec_act = str(cfg.get("decoder_hidden_act", "silu")).lower()
    if enc_act != "gelu":
        raise ValueError(f"Unsupported encoder_hidden_act '{enc_act}' (expected 'gelu')")
    if dec_act != "silu":
        raise ValueError(f"Unsupported decoder_hidden_act '{dec_act}' (expected 'silu')")

    d_model = int(cfg["hidden_size"])
    enc_heads = int(cfg["encoder_num_attention_heads"])
    dec_heads = int(cfg["decoder_num_attention_heads"])
    enc_kv = int(cfg.get("encoder_num_key_value_heads") or enc_heads)
    dec_kv = int(cfg.get("decoder_num_key_value_heads") or dec_heads)
    if enc_heads != dec_heads or enc_kv != enc_heads or dec_kv != dec_heads:
        raise ValueError(
            f"Expected matching MHA head counts (got enc={enc_heads}/{enc_kv}, dec={dec_heads}/{dec_kv})"
        )
    if enc_heads <= 0 or d_model % enc_heads != 0:
        raise ValueError(f"num_heads={enc_heads} must divide hidden_size={d_model}")
    head_dim = d_model // enc_heads

    rope_params = cfg.get("rope_parameters") or {}
    if cfg.get("rope_scaling") is not None or rope_params.get("rope_scaling") is not None:
        raise ValueError(
            f"rope_scaling is not supported (got rope_scaling={cfg.get('rope_scaling')!r}, "
            f"rope_parameters.rope_scaling={rope_params.get('rope_scaling')!r})"
        )
    prf_raw = rope_params.get("partial_rotary_factor")
    if prf_raw is None:
        prf_raw = cfg.get("partial_rotary_factor")
    partial_rotary_factor = 0.9 if prf_raw is None else float(prf_raw)
    if not np.isfinite(partial_rotary_factor) or partial_rotary_factor <= 0.0:
        raise ValueError(
            f"partial_rotary_factor must be a finite positive float, got {partial_rotary_factor!r}"
        )
    rope_theta_raw = rope_params.get("rope_theta")
    if rope_theta_raw is None:
        rope_theta_raw = cfg.get("rope_theta")
    rope_theta = 10000.0 if rope_theta_raw is None else float(rope_theta_raw)
    if not np.isfinite(rope_theta) or rope_theta <= 0.0:
        raise ValueError(f"rope_theta must be a finite positive float, got {rope_theta!r}")
    raw_rotary_dim = int(head_dim * partial_rotary_factor)
    half_r = len(range(0, raw_rotary_dim, 2))
    rotary_dim = 2 * half_r
    if rotary_dim <= 0 or rotary_dim > head_dim:
        raise ValueError(f"Invalid rotary_dim={rotary_dim} for head_dim={head_dim}")

    raw_pad_token_id = cfg.get("pad_token_id")
    pad_token_id = 2 if raw_pad_token_id is None else int(raw_pad_token_id)

    return MoonshineConfig(
        d_model=d_model,
        intermediate_size=int(cfg["intermediate_size"]),
        encoder_layers=int(cfg["encoder_num_hidden_layers"]),
        decoder_layers=int(cfg["decoder_num_hidden_layers"]),
        num_heads=enc_heads,
        head_dim=head_dim,
        rotary_dim=rotary_dim,
        raw_rotary_dim=raw_rotary_dim,
        partial_rotary_factor=partial_rotary_factor,
        rope_theta=rope_theta,
        vocab_size=int(cfg["vocab_size"]),
        max_position_embeddings=int(cfg.get("max_position_embeddings", 194)),
        bos_token_id=int(cfg.get("bos_token_id", 1)),
        eos_token_id=int(cfg.get("eos_token_id", 2)),
        pad_token_id=pad_token_id,
        decoder_start_token_id=int(cfg.get("decoder_start_token_id", 1)),
    )


# ============================================================================
# ONNX Graph Builders (Full FP16, Opset 21)
# ============================================================================


def _fused_self_qkv_permuted(
    store: SafetensorsStore,
    attn_prefix: str,
    cfg: MoonshineConfig,
) -> np.ndarray:
    """Load `q_proj`, `k_proj`, `v_proj` (`bias=False`), permute Q/K rows from
    interleaved to half-split RoPE layout, and concatenate into `[3*D, D]`.
    """
    d = cfg.d_model
    qw = permute_interleaved_to_halfsplit(
        store.get_f32(f"{attn_prefix}.q_proj.weight"), cfg.num_heads, cfg.head_dim, cfg.rotary_dim
    )
    kw = permute_interleaved_to_halfsplit(
        store.get_f32(f"{attn_prefix}.k_proj.weight"), cfg.num_heads, cfg.head_dim, cfg.rotary_dim
    )
    vw = store.get_f32(f"{attn_prefix}.v_proj.weight")
    _require_shape(qw, (d, d), f"{attn_prefix}.q_proj.weight")
    _require_shape(kw, (d, d), f"{attn_prefix}.k_proj.weight")
    _require_shape(vw, (d, d), f"{attn_prefix}.v_proj.weight")
    return np.concatenate([qw, kw, vw], axis=0)


def _emit_partial_rope(
    pfx: str,
    inp: str,
    cos_nm: str,
    sin_nm: str,
    out: str,
    has_passthrough: bool,
    nodes: List[bytes],
) -> None:
    """Emit half-split partial RoPE on `[1, H, head_dim, W]` along axis 2."""
    nodes.extend([
        _pb_node("Slice", f"{pfx}_s0", [inp, "c0", "c_half", "ax2", "c1"], [f"{pfx}_lo"]),
        _pb_node("Slice", f"{pfx}_s1", [inp, "c_half", "c_rot", "ax2", "c1"], [f"{pfx}_hi"]),
        _pb_node("Neg", f"{pfx}_neg", [f"{pfx}_hi"], [f"{pfx}_nhi"]),
        _pb_node("Mul", f"{pfx}_m1", [f"{pfx}_lo", cos_nm], [f"{pfx}_lc"]),
        _pb_node("Mul", f"{pfx}_m2", [f"{pfx}_nhi", sin_nm], [f"{pfx}_ns"]),
        _pb_node("Add", f"{pfx}_a1", [f"{pfx}_lc", f"{pfx}_ns"], [f"{pfx}_rlo"]),
        _pb_node("Mul", f"{pfx}_m3", [f"{pfx}_hi", cos_nm], [f"{pfx}_hc"]),
        _pb_node("Mul", f"{pfx}_m4", [f"{pfx}_lo", sin_nm], [f"{pfx}_ls"]),
        _pb_node("Add", f"{pfx}_a2", [f"{pfx}_hc", f"{pfx}_ls"], [f"{pfx}_rhi"]),
    ])
    cat_ins = [f"{pfx}_rlo", f"{pfx}_rhi"]
    if has_passthrough:
        nodes.append(_pb_node("Slice", f"{pfx}_s2", [inp, "c_rot", "c_dh", "ax2", "c1"], [f"{pfx}_pass"]))
        cat_ins.append(f"{pfx}_pass")
    nodes.append(_pb_node("Concat", f"{pfx}_cat", cat_ins, [out], [_pb_attr_int("axis", 2)]))


def build_encoder_stem_onnx(
    cfg: MoonshineConfig,
    store: SafetensorsStore,
    t1_frames: int,
    s_enc: int,
) -> bytes:
    """Build Moonshine audio frontend stem:
    `framed_audio [1, 127, t1_frames]` ->
      `Conv1D(127 -> D, k=1, s=1)` -> `Tanh` ->
      `GroupNormalization(num_groups=1, eps=1e-5)` ->
      `Conv1D(D -> 2*D, k=7, s=3, pads=[0, 0]) + bias` -> `Gelu` ->
      `Conv1D(2*D -> D, k=3, s=2, pads=[0, 0]) + bias` -> `Gelu` -> `[1, D, s_enc]`.
    """
    d = cfg.d_model
    wc1 = store.get_f32("model.encoder.conv1.weight")
    gn_w = store.get_f32("model.encoder.groupnorm.weight")
    gn_b = store.get_f32("model.encoder.groupnorm.bias")
    wc2 = store.get_f32("model.encoder.conv2.weight")
    bc2 = store.get_f32("model.encoder.conv2.bias")
    wc3 = store.get_f32("model.encoder.conv3.weight")
    bc3 = store.get_f32("model.encoder.conv3.bias")

    _require_shape(wc1, (d, 1, CONV1_KERNEL), "model.encoder.conv1.weight")
    _require_shape(gn_w, (d,), "model.encoder.groupnorm.weight")
    _require_shape(gn_b, (d,), "model.encoder.groupnorm.bias")
    _require_shape(wc2, (2 * d, d, CONV2_KERNEL), "model.encoder.conv2.weight")
    _require_shape(bc2, (2 * d,), "model.encoder.conv2.bias")
    _require_shape(wc3, (d, 2 * d, CONV3_KERNEL), "model.encoder.conv3.weight")
    _require_shape(bc3, (d,), "model.encoder.conv3.bias")

    wc1_1d = np.ascontiguousarray(wc1, dtype=np.float32).reshape(d, CONV1_KERNEL, 1)
    inits = [
        ("wc1", canonicalize_fp16(wc1_1d, "encoder.conv1.weight")),
        ("gn_w", canonicalize_fp16(gn_w, "encoder.groupnorm.weight")),
        ("gn_b", canonicalize_fp16(gn_b, "encoder.groupnorm.bias")),
        ("wc2", canonicalize_fp16(wc2, "encoder.conv2.weight")),
        ("bc2", canonicalize_fp16(bc2, "encoder.conv2.bias")),
        ("wc3", canonicalize_fp16(wc3, "encoder.conv3.weight")),
        ("bc3", canonicalize_fp16(bc3, "encoder.conv3.bias")),
    ]
    nodes = [
        _pb_node(
            "Conv",
            "conv1",
            ["audio_frames", "wc1"],
            ["c1"],
            [_pb_attr_ints("kernel_shape", [1]), _pb_attr_ints("strides", [1]), _pb_attr_ints("pads", [0, 0])],
        ),
        _pb_node("Tanh", "tanh1", ["c1"], ["t1"]),
        _pb_node(
            "GroupNormalization",
            "groupnorm",
            ["t1", "gn_w", "gn_b"],
            ["gn1"],
            [_pb_attr_int("num_groups", 1), _pb_attr_float("epsilon", DEFAULT_GN_EPS)],
        ),
        _pb_node(
            "Conv",
            "conv2",
            ["gn1", "wc2", "bc2"],
            ["c2"],
            [
                _pb_attr_ints("kernel_shape", [CONV2_KERNEL]),
                _pb_attr_ints("strides", [CONV2_STRIDE]),
                _pb_attr_ints("pads", [0, 0]),
            ],
        ),
        _pb_node("Gelu", "gelu2", ["c2"], ["g2"]),
        _pb_node(
            "Conv",
            "conv3",
            ["g2", "wc3", "bc3"],
            ["c3"],
            [
                _pb_attr_ints("kernel_shape", [CONV3_KERNEL]),
                _pb_attr_ints("strides", [CONV3_STRIDE]),
                _pb_attr_ints("pads", [0, 0]),
            ],
        ),
        _pb_node("Gelu", "gelu3", ["c3"], ["enc_in"]),
    ]
    return _pb_model(
        "moonshine_encoder_stem",
        [("audio_frames", [1, CONV1_KERNEL, t1_frames])],
        [("enc_in", [1, d, s_enc])],
        nodes,
        initializers=inits,
        opset=21,
    )


def build_encoder_chunk_onnx(
    cfg: MoonshineConfig,
    store: SafetensorsStore,
    layer_start: int,
    layer_count: int,
    *,
    s_enc: int,
    include_final_ln: bool,
    ln_prescale: float,
    graph_name: str,
) -> bytes:
    """Build one Moonshine encoder chunk:
    `x [1, D, s_enc]` + `enc_mask [1, 1, 1, s_enc]` -> `y [1, D, s_enc]`.

    Uses weight-only pre-scaled LayerNorm, fused QKV with offline interleaved->half-split
    weight permutation, baked FP16 partial RoPE cos/sin tables, bidirectional attention
    with additive `enc_mask`, and GELU FFN.
    """
    d = cfg.d_model
    n_heads = cfg.num_heads
    head_dim = cfg.head_dim
    rotary_dim = cfg.rotary_dim
    half_r = rotary_dim // 2
    ffn_dim = cfg.intermediate_size
    has_passthrough = rotary_dim < head_dim

    use_prescale = ln_prescale != 1.0
    eps_val = _prescaled_ln_eps(DEFAULT_LN_EPS, ln_prescale) if use_prescale else DEFAULT_LN_EPS

    enc_cos, enc_sin = compute_rope_cos_sin(np.arange(s_enc), cfg.raw_rotary_dim, cfg.rope_theta)

    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", canonicalize_fp16(np.array([head_dim ** -0.5], dtype=np.float32), "attn_scale")),
        ("ln_eps", canonicalize_fp16(np.array([eps_val], dtype=np.float32), "ln_eps")),
        ("enc_cos", canonicalize_fp16(enc_cos, "enc_cos")),
        ("enc_sin", canonicalize_fp16(enc_sin, "enc_sin")),
    ]
    if use_prescale:
        inits.append(("ln_alpha", canonicalize_fp16(np.array([ln_prescale], dtype=np.float32), "ln_alpha")))

    extra: List[bytes] = [
        _pb_tensor_i64("c0", [0]),
        _pb_tensor_i64("c1", [1]),
        _pb_tensor_i64("c_half", [half_r]),
        _pb_tensor_i64("c_rot", [rotary_dim]),
        _pb_tensor_i64("c_dh", [head_dim]),
        _pb_tensor_i64("ax1", [1]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_h", [1, n_heads, head_dim, s_enc]),
        _pb_tensor_i64("sh_3d", [1, d, s_enc]),
    ]
    nodes: List[bytes] = []

    def emit_cf3d_ln_nobias(pfx: str, inp: str, out: str, w: np.ndarray) -> None:
        _require_shape(w, (d,), f"{pfx}.weight")
        inits.append((f"{pfx}_g", canonicalize_fp16(w.reshape(1, d, 1, 1), f"{pfx}_g")))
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
            _pb_node("Mul", f"{pfx}_sc", [f"{pfx}_norm", f"{pfx}_g"], [f"{pfx}_out4"]),
            _pb_node("Squeeze", f"{pfx}_sqz", [f"{pfx}_out4", "ax2"], [out]),
        ])

    cur = "x"
    for k in range(layer_count):
        li = layer_start + k
        lp = f"e{li}"
        base = f"model.encoder.layers.{li}"

        # 1. Pre-attention weight-only LayerNorm + fused QKV + partial RoPE + attention
        emit_cf3d_ln_nobias(f"{lp}_ln1", cur, f"{lp}_n1", store.get_f32(f"{base}.input_layernorm.weight"))
        qkv_w = _fused_self_qkv_permuted(store, f"{base}.self_attn", cfg)
        emit_conv_pointwise(f"{lp}_qkv", f"{lp}_n1", f"{lp}_qkv_cat", qkv_w, None, "fp16", inits, extra, nodes, is_1d=True)
        nodes.extend([
            _pb_node(
                "Split",
                f"{lp}_qkv_sp",
                [f"{lp}_qkv_cat"],
                [f"{lp}_q", f"{lp}_k", f"{lp}_v"],
                [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)],
            ),
            _pb_node("Reshape", f"{lp}_rq", [f"{lp}_q", "sh_h"], [f"{lp}_qh"]),
            _pb_node("Reshape", f"{lp}_rk", [f"{lp}_k", "sh_h"], [f"{lp}_kh"]),
            _pb_node("Reshape", f"{lp}_rv", [f"{lp}_v", "sh_h"], [f"{lp}_vh"]),
        ])
        _emit_partial_rope(f"{lp}_rq", f"{lp}_qh", "enc_cos", "enc_sin", f"{lp}_qrot", has_passthrough, nodes)
        _emit_partial_rope(f"{lp}_rk", f"{lp}_kh", "enc_cos", "enc_sin", f"{lp}_krot", has_passthrough, nodes)
        nodes.extend([
            _pb_node("Mul", f"{lp}_qsc", [f"{lp}_qrot", "attn_scale"], [f"{lp}_qs"]),
            _pb_node("Transpose", f"{lp}_trq", [f"{lp}_qs"], [f"{lp}_qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Transpose", f"{lp}_trv", [f"{lp}_vh"], [f"{lp}_vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("MatMul", f"{lp}_mmqk", [f"{lp}_qt", f"{lp}_krot"], [f"{lp}_qk"]),
            _pb_node("Add", f"{lp}_addm", [f"{lp}_qk", "enc_mask"], [f"{lp}_qkm"]),
            _pb_node("Softmax", f"{lp}_sm", [f"{lp}_qkm"], [f"{lp}_probs"], [_pb_attr_int("axis", -1)]),
            _pb_node("MatMul", f"{lp}_mmav", [f"{lp}_probs", f"{lp}_vt"], [f"{lp}_avt"]),
            _pb_node("Transpose", f"{lp}_trav", [f"{lp}_avt"], [f"{lp}_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rav", [f"{lp}_avh", "sh_3d"], [f"{lp}_av"]),
        ])
        emit_conv_pointwise(
            f"{lp}_o",
            f"{lp}_av",
            f"{lp}_aout",
            store.get_f32(f"{base}.self_attn.o_proj.weight"),
            None,
            "fp16",
            inits,
            extra,
            nodes,
            is_1d=True,
        )
        nodes.append(_pb_node("Add", f"{lp}_res1", [cur, f"{lp}_aout"], [f"{lp}_x1"]))

        # 2. Pre-FFN weight-only LayerNorm + GELU MLP + residual
        emit_cf3d_ln_nobias(
            f"{lp}_ln2", f"{lp}_x1", f"{lp}_n2", store.get_f32(f"{base}.post_attention_layernorm.weight")
        )
        fc1_w = store.get_f32(f"{base}.mlp.fc1.weight")
        fc1_b = store.get_f32(f"{base}.mlp.fc1.bias")
        fc2_w = store.get_f32(f"{base}.mlp.fc2.weight")
        fc2_b = store.get_f32(f"{base}.mlp.fc2.bias")
        _require_shape(fc1_w, (ffn_dim, d), f"{base}.mlp.fc1.weight")
        _require_shape(fc1_b, (ffn_dim,), f"{base}.mlp.fc1.bias")
        _require_shape(fc2_w, (d, ffn_dim), f"{base}.mlp.fc2.weight")
        _require_shape(fc2_b, (d,), f"{base}.mlp.fc2.bias")
        emit_conv_pointwise(f"{lp}_fc1", f"{lp}_n2", f"{lp}_f1", fc1_w, fc1_b, "fp16", inits, extra, nodes, is_1d=True)
        nodes.append(_pb_node("Gelu", f"{lp}_gelu", [f"{lp}_f1"], [f"{lp}_f1g"]))
        emit_conv_pointwise(f"{lp}_fc2", f"{lp}_f1g", f"{lp}_f2", fc2_w, fc2_b, "fp16", inits, extra, nodes, is_1d=True)

        is_last = k == layer_count - 1
        next_x = "y" if (is_last and not include_final_ln) else f"{lp}_x2"
        nodes.append(_pb_node("Add", f"{lp}_res2", [f"{lp}_x1", f"{lp}_f2"], [next_x]))
        cur = next_x

    if include_final_ln:
        emit_cf3d_ln_nobias("enc_final_ln", cur, "y", store.get_f32("model.encoder.layer_norm.weight"))

    return _pb_model(
        graph_name,
        [("x", [1, d, s_enc]), ("enc_mask", [1, 1, 1, s_enc])],
        [("y", [1, d, s_enc])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def build_cross_kv_onnx(cfg: MoonshineConfig, store: SafetensorsStore, *, s_enc: int) -> bytes:
    """Build cross-attention K/V precomputation graph run ONCE per utterance:
    `enc_out [1, D, s_enc]` -> `2 * N_dec` outputs:
      `k_enc_i [1, H, d_h, s_enc]` and `v_enc_i [1, H, s_enc, d_h]` for `i = 0 .. N_dec - 1`.
    """
    d = cfg.d_model
    n_heads = cfg.num_heads
    head_dim = cfg.head_dim
    if s_enc < head_dim:
        raise ValueError(
            f"s_enc={s_enc} < head_dim={head_dim}: cross_kv transpose [1, {n_heads}, {head_dim}, {s_enc}] -> "
            f"[1, {n_heads}, {s_enc}, {head_dim}] requires s_enc >= head_dim (ane_hx_dma_tile bound)"
        )

    inits: List[Tuple[str, np.ndarray]] = []
    extra: List[bytes] = [_pb_tensor_i64("sh_h", [1, n_heads, head_dim, s_enc])]
    nodes: List[bytes] = []
    outputs: List[Tuple[str, Sequence[int]]] = []

    for li in range(cfg.decoder_layers):
        base = f"model.decoder.layers.{li}.encoder_attn"
        kw = store.get_f32(f"{base}.k_proj.weight")
        vw = store.get_f32(f"{base}.v_proj.weight")
        _require_shape(kw, (d, d), f"{base}.k_proj.weight")
        _require_shape(vw, (d, d), f"{base}.v_proj.weight")
        kv_w = np.concatenate([kw, vw], axis=0)

        emit_conv_pointwise(f"xkv_{li}", "enc_out", f"xkv_cat_{li}", kv_w, None, "fp16", inits, extra, nodes, is_1d=True)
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
        outputs.append((f"k_enc_{li}", [1, n_heads, head_dim, s_enc]))
        outputs.append((f"v_enc_{li}", [1, n_heads, s_enc, head_dim]))

    return _pb_model(
        "moonshine_cross_kv",
        [("enc_out", [1, d, s_enc])],
        outputs,
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def build_decoder_chunk_onnx(
    cfg: MoonshineConfig,
    store: SafetensorsStore,
    layer_start: int,
    layer_count: int,
    *,
    s_enc: int,
    max_dec_len: int,
    ln_prescale: float,
    graph_name: str,
) -> bytes:
    """Build one single-token (`W = 1`) Moonshine decoder chunk with partial RoPE,
    host self-KV cache, precomputed cross-KV tensors, and SwiGLU MLP.

    Inputs (5 + 4 * layer_count):
      - `x`          `[1, D, 1, 1]`
      - `cos`        `[1, 1, rotary_dim // 2, 1]`
      - `sin`        `[1, 1, rotary_dim // 2, 1]`
      - `self_mask`  `[1, 1, 1, max_dec_len]`
      - `cross_mask` `[1, 1, 1, s_enc]`
      - Per layer `k`:
        `self_k_cache_{k}` `[1, H, max_dec_len - 1, d_h]`
        `self_v_cache_{k}` `[1, H, max_dec_len - 1, d_h]`
        `cross_k_{k}`      `[1, H, d_h, s_enc]`
        `cross_v_{k}`      `[1, H, s_enc, d_h]`
    Outputs (1 + 2 * layer_count):
      - `y` `[1, D, 1, 1]`
      - Per layer `k`: `self_k_new_{k}` `[1, H, 1, d_h]`, `self_v_new_{k}` `[1, H, 1, d_h]`
    """
    d = cfg.d_model
    n_heads = cfg.num_heads
    head_dim = cfg.head_dim
    rotary_dim = cfg.rotary_dim
    half_r = rotary_dim // 2
    ffn_dim = cfg.intermediate_size
    p_len = max_dec_len - 1
    has_passthrough = rotary_dim < head_dim

    use_prescale = ln_prescale != 1.0
    eps_val = _prescaled_ln_eps(DEFAULT_LN_EPS, ln_prescale) if use_prescale else DEFAULT_LN_EPS

    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", canonicalize_fp16(np.array([head_dim ** -0.5], dtype=np.float32), "attn_scale")),
    ]
    if use_prescale:
        inits.append(("ln_alpha", canonicalize_fp16(np.array([ln_prescale], dtype=np.float32), "ln_alpha")))

    extra: List[bytes] = [
        _pb_tensor_i64("c0", [0]),
        _pb_tensor_i64("c1", [1]),
        _pb_tensor_i64("c_half", [half_r]),
        _pb_tensor_i64("c_rot", [rotary_dim]),
        _pb_tensor_i64("c_dh", [head_dim]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_hd1", [1, n_heads, head_dim, 1]),
        _pb_tensor_i64("sh_d1", [1, d, 1, 1]),
    ]
    nodes: List[bytes] = []

    graph_inputs: List[Tuple[str, Sequence[int]]] = [
        ("x", [1, d, 1, 1]),
        ("cos", [1, 1, half_r, 1]),
        ("sin", [1, 1, half_r, 1]),
        ("self_mask", [1, 1, 1, max_dec_len]),
        ("cross_mask", [1, 1, 1, s_enc]),
    ]
    graph_outputs: List[Tuple[str, Sequence[int]]] = [
        ("y", [1, d, 1, 1]),
    ]

    def emit_w1_ln_nobias(pfx: str, inp: str, out: str, w: np.ndarray) -> None:
        _require_shape(w, (d,), f"{pfx}.weight")
        inits.append((f"{pfx}_g", canonicalize_fp16(w.reshape(d, 1, 1), f"{pfx}_g")))
        ln_in = inp
        if use_prescale:
            ln_in = f"{pfx}_xs"
            nodes.append(_pb_node("Mul", f"{pfx}_pre", [inp, "ln_alpha"], [ln_in]))
        nodes.append(
            _pb_node(
                "LayerNormalization",
                f"{pfx}_ln",
                [ln_in, f"{pfx}_g"],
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
            (ck_in, [1, n_heads, head_dim, s_enc]),
            (cv_in, [1, n_heads, s_enc, head_dim]),
        ])
        graph_outputs.extend([
            (sk_out, [1, n_heads, 1, head_dim]),
            (sv_out, [1, n_heads, 1, head_dim]),
        ])

        # 1. Causal self-attention with partial RoPE
        emit_w1_ln_nobias(f"{lp}_ln1", cur, f"{lp}_n1", store.get_f32(f"{base}.input_layernorm.weight"))
        qkv_w = _fused_self_qkv_permuted(store, f"{base}.self_attn", cfg)
        emit_conv_pointwise(f"{lp}_qkv", f"{lp}_n1", f"{lp}_qkv_cat", qkv_w, None, "fp16", inits, extra, nodes, is_1d=False)
        nodes.extend([
            _pb_node(
                "Split",
                f"{lp}_qkv_sp",
                [f"{lp}_qkv_cat"],
                [f"{lp}_q", f"{lp}_k", f"{lp}_v"],
                [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)],
            ),
            _pb_node("Reshape", f"{lp}_rq", [f"{lp}_q", "sh_hd1"], [f"{lp}_qhd"]),
            _pb_node("Reshape", f"{lp}_rk", [f"{lp}_k", "sh_hd1"], [f"{lp}_khd"]),
            _pb_node("Reshape", f"{lp}_rv", [f"{lp}_v", "sh_hd1"], [f"{lp}_vhd"]),
            _pb_node("Transpose", f"{lp}_trv0", [f"{lp}_vhd"], [sv_out], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        ])
        _emit_partial_rope(f"{lp}_rq", f"{lp}_qhd", "cos", "sin", f"{lp}_qrot", has_passthrough, nodes)
        _emit_partial_rope(f"{lp}_rk", f"{lp}_khd", "cos", "sin", f"{lp}_krot", has_passthrough, nodes)
        nodes.extend([
            _pb_node("Mul", f"{lp}_qsc", [f"{lp}_qrot", "attn_scale"], [f"{lp}_qs"]),
            _pb_node("Transpose", f"{lp}_trq", [f"{lp}_qs"], [f"{lp}_qh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Transpose", f"{lp}_trk0", [f"{lp}_krot"], [sk_out], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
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
            store.get_f32(f"{base}.self_attn.o_proj.weight"),
            None,
            "fp16",
            inits,
            extra,
            nodes,
            is_1d=False,
        )
        nodes.append(_pb_node("Add", f"{lp}_res1", [cur, f"{lp}_aout"], [f"{lp}_x1"]))

        # 2. Cross-attention over precomputed fixed cross_k / cross_v (no RoPE)
        emit_w1_ln_nobias(
            f"{lp}_ln2", f"{lp}_x1", f"{lp}_n2", store.get_f32(f"{base}.post_attention_layernorm.weight")
        )
        emit_conv_pointwise(
            f"{lp}_xq",
            f"{lp}_n2",
            f"{lp}_xq_p",
            store.get_f32(f"{base}.encoder_attn.q_proj.weight"),
            None,
            "fp16",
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
            _pb_node("Add", f"{lp}_xaddm", [f"{lp}_xqk", "cross_mask"], [f"{lp}_xqkm"]),
            _pb_node("Softmax", f"{lp}_xsm", [f"{lp}_xqkm"], [f"{lp}_xprobs"], [_pb_attr_int("axis", -1)]),
            _pb_node("MatMul", f"{lp}_xmmav", [f"{lp}_xprobs", cv_in], [f"{lp}_xav"]),
            _pb_node("Transpose", f"{lp}_trxav", [f"{lp}_xav"], [f"{lp}_xavh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{lp}_rxav", [f"{lp}_xavh", "sh_d1"], [f"{lp}_xavf"]),
        ])
        emit_conv_pointwise(
            f"{lp}_xo",
            f"{lp}_xavf",
            f"{lp}_xaout",
            store.get_f32(f"{base}.encoder_attn.o_proj.weight"),
            None,
            "fp16",
            inits,
            extra,
            nodes,
            is_1d=False,
        )
        nodes.append(_pb_node("Add", f"{lp}_res2", [f"{lp}_x1", f"{lp}_xaout"], [f"{lp}_x2"]))

        # 3. Weight-only LayerNorm + SwiGLU MLP: fc1 -> Split(2) -> (lin, gate) -> silu(gate) * lin -> fc2
        emit_w1_ln_nobias(f"{lp}_ln3", f"{lp}_x2", f"{lp}_n3", store.get_f32(f"{base}.final_layernorm.weight"))
        fc1_w = store.get_f32(f"{base}.mlp.fc1.weight")
        fc1_b = store.get_f32(f"{base}.mlp.fc1.bias")
        fc2_w = store.get_f32(f"{base}.mlp.fc2.weight")
        fc2_b = store.get_f32(f"{base}.mlp.fc2.bias")
        _require_shape(fc1_w, (2 * ffn_dim, d), f"{base}.mlp.fc1.weight")
        _require_shape(fc1_b, (2 * ffn_dim,), f"{base}.mlp.fc1.bias")
        _require_shape(fc2_w, (d, ffn_dim), f"{base}.mlp.fc2.weight")
        _require_shape(fc2_b, (d,), f"{base}.mlp.fc2.bias")
        emit_conv_pointwise(f"{lp}_fc1", f"{lp}_n3", f"{lp}_f1", fc1_w, fc1_b, "fp16", inits, extra, nodes, is_1d=False)
        nodes.extend([
            _pb_node(
                "Split",
                f"{lp}_swsp",
                [f"{lp}_f1"],
                [f"{lp}_lin", f"{lp}_gate"],
                [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 2)],
            ),
            _pb_node("Sigmoid", f"{lp}_sig", [f"{lp}_gate"], [f"{lp}_gsig"]),
            _pb_node("Mul", f"{lp}_silu", [f"{lp}_gate", f"{lp}_gsig"], [f"{lp}_gact"]),
            _pb_node("Mul", f"{lp}_swmul", [f"{lp}_gact", f"{lp}_lin"], [f"{lp}_mid"]),
        ])
        emit_conv_pointwise(f"{lp}_fc2", f"{lp}_mid", f"{lp}_f2", fc2_w, fc2_b, "fp16", inits, extra, nodes, is_1d=False)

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


def build_final_norm_onnx(cfg: MoonshineConfig, store: SafetensorsStore, *, ln_prescale: float) -> bytes:
    """Build final weight-only decoder LayerNorm graph: `[1, D, 1, 1] -> [1, D, 1, 1]`."""
    d = cfg.d_model
    w = store.get_f32("model.decoder.norm.weight")
    _require_shape(w, (d,), "model.decoder.norm.weight")

    use_prescale = ln_prescale != 1.0
    eps_val = _prescaled_ln_eps(DEFAULT_LN_EPS, ln_prescale) if use_prescale else DEFAULT_LN_EPS

    inits: List[Tuple[str, np.ndarray]] = [
        ("fn_g", canonicalize_fp16(w.reshape(d, 1, 1), "decoder.norm.weight")),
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
            [ln_in, "fn_g"],
            ["y"],
            [_pb_attr_int("axis", 1), _pb_attr_float("epsilon", eps_val)],
        )
    )
    return _pb_model(
        "moonshine_final_norm",
        [("x", [1, d, 1, 1])],
        [("y", [1, d, 1, 1])],
        nodes,
        initializers=inits,
        opset=21,
    )


def build_lm_head_chunk_onnx(
    cfg: MoonshineConfig,
    lm_weight_slice: np.ndarray,
    vocab_start: int,
) -> bytes:
    """Build one full-FP16 LM-head projection chunk: `[1, D, 1, 1] -> [1, vocab_count, 1, 1]`."""
    vocab_count, d = lm_weight_slice.shape
    if d != cfg.d_model:
        raise ValueError(f"lm_head weight slice d={d} != cfg.d_model={cfg.d_model}")
    inits: List[Tuple[str, np.ndarray]] = []
    extra: List[bytes] = []
    nodes: List[bytes] = []
    emit_conv_pointwise(
        f"lm_{vocab_start}",
        "x",
        "logits",
        lm_weight_slice,
        None,
        "fp16",
        inits,
        extra,
        nodes,
        is_1d=False,
    )
    return _pb_model(
        f"moonshine_lm_head_{vocab_start}",
        [("x", [1, d, 1, 1])],
        [("logits", [1, vocab_count, 1, 1])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Offline verified full-FP16 ANE exporter for UsefulSensors Moonshine ASR models."
    )
    ap.add_argument(
        "--model",
        default="UsefulSensors/moonshine-tiny",
        help="HuggingFace repo ID or local Moonshine checkpoint directory (default: UsefulSensors/moonshine-tiny)",
    )
    ap.add_argument("--out", required=True, help="Output bundle directory")
    ap.add_argument("--target", choices=("h16", "h17"), default="h17", help="ANE target chip (default: h17)")
    ap.add_argument(
        "--max-secs",
        type=float,
        default=DEFAULT_MAX_SECS,
        help=f"Fixed audio window duration in seconds at 16 kHz (default: {DEFAULT_MAX_SECS:g})",
    )
    ap.add_argument(
        "--max-dec-len",
        type=int,
        default=None,
        help="Decoder KV cache capacity / max sequence length (default: checkpoint max_position_embeddings, 194)",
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
        help="Decoder layers per compiled chain chunk (1..2, default: 2)",
    )
    ap.add_argument(
        "--lm-head-chunk-size",
        type=int,
        default=32768,
        help="Vocabulary entries per lm_head chunk (default: 32768 = single chunk for Moonshine)",
    )
    ap.add_argument(
        "--ln-prescale",
        type=float,
        default=DEFAULT_LN_PRESCALE,
        help="Exact scale-invariant LayerNorm pre-scale (default: 0.03125 = 2^-5; 1.0 disables)",
    )
    ap.add_argument(
        "--mask-value",
        type=float,
        default=DEFAULT_MASK_VALUE,
        help="Additive FP16 attention mask value written to manifest.json (default: -1000.0)",
    )
    ap.add_argument("--vane", default=None, help="Path to vane binary (auto-detected from .lake/build/bin/vane)")
    ap.add_argument(
        "--jobs",
        type=int,
        default=min(os.cpu_count() or 4, 8),
        help="Parallel vane compilation worker threads",
    )
    ap.add_argument(
        "--server-elf",
        action="store_true",
        help="Compile each ONNX graph to a verified static VaneServer ELF64 binary (.elf + .meta.json) instead of HWX chains",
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

    if not np.isfinite(args.max_secs) or args.max_secs <= 0.0:
        ap.error("--max-secs must be a finite positive float")
    if args.encoder_layers_per_chunk <= 0:
        ap.error("--encoder-layers-per-chunk must be positive")
    if not (1 <= args.decoder_layers_per_chunk <= 2):
        ap.error("--decoder-layers-per-chunk must be 1 or 2 (maxStageInputs=16 -> 5 + 4*L <= 13)")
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

    max_samples, t1_frames, t2_frames, s_enc = compute_stem_lengths(args.max_secs)
    vane_bin = detect_vane_bin(args.vane)
    out_dir = Path(args.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    t_all = time.monotonic()
    tmp_cache: Optional[tempfile.TemporaryDirectory[str]] = None
    if args.cache_dir:
        cache_root = Path(args.cache_dir).resolve()
    else:
        tmp_cache = tempfile.TemporaryDirectory(prefix="vane_moonshine_hf_cache_")
        cache_root = Path(tmp_cache.name)

    try:
        model_dir = resolve_hf_model_dir(args.model, cache_root)
        cfg = load_moonshine_config(model_dir)
        if s_enc < cfg.head_dim:
            ap.error(
                f"--max-secs={args.max_secs:g} produces s_enc={s_enc} < head_dim={cfg.head_dim}; "
                "increase --max-secs so s_enc >= head_dim (required by cross_kv transpose ane_hx_dma_tile bound)"
            )
        max_dec_len = args.max_dec_len if args.max_dec_len is not None else cfg.max_position_embeddings
        if max_dec_len < 2:
            raise ValueError(f"--max-dec-len must be >= 2, got {max_dec_len}")
        store = SafetensorsStore(model_dir)

        print(
            f"[export] model={args.model} D={cfg.d_model} H={cfg.num_heads} dh={cfg.head_dim} "
            f"rotary={cfg.rotary_dim} encL={cfg.encoder_layers} decL={cfg.decoder_layers} "
            f"F={cfg.intermediate_size} max_secs={args.max_secs:g} T1={t1_frames} S_enc={s_enc} "
            f"max_dec_len={max_dec_len} V={cfg.vocab_size} dtype=fp16 ln_prescale={ln_prescale_f16}",
            flush=True,
        )

        # 1. Export embedding table & copy tokenizer.json (+ optional generation_config.json)
        embed_f32 = store.get_f32("model.decoder.embed_tokens.weight")
        if embed_f32.shape != (cfg.vocab_size, cfg.d_model):
            raise ValueError(
                f"model.decoder.embed_tokens.weight shape {embed_f32.shape} != ({cfg.vocab_size}, {cfg.d_model})"
            )
        embed_f16 = canonicalize_fp16(embed_f32, "model.decoder.embed_tokens.weight")
        (out_dir / "embed.bin").write_bytes(embed_f16.tobytes(order="C"))

        shutil.copy2(model_dir / "tokenizer.json", out_dir / "tokenizer.json")
        gen_cfg_src = model_dir / "generation_config.json"
        if gen_cfg_src.exists():
            shutil.copy2(gen_cfg_src, out_dir / "generation_config.json")
        print(f"[export] wrote embed.bin ({embed_f16.nbytes:,} B) + tokenizer.json", flush=True)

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
            keep_path = None
            if args.keep_onnx:
                keep_path = Path(f"{cdir}.onnx") if args.server_elf else (cdir / "model.onnx")
            jobs.append(
                CompileJob(
                    label=label,
                    onnx_bytes=onnx_bytes,
                    out_dir=cdir,
                    keep_onnx_path=keep_path,
                )
            )

        def stage_ref(rel: str) -> dict:
            if args.server_elf:
                return {"elf": f"{rel}.elf", "meta": f"{rel}.meta.json"}
            return {"chain": f"{rel}/chain.json"}

        add_job("encoder_stem", build_encoder_stem_onnx(cfg, store, t1_frames, s_enc))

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
                    s_enc=s_enc,
                    include_final_ln=is_last,
                    ln_prescale=ln_prescale_f16,
                    graph_name=f"moonshine_enc_chunk_{ci:02d}",
                ),
            )
            encoder_refs.append({**stage_ref(rel), "layer_start": ls, "layer_count": lc})

        add_job("cross_kv", build_cross_kv_onnx(cfg, store, s_enc=s_enc))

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
                    s_enc=s_enc,
                    max_dec_len=max_dec_len,
                    ln_prescale=ln_prescale_f16,
                    graph_name=f"moonshine_dec_chunk_{ci:02d}",
                ),
            )
            decoder_refs.append({**stage_ref(rel), "layer_start": ls, "layer_count": lc})

        add_job("final_norm", build_final_norm_onnx(cfg, store, ln_prescale=ln_prescale_f16))

        for ci, vs in enumerate(range(0, cfg.vocab_size, args.lm_head_chunk_size)):
            vc = min(args.lm_head_chunk_size, cfg.vocab_size - vs)
            rel = f"lm_head/chunk_{ci:02d}"
            add_job(rel, build_lm_head_chunk_onnx(cfg, lm_head_w[vs : vs + vc], vs))
            lm_head_refs.append({**stage_ref(rel), "vocab_start": vs, "vocab_count": vc})

        print(f"[export] built {len(jobs)} ONNX graphs; compiling with {args.jobs} workers...", flush=True)

        # 3. Compile & validate all stages in parallel
        total_stages = 0
        total_tasks = 0
        total_bytes = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            if args.server_elf:
                futs = [pool.submit(compile_server_elf_job, j, vane_bin, args.target) for j in jobs]
            else:
                futs = [
                    pool.submit(compile_and_validate_job, j, vane_bin, args.target, args.skip_validate)
                    for j in jobs
                ]
            try:
                for fut in concurrent.futures.as_completed(futs):
                    label, n_st, n_tasks, n_bytes, dt = fut.result()
                    total_stages += n_st
                    total_tasks += n_tasks
                    total_bytes += n_bytes
                    if args.server_elf:
                        print(
                            f"  [ok] {label:18s} stages={n_st:2d} elf={n_bytes / (1024 * 1024):6.2f} MiB ({dt:.2f}s)",
                            flush=True,
                        )
                    else:
                        vtag = "skipped" if args.skip_validate else "PASS"
                        print(
                            f"  [ok] {label:18s} stages={n_st:2d} tasks={n_tasks:4d} "
                            f"hwx={n_bytes / (1024 * 1024):6.2f} MiB validate={vtag} ({dt:.2f}s)",
                            flush=True,
                        )
            except Exception:
                for f in futs:
                    f.cancel()
                raise

        # 4. Write manifest.json
        top_refs: dict = (
            {
                "encoder_stem_elf": "encoder_stem.elf",
                "encoder_stem_meta": "encoder_stem.meta.json",
                "encoder_chunks": encoder_refs,
                "cross_kv_elf": "cross_kv.elf",
                "cross_kv_meta": "cross_kv.meta.json",
                "decoder_chunks": decoder_refs,
                "final_norm_elf": "final_norm.elf",
                "final_norm_meta": "final_norm.meta.json",
                "lm_head_chunks": lm_head_refs,
            }
            if args.server_elf
            else {
                "encoder_stem_chain": "encoder_stem/chain.json",
                "encoder_chunks": encoder_refs,
                "cross_kv_chain": "cross_kv/chain.json",
                "decoder_chunks": decoder_refs,
                "final_norm_chain": "final_norm/chain.json",
                "lm_head_chunks": lm_head_refs,
            }
        )
        manifest: dict = {
            "version": 1,
            **({"format": "vaneserver"} if args.server_elf else {}),
            "model_type": "moonshine",
            "model_name": str(args.model),
            "target": args.target,
            "dtype": "fp16",
            "d_model": cfg.d_model,
            "intermediate_size": cfg.intermediate_size,
            "num_heads": cfg.num_heads,
            "head_dim": cfg.head_dim,
            "rotary_dim": cfg.rotary_dim,
            "raw_rotary_dim": cfg.raw_rotary_dim,
            "partial_rotary_factor": cfg.partial_rotary_factor,
            "rope_theta": cfg.rope_theta,
            "rope_layout": "half_split_prepermuted",
            "encoder_layers": cfg.encoder_layers,
            "decoder_layers": cfg.decoder_layers,
            "vocab_size": cfg.vocab_size,
            "sample_rate": SAMPLE_RATE,
            "max_secs": args.max_secs,
            "max_samples": max_samples,
            "t1_frames": t1_frames,
            "t2_frames": t2_frames,
            "s_enc": s_enc,
            "max_dec_len": max_dec_len,
            "bos_id": cfg.bos_token_id,
            "eos_id": cfg.eos_token_id,
            "pad_id": cfg.pad_token_id,
            "decoder_start_token_id": cfg.decoder_start_token_id,
            "conv1_kernel": CONV1_KERNEL,
            "conv1_stride": CONV1_STRIDE,
            "conv2_kernel": CONV2_KERNEL,
            "conv2_stride": CONV2_STRIDE,
            "conv3_kernel": CONV3_KERNEL,
            "conv3_stride": CONV3_STRIDE,
            "ln_eps": DEFAULT_LN_EPS,
            "gn_eps": DEFAULT_GN_EPS,
            "ln_prescale": ln_prescale_f16,
            "mask_value": mask_value_f16,
            "embed_path": "embed.bin",
            "tokenizer_path": "tokenizer.json",
            **top_refs,
        }
        (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

        elapsed_all = time.monotonic() - t_all
        if args.server_elf:
            print(
                f"[done] exported {out_dir} in {elapsed_all:.1f}s: "
                f"{len(jobs)} VaneServer ELFs, {total_stages} stages, "
                f"{total_bytes / (1024 * 1024):.2f} MiB ELF total",
                flush=True,
            )
        else:
            print(
                f"[done] exported {out_dir} in {elapsed_all:.1f}s: "
                f"{len(jobs)} chains, {total_stages} stages, {total_tasks} tasks, "
                f"{total_bytes / (1024 * 1024):.2f} MiB HWX total",
                flush=True,
            )
        return 0
    finally:
        if tmp_cache is not None:
            tmp_cache.cleanup()


if __name__ == "__main__":
    sys.exit(main())
