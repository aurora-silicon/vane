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
  - `encoder_stem/`     ([1, num_mel_bins, 2*S] mel + [1, D, S] pos_embed -> [1, D, S];
                         num_mel_bins=80 for Whisper v1/v2, 128 for v3/v3-turbo)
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
    ONNX_FLOAT16,
    ONNX_INT4,
    ONNX_INT8,
    ONNX_INT64,
    ONNX_UINT4,
    ONNX_UINT8,
    CompileJob,
    SafetensorsStore,
    TensorMeta,
    _cast_fp16_no_warn,
    _download_hf_file,
    _encode_varint,
    _field_bytes,
    _field_str,
    _field_varint,
    _pb_attr_float,
    _pb_attr_int,
    _pb_attr_ints,
    _pb_model,
    _pb_node,
    _pb_tensor_fp16,
    _pb_tensor_i64,
    _pb_tensor_raw,
    _pb_value_info_fp16,
    canonicalize_fp16,
    compile_and_validate_job,
    compile_server_elf_job,
    detect_vane_bin,
    emit_conv_pointwise,
    lloyd_max_1d,
    pack_4bit_nibbles_lsb,
    quantize_sym_per_ch,
    resolve_hf_model_dir as _resolve_hf_model_dir,
)

QUANT_CHOICES = ("fp16", "int8", "int4", "pal4", "pal8")
DEFAULT_LN_EPS = 1e-5
DEFAULT_LN_PRESCALE = 1.0 / 16.0  # 2^-4: prevents FP16 (x - mean)^2 overflow up to |x - mean| = 4095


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
    return _resolve_hf_model_dir(model_arg, cache_root, user_agent="vane-whisper-exporter/1.0")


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


def _check_shape(name: str, got: Tuple[int, ...], want: Tuple[int, ...]) -> None:
    if got != want:
        raise ValueError(f"Weight '{name}' shape {got} != expected {want}")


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
    _check_shape(f"{attn_prefix}.q_proj.weight", qw.shape, (d_model, d_model))
    _check_shape(f"{attn_prefix}.k_proj.weight", kw.shape, (d_model, d_model))
    _check_shape(f"{attn_prefix}.v_proj.weight", vw.shape, (d_model, d_model))
    _check_shape(f"{attn_prefix}.q_proj.bias", qb.shape, (d_model,))
    _check_shape(f"{attn_prefix}.k_proj.bias", kb.shape, (d_model,))
    _check_shape(f"{attn_prefix}.v_proj.bias", vb.shape, (d_model,))
    return np.concatenate([qw, kw, vw], axis=0), np.concatenate([qb, kb, vb], axis=0)


def build_encoder_stem_onnx(cfg: WhisperConfig, store: SafetensorsStore) -> bytes:
    """Build Whisper audio frontend stem:
    `mel [1, num_mel_bins, 2*S]` + `pos_embed [1, D, S]` ->
      native 1D `Conv(num_mel_bins->D, k=3, s=1, pad=[1,1])` + `Gelu` ->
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
    _check_shape("model.encoder.conv1.weight", wc1.shape, (d_model, c_mel, 3))
    _check_shape("model.encoder.conv1.bias", bc1.shape, (d_model,))
    _check_shape("model.encoder.conv2.weight", wc2.shape, (d_model, d_model, 3))
    _check_shape("model.encoder.conv2.bias", bc2.shape, (d_model,))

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
        _check_shape(f"{pfx}.weight", w.shape, (d_model,))
        _check_shape(f"{pfx}.bias", b.shape, (d_model,))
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
        _check_shape(f"{base}.fc1.weight", fc1_w.shape, (ffn_dim, d_model))
        _check_shape(f"{base}.fc2.weight", fc2_w.shape, (d_model, ffn_dim))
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
        _check_shape(f"{base}.k_proj.weight", kw.shape, (d_model, d_model))
        _check_shape(f"{base}.v_proj.weight", vw.shape, (d_model, d_model))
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
        _check_shape(f"{pfx}.weight", w.shape, (d_model,))
        _check_shape(f"{pfx}.bias", b.shape, (d_model,))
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
        _check_shape(f"{base}.fc1.weight", fc1_w.shape, (ffn_dim, d_model))
        _check_shape(f"{base}.fc2.weight", fc2_w.shape, (d_model, ffn_dim))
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
    _check_shape("model.decoder.layer_norm.weight", w.shape, (d_model,))
    _check_shape("model.decoder.layer_norm.bias", b.shape, (d_model,))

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
    if d_model != cfg.d_model:
        raise ValueError(f"lm_head slice d_model {d_model} != expected {cfg.d_model}")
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
        "--encoder-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight format for encoder chunks and cross_kv (default: inherits --quant)",
    )
    ap.add_argument(
        "--decoder-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight format for decoder chunks (default: inherits --quant)",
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
        help="Exact scale-invariant LayerNorm pre-scale for encoder (and decoder unless --decoder-ln-prescale is set; default: 0.0625 = 2^-4; 1.0 disables)",
    )
    ap.add_argument(
        "--decoder-ln-prescale",
        type=float,
        default=None,
        help="Optional separate LayerNorm pre-scale for decoder chunks and final_norm (default: inherits --ln-prescale)",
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

    if args.encoder_layers_per_chunk <= 0:
        ap.error("--encoder-layers-per-chunk must be positive")
    if not (1 <= args.decoder_layers_per_chunk <= 3):
        ap.error("--decoder-layers-per-chunk must be in 1..3 (maxStageInputs=16 -> 2 + 4*L <= 14)")
    if args.lm_head_chunk_size <= 0:
        ap.error("--lm-head-chunk-size must be positive")
    ln_prescale_f16 = _cast_fp16_no_warn(args.ln_prescale)
    if ln_prescale_f16 is None or ln_prescale_f16 <= 0.0:
        ap.error("--ln-prescale must be a finite positive FP16-representable float")
    if args.decoder_ln_prescale is not None:
        dec_ln_prescale_f16 = _cast_fp16_no_warn(args.decoder_ln_prescale)
        if dec_ln_prescale_f16 is None or dec_ln_prescale_f16 <= 0.0:
            ap.error("--decoder-ln-prescale must be a finite positive FP16-representable float")
    else:
        dec_ln_prescale_f16 = ln_prescale_f16
    mask_value_f16 = _cast_fp16_no_warn(args.mask_value)
    if mask_value_f16 is None or mask_value_f16 >= 0.0:
        ap.error("--mask-value must be a finite negative FP16-representable float")
    if args.jobs <= 0:
        ap.error("--jobs must be positive")

    encoder_quant = args.encoder_quant or args.quant
    decoder_quant = args.decoder_quant or args.quant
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
            f"ctx={ctx_len} V={cfg.vocab_size} quant={args.quant} enc_quant={encoder_quant} "
            f"dec_quant={decoder_quant} lm_head_quant={lm_head_quant} "
            f"ln_prescale={ln_prescale_f16} dec_ln_prescale={dec_ln_prescale_f16}",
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
        has_gen_cfg = gen_cfg_src.exists()
        if has_gen_cfg:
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
                    quant=encoder_quant,
                    ln_prescale=ln_prescale_f16,
                    graph_name=f"whisper_enc_chunk_{ci:02d}",
                ),
            )
            encoder_refs.append({**stage_ref(rel), "layer_start": ls, "layer_count": lc})

        add_job("cross_kv", build_cross_kv_onnx(cfg, store, quant=encoder_quant))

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
                    quant=decoder_quant,
                    ln_prescale=dec_ln_prescale_f16,
                    graph_name=f"whisper_dec_chunk_{ci:02d}",
                ),
            )
            decoder_refs.append({**stage_ref(rel), "layer_start": ls, "layer_count": lc})

        add_job("final_norm", build_final_norm_onnx(cfg, store, ln_prescale=dec_ln_prescale_f16))

        for ci, vs in enumerate(range(0, cfg.vocab_size, args.lm_head_chunk_size)):
            vc = min(args.lm_head_chunk_size, cfg.vocab_size - vs)
            rel = f"lm_head/chunk_{ci:02d}"
            add_job(rel, build_lm_head_chunk_onnx(cfg, lm_head_w[vs : vs + vc], vs, quant=lm_head_quant))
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
                            f"  [ok] {label:18s} stages={n_st} elf={n_bytes / (1024 * 1024):6.2f} MiB ({dt:.2f}s)",
                            flush=True,
                        )
                    else:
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
            "arch": "whisper",
            "model_name": str(args.model),
            "target": args.target,
            "quant": args.quant,
            "encoder_quant": encoder_quant,
            "decoder_quant": decoder_quant,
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
            "decoder_ln_prescale": dec_ln_prescale_f16,
            "decoder_start_token_id": cfg.decoder_start_token_id,
            "bos_token_id": cfg.bos_token_id,
            "eos_token_id": cfg.eos_token_id,
            "embed_path": "embed.bin",
            "dec_pos_embed_path": "dec_pos_embed.bin",
            "enc_pos_embed_path": "enc_pos_embed.bin",
            "tokenizer_path": "tokenizer.json",
            **top_refs,
        }
        if has_gen_cfg:
            manifest["generation_config_path"] = "generation_config.json"
        (out_dir / "whisper.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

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
