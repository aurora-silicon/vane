#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Offline verified ANE exporter for Llama / SmolLM2 / Qwen2.5 / Qwen3 decoder models.

Loads a HuggingFace safetensors checkpoint (local directory or Hub repo ID),
writes `embed.bin` (raw little-endian FP16, `-0.0` canonicalized to `+0.0`),
copies `tokenizer.json`, emits self-contained opset-23 channels-first FP16 /
quantized / palettized ONNX graphs for:
  - `decode/chunk_XX/`   (W=1 single-token decode chunks with host KV cache)
  - `prefill/chunk_XX/`  (optional W=prefill_len multi-token prefill chunks)
  - `final_norm/`        (final RMSNormalization on `[1, D, 1, 1]`)
  - `lm_head/chunk_XX/`  (chunked vocabulary projection `[1, D, 1, 1] -> [1, Vc, 1, 1]`)
Qwen3 adds per-head `q_norm` / `k_norm` RMSNorm over `head_dim` between the Q/K
projections and RoPE (optional Q/K/V/O bias, tied or untied `lm_head`).
The exporter compiles every graph with `vane compile-onnx --partition auto`, verifies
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
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import AbstractSet, FrozenSet, List, Optional, Sequence, Tuple

import numpy as np

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _export_common import (  # noqa: E402
    DEFAULT_MASK_VALUE,
    INT4_CLIP_CHOICES,
    INT4_MSE_ALPHA_MIN,
    INT4_MSE_GRID_POINTS,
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
    detect_vane_bin,
    emit_conv1x1,
    lloyd_max_1d,
    pack_4bit_nibbles_lsb,
    quantize_sym_per_ch,
    resolve_hf_model_dir,
)

QUANT_CHOICES = ("int4", "pal4", "int8", "pal8", "fp16")


def _prescaled_rms_eps(rms_norm_eps: float, rms_prescale: float) -> float:
    """Compute FP16-floored epsilon for scale-invariant RMSNorm pre-scaling.

    Both the explicit FP16 `Add` prefill path (`w_len > 1`) and Vane's
    `RMSNormalization` lowering (`lowerRmsNorm` in `Vane/Frontend/Lower.lean`
    and `evalOnnxRmsNorm` in `Vane/Spec/OnnxGraphSem.lean`) quantize epsilon
    to IEEE-754 binary16 via `Float16.floatToF16CanonicalZero` into
    `.elemUnary (.scalarAdd epsBits)`. Clamping at the smallest positive FP16
    subnormal (`2^-24`) prevents `epsilon < 2^-25` from underflowing to `0.0`.
    """
    eps = float(rms_norm_eps)
    prescale = float(rms_prescale)
    if not np.isfinite(eps) or eps <= 0.0:
        raise ValueError(f"rms_norm_eps must be positive and finite, got {rms_norm_eps!r}")
    if not np.isfinite(prescale) or prescale <= 0.0:
        raise ValueError(f"rms_prescale must be positive and finite, got {rms_prescale!r}")
    with np.errstate(over="ignore"):
        eps_f16 = np.float16(max(eps * prescale * prescale, 2.0 ** -24))
    if not np.isfinite(eps_f16):
        raise ValueError(
            f"prescaled rms_norm_eps ({eps} * {prescale}^2) overflows finite FP16"
        )
    return float(eps_f16)


DEFAULT_QK_NORM_PRESCALE = 0.25

# NE quantized-weight MACs (`macProdQuant` in Vane/Spec/Machine.lean) turn any input
# with |x| >= 4096 into a sticky +-Inf. Qwen3 "massive activations" reach 4211 at the
# layer-2 down_proj input of Qwen3-0.6B (first token), so qwen3 exports fold 2^-3
# into up_proj and 2^3 into down_proj by default. Power-of-two folding keeps quantized
# integers and palettes unchanged; only int8 rows whose scale would drop below the
# smallest normal FP16 (2^-14) get clamped (486 of 86,016 up_proj rows in Qwen3-0.6B).
QWEN3_FFN_DOWN_PRESCALE = 0.125

# Smallest prescales whose value and reciprocal stay finite normal FP16. 1/2^-14 = 16384
# fits FP16, but ffn_down_prescale multiplies down_proj weights by its reciprocal, so it
# is held to 2^-10 to leave headroom for those weights.
MIN_POW2_PRESCALE = 2.0 ** -14
MIN_FFN_DOWN_PRESCALE = 2.0 ** -10

# The Qwen3 bundles verified on hardware use -10000.0 (as Qwen2.5 does). -1000.0 leaves
# too little margin against large unmasked Qwen3 scores (wide k_norm gains).
QWEN3_MASK_VALUE = -10000.0


def _is_pow2_le1(v: float, min_v: float = MIN_POW2_PRESCALE) -> bool:
    """True when v is an exact power of two in [min_v, 1] (min_v must be >= 2^-14)."""
    m, _ = np.frexp(v)
    return min_v <= v <= 1.0 and m == 0.5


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
    qk_norm: bool = False
    tie_word_embeddings: bool = False


# Generation prompt of Qwen3 Thinking-2507 chat templates: the assistant header
# followed by an open `<think>` block (Jinja `\n` escapes or literal newlines).
_QWEN3_THINKING_PREFILL = re.compile(r"<\|im_start\|>assistant(?:\\n|\n)<think>(?:\\n|\n)")

# Hybrid / MoE Qwen variants share the "qwen3" prefix but not the dense Qwen3 layer.
_UNSUPPORTED_QWEN_TYPES = {
    "qwen3_moe": "sparse MoE FFN",
    "qwen3_next": "hybrid Gated DeltaNet + gated attention layers",
    "qwen3_5": "hybrid Gated DeltaNet + gated attention layers",
    "qwen3_5_text": "hybrid Gated DeltaNet + gated attention layers",
    "qwen3_5_moe": "hybrid Gated DeltaNet + gated attention layers with sparse MoE FFN",
}


def _parse_rope_theta(cfg: dict) -> float:
    """Read rope_theta from `rope_theta` or transformers>=5 `rope_parameters`; reject scaled RoPE."""
    rope_params = cfg.get("rope_parameters")
    for src_name, src in (("rope_scaling", cfg.get("rope_scaling")), ("rope_parameters", rope_params)):
        if src is None:
            continue
        if not isinstance(src, dict):
            raise ValueError(f"{src_name} must be an object or null, got {src!r}")
        nested = sorted(k for k, v in src.items() if isinstance(v, dict))
        if nested:
            raise ValueError(
                f"nested {src_name} entries {nested} (per-layer-type RoPE) are not supported"
            )
        raw_type = src.get("rope_type")
        if raw_type is None:
            raw_type = src.get("type")
        rtype = "default" if raw_type is None else str(raw_type).lower()
        if rtype != "default":
            raise ValueError(f"RoPE scaling '{rtype}' ({src_name}) is not supported (only unscaled RoPE)")
    for src_name, src in (("config", cfg), ("rope_parameters", rope_params)):
        prf = src.get("partial_rotary_factor") if isinstance(src, dict) else None
        if prf is not None and float(prf) != 1.0:
            raise ValueError(
                f"partial_rotary_factor={prf} ({src_name}) is not supported (only full-head RoPE)"
            )
    theta = cfg.get("rope_theta")
    if theta is None and isinstance(rope_params, dict):
        theta = rope_params.get("rope_theta")
    return float(theta if theta is not None else 10000.0)


def load_decoder_config(model_dir: Path) -> DecoderConfig:
    cfg = json.loads((model_dir / "config.json").read_text(encoding="utf-8"))
    model_type = str(cfg.get("model_type", "llama")).lower()
    if model_type in ("llama", "smollm2", "mistral"):
        arch = "llama"
    elif model_type in ("qwen2", "qwen2_5"):
        arch = "qwen2"
    elif model_type == "qwen3":
        arch = "qwen3"
    elif model_type in _UNSUPPORTED_QWEN_TYPES:
        raise ValueError(
            f"Unsupported model_type '{model_type}' ({_UNSUPPORTED_QWEN_TYPES[model_type]}); "
            f"only dense Qwen3 (model_type 'qwen3') is supported"
        )
    else:
        raise ValueError(f"Unsupported model_type '{model_type}' (expected llama, qwen2 or qwen3)")
    if cfg.get("use_sliding_window", False):
        raise ValueError("use_sliding_window=true is not supported (expected full causal attention)")
    if cfg.get("sliding_window") is not None and cfg.get("use_sliding_window") is not False:
        raise ValueError(
            f"sliding_window={cfg['sliding_window']} without use_sliding_window=false is not supported "
            f"(expected full causal attention)"
        )
    layer_types = cfg.get("layer_types")
    if layer_types is not None:
        if not isinstance(layer_types, list):
            raise ValueError(f"layer_types must be a list or null, got {layer_types!r}")
        other = sorted({str(t) for t in layer_types if t != "full_attention"})
        if other:
            raise ValueError(f"layer_types {other} are not supported (only full_attention)")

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
    if not np.isfinite(rms_norm_eps) or rms_norm_eps <= 0.0:
        raise ValueError(f"rms_norm_eps must be positive and finite, got {rms_norm_eps!r}")
    rope_theta = _parse_rope_theta(cfg)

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
            # Qwen3 hybrid-thinking templates are ChatML plus an `enable_thinking`
            # switch that pre-fills an empty <think></think> block when disabled.
            # Qwen3 Thinking-2507 templates have no switch and always pre-fill an
            # open `<think>\n` after the assistant header.
            if "enable_thinking" in ct:
                chat_template = "qwen3"
            elif _QWEN3_THINKING_PREFILL.search(ct):
                chat_template = "qwen3_thinking"
            else:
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
        qk_norm=(arch == "qwen3"),
        tie_word_embeddings=bool(cfg.get("tie_word_embeddings", False)),
    )


def default_ffn_down_prescale(
    cfg: DecoderConfig,
    ffn_down_quant: Optional[str] = None,
    int8_layers: AbstractSet[int] = frozenset(),
) -> float:
    """Default exact power-of-two scale on the SwiGLU product feeding down_proj.

    The |x| < 4096 limit applies to quantized-weight MACs only, so an all-FP16
    down_proj (no `--int8-layers` override) needs no prescale.
    """
    if cfg.arch != "qwen3":
        return 1.0
    if ffn_down_quant == "fp16" and not int8_layers:
        return 1.0
    return QWEN3_FFN_DOWN_PRESCALE


def resolve_mask_value(cli_value: Optional[float], cfg: DecoderConfig) -> float:
    """Return `--mask-value` when given, else the per-architecture default."""
    if cli_value is not None:
        return cli_value
    return QWEN3_MASK_VALUE if cfg.arch == "qwen3" else DEFAULT_MASK_VALUE


def select_lm_head_weight(cfg: DecoderConfig, store: SafetensorsStore, embed_f32: np.ndarray) -> np.ndarray:
    """Return the LM-head matrix: the embedding when tied, else `lm_head.weight` (required)."""
    if cfg.tie_word_embeddings:
        return embed_f32
    if not store.has("lm_head.weight"):
        raise ValueError("tie_word_embeddings is false but the checkpoint has no lm_head.weight")
    return store.get_f32("lm_head.weight")


def build_rope_tables(ctx_len: int, head_dim: int, rope_theta: float) -> Tuple[np.ndarray, np.ndarray]:
    """Precompute canonicalized FP16 RoPE cos/sin tables `[ctx_len, head_dim // 2]`.

    Matches `BuildRoPETable` in `cmd/vane-llm/engine.go` bit-for-bit: float64 inverse
    frequencies and trig, narrowed to float32 then IEEE-754 binary16 with `-0.0`
    canonicalized to `+0.0`.
    """
    half = head_dim // 2
    j = np.arange(half, dtype=np.float64)
    inv_freq = 1.0 / np.power(np.float64(rope_theta), (2.0 * j) / float(head_dim))
    pos = np.arange(ctx_len, dtype=np.float64)[:, None]
    angles = pos * inv_freq[None, :]
    cos_f16 = canonicalize_fp16(np.cos(angles).astype(np.float32), "cos_table")
    sin_f16 = canonicalize_fp16(np.sin(angles).astype(np.float32), "sin_table")
    return cos_f16, sin_f16


def canonicalize_fp16_u16(val: float, name: str = "scalar") -> int:
    """Convert a finite scalar to its canonicalized IEEE-754 binary16 `uint16` bit pattern."""
    arr = canonicalize_fp16(np.array([val], dtype=np.float32), name)
    return int(arr.view(np.uint16)[0])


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
    qk_norm_prescale: float = DEFAULT_QK_NORM_PRESCALE,
    ffn_down_prescale: float = 1.0,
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

    When `cfg.qk_norm` (Qwen3), each Q/K head is RMS-normalized over `head_dim`
    before RoPE. `qk_norm_prescale` (a power of two in (0, 1]) is folded exactly
    into the q_proj / k_proj weights, with `eps_s = max(eps * alpha^2, 2^-24)`,
    so `q * q` stays finite in FP16 for |q| up to 256 / alpha. W=1 normalizes
    `[1, H, d_h, 1]` with RMSNormalization(axis=2); W>1 transposes to
    `[1, H, W, d_h]` and normalizes with axis=3 (both reduce on the PE).

    `ffn_down_prescale` (a power of two in (0, 1]) scales up_proj by alpha and
    down_proj by 1/alpha, so the SwiGLU product entering down_proj shrinks by
    alpha with an unchanged result; this keeps quantized down_proj inputs below
    the NE |x| < 4096 limit for models with massive activations.
    """
    assert layer_count >= 1
    assert 1 <= w_len < ctx_len
    if cfg.qk_norm and not _is_pow2_le1(qk_norm_prescale):
        raise ValueError(f"qk_norm_prescale must be a power of two in [2^-14, 1], got {qk_norm_prescale}")
    if not _is_pow2_le1(ffn_down_prescale, MIN_FFN_DOWN_PRESCALE):
        raise ValueError(f"ffn_down_prescale must be a power of two in [2^-10, 1], got {ffn_down_prescale}")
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
    eps_unscaled = _prescaled_rms_eps(cfg.rms_norm_eps, 1.0)
    eps_prescaled = _prescaled_rms_eps(cfg.rms_norm_eps, rms_prescale)
    qk_eps = _prescaled_rms_eps(cfg.rms_norm_eps, qk_norm_prescale)

    inits: List[Tuple[str, np.ndarray]] = [
        ("attn_scale", canonicalize_fp16(np.array([head_dim ** -0.5], dtype="<f2"), "attn_scale")),
    ]
    if use_prescale:
        inits.append(("rms_alpha", canonicalize_fp16(np.array([rms_prescale], dtype="<f2"), "rms_alpha")))
    if w_len > 1:
        inits.append(("rms_eps", canonicalize_fp16(np.array([eps_unscaled], dtype="<f2"), "rms_eps")))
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
        eps_val = eps_prescaled if prescale else eps_unscaled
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

    def emit_head_rmsnorm(pfx: str, inp: str, out: str, scale_w: np.ndarray) -> None:
        # Per-head RMSNorm over head_dim on [1, H, d_h, W] (Qwen3 q_norm / k_norm).
        if w_len == 1:
            # [1, H, d_h, 1]: reduce over (d_h, 1) with axis=2 -- no transposes.
            inits.append((f"{pfx}_sc", canonicalize_fp16(scale_w.reshape(head_dim, 1), f"{pfx}_sc")))
            nodes.append(
                _pb_node(
                    "RMSNormalization",
                    f"{pfx}_rms",
                    [inp, f"{pfx}_sc"],
                    [out],
                    [_pb_attr_int("axis", 2), _pb_attr_float("epsilon", qk_eps)],
                )
            )
            return
        # W > 1: an H-only reduction with W > 1 is not lowerable, so normalize the
        # [1, H, W, d_h] view over its last axis and transpose back for RoPE.
        inits.append((f"{pfx}_sc", canonicalize_fp16(scale_w.reshape(head_dim), f"{pfx}_sc")))
        nodes.extend([
            _pb_node("Transpose", f"{pfx}_t0", [inp], [f"{pfx}_tw"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node(
                "RMSNormalization",
                f"{pfx}_rms",
                [f"{pfx}_tw", f"{pfx}_sc"],
                [f"{pfx}_twn"],
                [_pb_attr_int("axis", 3), _pb_attr_float("epsilon", qk_eps)],
            ),
            _pb_node("Transpose", f"{pfx}_t1", [f"{pfx}_twn"], [out], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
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
        if ffn_down_prescale != 1.0:
            up_w = up_w * ffn_down_prescale
            down_w = down_w * (1.0 / ffn_down_prescale)
        if cfg.qk_norm:
            q_norm_w = store.get_f32(f"{base}.self_attn.q_norm.weight")
            k_norm_w = store.get_f32(f"{base}.self_attn.k_norm.weight")
            assert q_norm_w.shape == (head_dim,), f"layer {li} q_norm shape {q_norm_w.shape}"
            assert k_norm_w.shape == (head_dim,), f"layer {li} k_norm shape {k_norm_w.shape}"
            # Exact power-of-two pre-scale folded into the projections (and biases);
            # per-head RMSNorm is scale-invariant up to the matching eps_s.
            q_w = q_w * qk_norm_prescale
            k_w = k_w * qk_norm_prescale
            q_b = None if q_b is None else q_b * qk_norm_prescale
            k_b = None if k_b is None else k_b * qk_norm_prescale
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

        # 2. Optional Qwen3 per-head q_norm / k_norm, then half-split RoPE on Q and K
        q_heads = f"{lp}_qh"
        k_heads = f"{lp}_kh"
        if cfg.qk_norm:
            emit_head_rmsnorm(f"{lp}_qnorm", q_heads, f"{lp}_qhn", q_norm_w)
            emit_head_rmsnorm(f"{lp}_knorm", k_heads, f"{lp}_khn", k_norm_w)
            q_heads = f"{lp}_qhn"
            k_heads = f"{lp}_khn"
        emit_rope(f"{lp}_ropeq", q_heads, f"{lp}_qrot")
        emit_rope(f"{lp}_ropek", k_heads, f"{lp}_krot")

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
    eps_val = _prescaled_rms_eps(cfg.rms_norm_eps, rms_prescale)
    if rms_prescale != 1.0:
        inits.append(("rms_alpha", canonicalize_fp16(np.array([rms_prescale], dtype="<f2"), "rms_alpha")))
        nodes.append(_pb_node("Mul", "fn_pre", ["x", "rms_alpha"], ["x_s"]))
        rms_in = "x_s"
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


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Offline verified ANE exporter for Llama / SmolLM2 / Qwen2.5 / Qwen3 decoder models."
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
        "--qk-norm-prescale",
        type=float,
        default=DEFAULT_QK_NORM_PRESCALE,
        help="Qwen3 only: exact power-of-two pre-scale in [2^-14, 1] folded into q_proj/k_proj before "
        "per-head q_norm/k_norm (default: 0.25)",
    )
    ap.add_argument(
        "--ffn-down-prescale",
        type=float,
        default=None,
        help="Exact power-of-two scale in [2^-10, 1] folded into up_proj (and 1/x into down_proj) to keep "
        "down_proj inputs below the NE quantized-MAC |x| < 4096 limit "
        "(default: 0.125 for qwen3 with quantized down_proj, 1.0 otherwise)",
    )
    ap.add_argument(
        "--mask-value",
        type=float,
        default=None,
        help="Additive FP16 attention mask value written to model.json "
        "(default: -10000.0 for qwen3, -1000.0 otherwise; e.g. -10000.0 for Qwen2.5)",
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
    ap.add_argument(
        "--server-elf",
        action="store_true",
        help="Compile a persistent multi-slot VaneServer static ELF64 (model.elf + model.bundle + "
        "server_meta.json) via `vane compile-llm-server` instead of per-chunk `vane compile-onnx`",
    )
    ap.add_argument(
        "--max-slots",
        type=int,
        default=4,
        help="Persistent KV-cache slot count in --server-elf mode (default: 4, must be >= 2)",
    )
    ap.add_argument(
        "--top-k",
        type=int,
        default=64,
        help="Top-K logits written per slot in SHM_SLOT in --server-elf mode (default: 64)",
    )
    ap.add_argument(
        "--max-prefill-tokens",
        type=int,
        default=None,
        help="Maximum tokens per PREFILL_CHUNK request in --server-elf mode (default: ctx_len)",
    )
    ap.add_argument(
        "--no-prefill",
        action="store_true",
        help="Omit prefill chains (equivalent to --prefill-len 0, for decode-only resident models)",
    )
    args = ap.parse_args(argv)

    prefill_len = 0 if args.no_prefill else args.prefill_len

    if args.ctx_len < 2:
        ap.error("--ctx-len must be >= 2")
    if prefill_len < 0 or (prefill_len > 0 and (prefill_len <= 1 or prefill_len >= args.ctx_len)):
        ap.error("--prefill-len must be 0 or satisfy 1 < prefill_len < ctx_len")
    if not (1 <= args.layers_per_chunk <= 6):
        ap.error("--layers-per-chunk must be in 1..6 (maxStageInputs=16 -> 4 + 2*L <= 16)")
    if args.lm_head_chunk_size <= 0:
        ap.error("--lm-head-chunk-size must be positive")
    rms_prescale_f16 = _cast_fp16_no_warn(args.rms_prescale)
    if rms_prescale_f16 is None or rms_prescale_f16 <= 0.0:
        ap.error("--rms-prescale must be a finite positive FP16-representable float")
    if args.mask_value is not None:
        mask_f16 = _cast_fp16_no_warn(args.mask_value)
        if mask_f16 is None or mask_f16 >= 0.0:
            ap.error("--mask-value must be a finite negative FP16-representable float")
    if args.jobs <= 0:
        ap.error("--jobs must be positive")
    if not _is_pow2_le1(args.qk_norm_prescale):
        ap.error("--qk-norm-prescale must be a power of two in [2^-14, 1]")
    if args.ffn_down_prescale is not None and not _is_pow2_le1(args.ffn_down_prescale, MIN_FFN_DOWN_PRESCALE):
        ap.error("--ffn-down-prescale must be a power of two in [2^-10, 1]")
    if args.server_elf:
        if args.target != "h17":
            ap.error("--server-elf requires --target h17")
        if args.max_slots < 2:
            ap.error("--max-slots must be >= 2")
        if args.top_k < 1:
            ap.error("--top-k must be >= 1")
        if args.max_prefill_tokens is not None:
            if args.max_prefill_tokens < 1 or args.max_prefill_tokens > args.ctx_len:
                ap.error("--max-prefill-tokens must be in 1..ctx_len")
            if prefill_len > 0 and args.max_prefill_tokens < prefill_len:
                ap.error("--max-prefill-tokens must be >= --prefill-len")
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
        ffn_down_prescale = (
            args.ffn_down_prescale
            if args.ffn_down_prescale is not None
            else default_ffn_down_prescale(cfg, ffn_down_quant, int8_layers)
        )
        mask_value_f16 = _cast_fp16_no_warn(resolve_mask_value(args.mask_value, cfg))
        assert mask_value_f16 is not None
        if prefill_len > 0 and prefill_len < cfg.head_dim and prefill_len % 32 != 0:
            raise ValueError(
                f"--prefill-len {prefill_len} < head_dim ({cfg.head_dim}) must be a multiple of 32 "
                f"for 64-byte DMA-aligned KV transpose concat (try --prefill-len 32 or 64)"
            )
        if args.server_elf and args.top_k > cfg.vocab_size:
            raise ValueError(f"--top-k ({args.top_k}) exceeds model vocab_size ({cfg.vocab_size})")
        store = SafetensorsStore(model_dir)

        print(
            f"[export] model={args.model} arch={cfg.arch} L={cfg.num_layers} D={cfg.hidden_size} "
            f"Hq={cfg.num_heads} Hkv={cfg.num_kv_heads} dh={cfg.head_dim} MLP={cfg.intermediate_size} "
            f"V={cfg.vocab_size} ctx={args.ctx_len} prefill={prefill_len} "
            f"lpc={args.layers_per_chunk} attn_quant={attn_quant} "
            f"ffn_gate_up_quant={ffn_gate_up_quant} ffn_down_quant={ffn_down_quant} "
            f"lm_head_quant={args.lm_head_quant} int4_clip={args.int4_clip} "
            f"int8_layers={format_layer_spec(int8_layers)} ffn_down_prescale={ffn_down_prescale} "
            f"mask_value={mask_value_f16}"
            + (f" qk_norm_prescale={args.qk_norm_prescale}" if cfg.qk_norm else "")
            + (
                f" server_elf=true max_slots={args.max_slots} top_k={args.top_k}"
                if args.server_elf
                else ""
            ),
            flush=True,
        )

        # 1. Export embedding table (embed.bin) and copy tokenizer.json
        embed_f32 = store.get_f32("model.embed_tokens.weight")
        if embed_f32.shape != (cfg.vocab_size, cfg.hidden_size):
            raise ValueError(
                f"model.embed_tokens.weight shape {embed_f32.shape} != ({cfg.vocab_size}, {cfg.hidden_size})"
            )
        embed_f16 = canonicalize_fp16(embed_f32, "model.embed_tokens.weight")
        shutil.copy2(model_dir / "tokenizer.json", out_dir / "tokenizer.json")

        lm_head_w = select_lm_head_weight(cfg, store, embed_f32)
        if lm_head_w.shape != (cfg.vocab_size, cfg.hidden_size):
            raise ValueError(f"lm_head weight shape {lm_head_w.shape} != ({cfg.vocab_size}, {cfg.hidden_size})")

        layer_ranges: List[Tuple[int, int]] = [
            (ls, min(args.layers_per_chunk, cfg.num_layers - ls))
            for ls in range(0, cfg.num_layers, args.layers_per_chunk)
        ]

        if args.server_elf:
            tmp_stage: Optional[tempfile.TemporaryDirectory[str]] = None
            if args.keep_onnx:
                stage_dir = out_dir
            else:
                tmp_stage = tempfile.TemporaryDirectory(prefix="vane_llm_onnx_", dir=out_dir)
                stage_dir = Path(tmp_stage.name)
            try:
                (stage_dir / "embed.bin").write_bytes(embed_f16.tobytes(order="C"))
                cos_f16, sin_f16 = build_rope_tables(args.ctx_len, cfg.head_dim, cfg.rope_theta)
                (stage_dir / "cos.bin").write_bytes(cos_f16.tobytes(order="C"))
                (stage_dir / "sin.bin").write_bytes(sin_f16.tobytes(order="C"))
                mask_fp16_u16 = canonicalize_fp16_u16(mask_value_f16, "mask_value")
                print(
                    f"[export] wrote embed.bin ({embed_f16.nbytes:,} B), cos.bin ({cos_f16.nbytes:,} B), "
                    f"sin.bin ({sin_f16.nbytes:,} B), tokenizer.json",
                    flush=True,
                )

                def write_onnx(rel_path: str, data: bytes) -> str:
                    p = stage_dir / rel_path
                    p.parent.mkdir(parents=True, exist_ok=True)
                    p.write_bytes(data)
                    return rel_path

                decode_onnx_refs: List[dict] = []
                prefill_onnx_refs: List[dict] = []
                lm_head_onnx_refs: List[dict] = []

                for ci, (ls, lc) in enumerate(layer_ranges):
                    rel = write_onnx(
                        f"decode/chunk_{ci:02d}.onnx",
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
                            qk_norm_prescale=args.qk_norm_prescale,
                            ffn_down_prescale=ffn_down_prescale,
                        ),
                    )
                    decode_onnx_refs.append({"onnx": rel, "layer_start": ls, "layer_count": lc})

                if prefill_len > 0:
                    for ci, (ls, lc) in enumerate(layer_ranges):
                        rel = write_onnx(
                            f"prefill/chunk_{ci:02d}.onnx",
                            build_decoder_chunk_onnx(
                                cfg,
                                store,
                                ls,
                                lc,
                                prefill_len,
                                args.ctx_len,
                                args.quant,
                                f"prefill_chunk_{ci:02d}",
                                args.rms_prescale,
                                attn_quant=attn_quant,
                                ffn_gate_up_quant=ffn_gate_up_quant,
                                ffn_down_quant=ffn_down_quant,
                                int8_layers=int8_layers,
                                int4_clip=args.int4_clip,
                                qk_norm_prescale=args.qk_norm_prescale,
                                ffn_down_prescale=ffn_down_prescale,
                            ),
                        )
                        prefill_onnx_refs.append({"onnx": rel, "layer_start": ls, "layer_count": lc})

                final_norm_rel = write_onnx("final_norm.onnx", build_final_norm_onnx(cfg, store, args.rms_prescale))

                for ci, vs in enumerate(range(0, cfg.vocab_size, args.lm_head_chunk_size)):
                    vc = min(args.lm_head_chunk_size, cfg.vocab_size - vs)
                    rel = write_onnx(
                        f"lm_head/chunk_{ci:02d}.onnx",
                        build_lm_head_chunk_onnx(
                            cfg, lm_head_w[vs : vs + vc], vs, args.lm_head_quant, int4_clip=args.int4_clip
                        ),
                    )
                    lm_head_onnx_refs.append({"onnx": rel, "vocab_start": vs, "vocab_count": vc})

                n_onnx = len(decode_onnx_refs) + len(prefill_onnx_refs) + 1 + len(lm_head_onnx_refs)
                onnx_manifest: dict = {
                    "hidden_size": cfg.hidden_size,
                    "num_layers": cfg.num_layers,
                    "num_kv_heads": cfg.num_kv_heads,
                    "head_dim": cfg.head_dim,
                    "vocab_size": cfg.vocab_size,
                    "ctx_len": args.ctx_len,
                    "prefill_len": prefill_len,
                    "mask_fp16": mask_fp16_u16,
                    "embed_path": "embed.bin",
                    "cos_path": "cos.bin",
                    "sin_path": "sin.bin",
                    "decode_chunks": decode_onnx_refs,
                    "final_norm_onnx": final_norm_rel,
                    "lm_head_chunks": lm_head_onnx_refs,
                }
                if prefill_len > 0:
                    onnx_manifest["prefill_chunks"] = prefill_onnx_refs

                manifest_path = stage_dir / "onnx_manifest.json"
                manifest_path.write_text(json.dumps(onnx_manifest, indent=2) + "\n", encoding="utf-8")

                # Release large numpy weight arrays before launching vane compile-llm-server
                del embed_f32, embed_f16, lm_head_w, cos_f16, sin_f16

                elf_path = out_dir / "model.elf"
                bundle_path = out_dir / "model.bundle"
                cmd = [
                    str(vane_bin),
                    "compile-llm-server",
                    "--manifest",
                    str(manifest_path),
                    "--out-elf",
                    str(elf_path),
                    "--out-bundle",
                    str(bundle_path),
                    "--max-slots",
                    str(args.max_slots),
                    "--top-k",
                    str(args.top_k),
                    "--jobs",
                    str(args.jobs),
                    "--json",
                ]
                if args.max_prefill_tokens is not None:
                    cmd.extend(["--max-prefill-tokens", str(args.max_prefill_tokens)])

                print(
                    f"[export] built {n_onnx} ONNX graphs; invoking `vane compile-llm-server --jobs {args.jobs}`...",
                    flush=True,
                )
                t_compile = time.monotonic()
                res = subprocess.run(cmd, capture_output=True, text=True)
                dt_compile = time.monotonic() - t_compile
                if res.returncode != 0:
                    raise RuntimeError(
                        f"vane compile-llm-server failed (rc={res.returncode}):\n"
                        f"STDERR:\n{res.stderr}\nSTDOUT:\n{res.stdout}"
                    )
                if not elf_path.is_file() or not bundle_path.is_file():
                    raise RuntimeError(
                        f"vane compile-llm-server succeeded but missing outputs ({elf_path}, {bundle_path})"
                    )
                bundle_size = bundle_path.stat().st_size
                if bundle_size == 0 or bundle_size % 16384 != 0:
                    raise RuntimeError(f"model.bundle size {bundle_size} is not a positive multiple of 16384")
                try:
                    cli_meta = json.loads(res.stdout)
                except json.JSONDecodeError as exc:
                    raise RuntimeError(
                        f"vane compile-llm-server emitted invalid JSON: {exc}\nSTDOUT:\n{res.stdout}"
                    ) from exc
                if not isinstance(cli_meta, dict):
                    raise RuntimeError(f"vane compile-llm-server JSON must be an object, got {type(cli_meta).__name__}")
                for key in (
                    "elf_bytes",
                    "bundle_bytes",
                    "max_slots",
                    "top_k",
                    "max_prefill_tokens",
                    "num_progs",
                    "shm_slot_layout",
                ):
                    if key not in cli_meta:
                        raise RuntimeError(f"vane compile-llm-server JSON missing required key {key!r}: {cli_meta}")
                elf_size = elf_path.stat().st_size
                if cli_meta["elf_bytes"] != elf_size:
                    raise RuntimeError(
                        f"vane compile-llm-server JSON elf_bytes ({cli_meta['elf_bytes']}) != "
                        f"on-disk model.elf size ({elf_size})"
                    )
                if cli_meta["bundle_bytes"] != bundle_size:
                    raise RuntimeError(
                        f"vane compile-llm-server JSON bundle_bytes ({cli_meta['bundle_bytes']}) != "
                        f"on-disk model.bundle size ({bundle_size})"
                    )

                server_meta: dict = {
                    "version": 1,
                    "format": "vaneserver-llm",
                    "arch": cfg.arch,
                    "elf_path": "model.elf",
                    "bundle_path": "model.bundle",
                    "tokenizer_path": "tokenizer.json",
                    "elf_bytes": cli_meta["elf_bytes"],
                    "bundle_bytes": cli_meta["bundle_bytes"],
                    "num_progs": cli_meta["num_progs"],
                    "hidden_size": cfg.hidden_size,
                    "num_layers": cfg.num_layers,
                    "num_heads": cfg.num_heads,
                    "num_kv_heads": cfg.num_kv_heads,
                    "head_dim": cfg.head_dim,
                    "vocab_size": cfg.vocab_size,
                    "ctx_len": args.ctx_len,
                    "prefill_len": prefill_len,
                    "max_slots": cli_meta["max_slots"],
                    "top_k": cli_meta["top_k"],
                    "max_prefill_tokens": cli_meta["max_prefill_tokens"],
                    "rope_theta": cfg.rope_theta,
                    "mask_value": mask_value_f16,
                    "mask_fp16": mask_fp16_u16,
                    "bos_token_id": cfg.bos_token_id,
                    "eos_token_ids": cfg.eos_token_ids,
                    "shm_slot_layout": cli_meta["shm_slot_layout"],
                }
                if cfg.chat_template:
                    server_meta["chat_template"] = cfg.chat_template

                (out_dir / "server_meta.json").write_text(
                    json.dumps(server_meta, indent=2) + "\n", encoding="utf-8"
                )

                elapsed_all = time.monotonic() - t_all
                print(
                    f"[done] exported VaneServer LLM ELF to {out_dir} in {elapsed_all:.1f}s "
                    f"(compile={dt_compile:.1f}s): progs={cli_meta['num_progs']}, "
                    f"elf={cli_meta['elf_bytes']:,} B, "
                    f"bundle={cli_meta['bundle_bytes'] / (1024 * 1024):.2f} MiB, "
                    f"max_slots={cli_meta['max_slots']}, top_k={cli_meta['top_k']}, "
                    f"shm_total={cli_meta['shm_slot_layout']['total_size']:,} B",
                    flush=True,
                )
                return 0
            finally:
                if tmp_stage is not None:
                    tmp_stage.cleanup()

        (out_dir / "embed.bin").write_bytes(embed_f16.tobytes(order="C"))
        print(f"[export] wrote embed.bin ({embed_f16.nbytes:,} B) + tokenizer.json", flush=True)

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
                    qk_norm_prescale=args.qk_norm_prescale,
                    ffn_down_prescale=ffn_down_prescale,
                ),
            )
            decode_refs.append({"chain": f"{rel}/chain.json", "layer_start": ls, "layer_count": lc})

        if prefill_len > 0:
            for ci, (ls, lc) in enumerate(layer_ranges):
                rel = f"prefill/chunk_{ci:02d}"
                add_job(
                    rel,
                    build_decoder_chunk_onnx(
                        cfg,
                        store,
                        ls,
                        lc,
                        prefill_len,
                        args.ctx_len,
                        args.quant,
                        f"prefill_chunk_{ci:02d}",
                        args.rms_prescale,
                        attn_quant=attn_quant,
                        ffn_gate_up_quant=ffn_gate_up_quant,
                        ffn_down_quant=ffn_down_quant,
                        int8_layers=int8_layers,
                        int4_clip=args.int4_clip,
                        qk_norm_prescale=args.qk_norm_prescale,
                        ffn_down_prescale=ffn_down_prescale,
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
        if prefill_len > 0:
            manifest["prefill_len"] = prefill_len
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
