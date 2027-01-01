#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for scripts/export_llm_decoder.py (Qwen3 config parsing and per-head q/k RMSNorm).

Run: python3 -m unittest --durations 10 tests/test_export_llm_decoder.py

The graph-semantics tests evaluate the exported ONNX decoder chunk with ONNX Runtime
(skipped when `onnxruntime` is missing) against an FP32 NumPy reference of a HuggingFace
`Qwen3DecoderLayer`. The compile test runs `vane compile-onnx` + `vane validate
--check-tasks` when a vane binary is available (`VANE_BIN` or `.lake/build/bin/vane`).
Every test uses its own temp dir and fixed seeds, so the module runs in parallel safely.
"""

from __future__ import annotations

import json
import os
import stat
import struct
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Dict, Optional

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import export_llm_decoder as eld  # noqa: E402
from _export_common import (  # noqa: E402
    CompileJob,
    SafetensorsStore,
    compile_and_validate_job,
    quantize_sym_per_ch,
)

try:
    import onnxruntime as ort  # type: ignore
except ImportError:  # pragma: no cover - depends on the environment
    ort = None


# ----------------------------------------------------------------------------
# Synthetic checkpoint helpers
# ----------------------------------------------------------------------------


def write_safetensors_f32(path: Path, tensors: Dict[str, np.ndarray]) -> None:
    header: dict = {}
    blobs = []
    off = 0
    for name, arr in tensors.items():
        raw = np.ascontiguousarray(arr, dtype="<f4").tobytes()
        header[name] = {"dtype": "F32", "shape": list(arr.shape), "data_offsets": [off, off + len(raw)]}
        blobs.append(raw)
        off += len(raw)
    hdr = json.dumps(header).encode("utf-8")
    path.write_bytes(struct.pack("<Q", len(hdr)) + hdr + b"".join(blobs))


QWEN3_TEMPLATE = (
    "{%- for message in messages %}<|im_start|>{{ message.role }}\n{{ message.content }}<|im_end|>\n"
    "{%- endfor %}{%- if add_generation_prompt %}{{- '<|im_start|>assistant\\n' }}"
    "{%- if enable_thinking is defined and enable_thinking is false %}{{- '<think>\\n\\n</think>\\n\\n' }}"
    "{%- endif %}{%- endif %}"
)
QWEN25_TEMPLATE = (
    "{%- for message in messages %}<|im_start|>{{ message.role }}\n{{ message.content }}<|im_end|>\n"
    "{%- endfor %}{%- if add_generation_prompt %}{{- '<|im_start|>assistant\\n' }}{%- endif %}"
)
# Qwen3 2507 templates drop `enable_thinking`. The fixtures below are the upstream
# tokenizer_config.json chat templates with the tool branches removed. The other lines
# are unchanged. Thinking-2507 splits `</think>` out of assistant history and pre-fills
# `<think>\n` in the generation prompt. Instruct-2507 has no `<think>` at all.
_QWEN3_2507_SYSTEM = (
    "{%- if messages[0].role == 'system' %}"
    "{{- '<|im_start|>system\\n' + messages[0].content + '<|im_end|>\\n' }}"
    "{%- endif %}"
)
_QWEN3_2507_LAST_QUERY = (
    "{%- set ns = namespace(multi_step_tool=true, last_query_index=messages|length - 1) %}"
    "{%- for message in messages[::-1] %}"
    "{%- set index = (messages|length - 1) - loop.index0 %}"
    "{%- if ns.multi_step_tool and message.role == \"user\" and message.content is string"
    " and not(message.content.startswith('<tool_response>') and message.content.endswith('</tool_response>')) %}"
    "{%- set ns.multi_step_tool = false %}{%- set ns.last_query_index = index %}"
    "{%- endif %}{%- endfor %}"
)
_QWEN3_2507_USER = (
    "{%- for message in messages %}"
    "{%- if message.content is string %}{%- set content = message.content %}"
    "{%- else %}{%- set content = '' %}{%- endif %}"
    "{%- if (message.role == \"user\") or (message.role == \"system\" and not loop.first) %}"
    "{{- '<|im_start|>' + message.role + '\\n' + content + '<|im_end|>' + '\\n' }}"
)
_QWEN3_2507_THINK_ASSISTANT = (
    "{%- elif message.role == \"assistant\" %}"
    "{%- set reasoning_content = '' %}"
    "{%- if message.reasoning_content is string %}{%- set reasoning_content = message.reasoning_content %}"
    "{%- else %}{%- if '</think>' in content %}"
    "{%- set reasoning_content = content.split('</think>')[0].rstrip('\\n').split('<think>')[-1].lstrip('\\n') %}"
    "{%- set content = content.split('</think>')[-1].lstrip('\\n') %}"
    "{%- endif %}{%- endif %}"
    "{%- if loop.index0 > ns.last_query_index %}"
    "{%- if loop.last or (not loop.last and reasoning_content) %}"
    "{{- '<|im_start|>' + message.role + '\\n<think>\\n' + reasoning_content.strip('\\n')"
    " + '\\n</think>\\n\\n' + content.lstrip('\\n') }}"
    "{%- else %}{{- '<|im_start|>' + message.role + '\\n' + content }}{%- endif %}"
    "{%- else %}{{- '<|im_start|>' + message.role + '\\n' + content }}{%- endif %}"
    "{{- '<|im_end|>\\n' }}{%- endif %}{%- endfor %}"
)
_QWEN3_2507_PLAIN_ASSISTANT = (
    "{%- elif message.role == \"assistant\" %}"
    "{{- '<|im_start|>' + message.role + '\\n' + content }}"
    "{{- '<|im_end|>\\n' }}{%- endif %}{%- endfor %}"
)
QWEN3_THINKING_2507_TEMPLATE = (
    _QWEN3_2507_SYSTEM
    + _QWEN3_2507_LAST_QUERY
    + _QWEN3_2507_USER
    + _QWEN3_2507_THINK_ASSISTANT
    + "{%- if add_generation_prompt %}{{- '<|im_start|>assistant\\n<think>\\n' }}{%- endif %}"
)
QWEN3_INSTRUCT_2507_TEMPLATE = (
    _QWEN3_2507_SYSTEM
    + _QWEN3_2507_USER
    + _QWEN3_2507_PLAIN_ASSISTANT
    + "{%- if add_generation_prompt %}{{- '<|im_start|>assistant\\n' }}{%- endif %}"
)
# Hypothetical, not an upstream template: Thinking-2507 `<think>` handling in assistant
# history, but no `<think>\n` pre-fill after the generation-prompt assistant header.
THINK_HISTORY_NO_PREFILL_TEMPLATE = (
    _QWEN3_2507_SYSTEM
    + _QWEN3_2507_LAST_QUERY
    + _QWEN3_2507_USER
    + _QWEN3_2507_THINK_ASSISTANT
    + "{%- if add_generation_prompt %}{{- '<|im_start|>assistant\\n' }}{%- endif %}"
)


def qwen3_config(**overrides) -> dict:
    cfg = {
        "architectures": ["Qwen3ForCausalLM"],
        "model_type": "qwen3",
        "attention_bias": False,
        "hidden_act": "silu",
        "hidden_size": 128,
        "intermediate_size": 160,
        "num_hidden_layers": 2,
        "num_attention_heads": 4,
        "num_key_value_heads": 2,
        "head_dim": 64,
        "vocab_size": 96,
        "rms_norm_eps": 1e-6,
        "rope_theta": 1000000,
        "rope_scaling": None,
        "use_sliding_window": False,
        "sliding_window": None,
        "tie_word_embeddings": True,
        "bos_token_id": 90,
        "eos_token_id": 91,
    }
    cfg.update(overrides)
    return cfg


def make_model_dir(
    root: Path,
    cfg: dict,
    *,
    template: str = QWEN3_TEMPLATE,
    seed: int = 0,
    with_lm_head: bool = False,
    drop: tuple = (),
) -> Path:
    d = root / "model"
    d.mkdir()
    (d / "config.json").write_text(json.dumps(cfg), encoding="utf-8")
    (d / "generation_config.json").write_text(json.dumps({"eos_token_id": [91, 90]}), encoding="utf-8")
    (d / "tokenizer_config.json").write_text(json.dumps({"chat_template": template}), encoding="utf-8")
    (d / "tokenizer.json").write_text(json.dumps({"post_processor": {"type": "ByteLevel"}}), encoding="utf-8")

    rng = np.random.default_rng(seed)
    dm = cfg["hidden_size"]
    hd = cfg.get("head_dim") or dm // cfg["num_attention_heads"]
    qd = cfg["num_attention_heads"] * hd
    kvd = cfg["num_key_value_heads"] * hd
    ff = cfg["intermediate_size"]
    t: Dict[str, np.ndarray] = {"model.embed_tokens.weight": rng.normal(0, 1, (cfg["vocab_size"], dm))}
    for li in range(cfg["num_hidden_layers"]):
        b = f"model.layers.{li}"
        t[f"{b}.input_layernorm.weight"] = rng.uniform(0.5, 1.5, dm)
        t[f"{b}.post_attention_layernorm.weight"] = rng.uniform(0.5, 1.5, dm)
        t[f"{b}.self_attn.q_proj.weight"] = rng.normal(0, dm ** -0.5, (qd, dm))
        t[f"{b}.self_attn.k_proj.weight"] = rng.normal(0, dm ** -0.5, (kvd, dm))
        t[f"{b}.self_attn.v_proj.weight"] = rng.normal(0, dm ** -0.5, (kvd, dm))
        t[f"{b}.self_attn.o_proj.weight"] = rng.normal(0, qd ** -0.5, (dm, qd))
        if cfg["model_type"] == "qwen3":
            # Wide per-dim gains like real Qwen3 k_norm weights (up to ~96 in Qwen3-0.6B).
            t[f"{b}.self_attn.q_norm.weight"] = rng.uniform(-1.0, 4.0, hd)
            t[f"{b}.self_attn.k_norm.weight"] = rng.uniform(-1.0, 12.0, hd)
        t[f"{b}.mlp.gate_proj.weight"] = rng.normal(0, dm ** -0.5, (ff, dm))
        t[f"{b}.mlp.up_proj.weight"] = rng.normal(0, dm ** -0.5, (ff, dm))
        t[f"{b}.mlp.down_proj.weight"] = rng.normal(0, ff ** -0.5, (dm, ff))
    t["model.norm.weight"] = rng.uniform(0.5, 1.5, dm)
    if with_lm_head:
        t["lm_head.weight"] = rng.normal(0, 1, (cfg["vocab_size"], dm))
    for name in drop:
        t.pop(name)
    write_safetensors_f32(d / "model.safetensors", t)
    return d


# ----------------------------------------------------------------------------
# FP32 NumPy reference of one HF Qwen3/Qwen2 decoder layer with a host KV cache
# ----------------------------------------------------------------------------


def _rms(x: np.ndarray, w: np.ndarray, eps: float) -> np.ndarray:
    return x / np.sqrt(np.mean(x * x, axis=-1, keepdims=True) + eps) * w


def _rope(x: np.ndarray, cos: np.ndarray, sin: np.ndarray) -> np.ndarray:
    # x [H, W, d_h]; cos/sin [W, d_h/2] (half-split rotate_half convention).
    half = x.shape[-1] // 2
    lo, hi = x[..., :half], x[..., half:]
    return np.concatenate([lo * cos - hi * sin, hi * cos + lo * sin], axis=-1)


def _int8_roundtrip(w: np.ndarray) -> np.ndarray:
    """The exporter's per-output-channel symmetric int8 weights, dequantized."""
    q, scales = quantize_sym_per_ch(w.astype(np.float32), 127, "ref")
    return q.astype(np.float64) * scales.astype(np.float64)[:, None]


def reference_layer(store: SafetensorsStore, cfg: eld.DecoderConfig, li: int, x: np.ndarray,
                    k_cache: np.ndarray, v_cache: np.ndarray, cos: np.ndarray, sin: np.ndarray,
                    mask: np.ndarray, quant: str = "fp16"):
    """x [W, D]; caches [H_kv, P, d_h]; cos/sin [W, d_h/2]; mask [W, P + W].

    With quant="int8" the projection weights go through the exporter's int8 round trip,
    so the comparison checks graph semantics rather than quantization noise.
    """
    b = f"model.layers.{li}"

    def g(n: str) -> np.ndarray:
        w = store.get_f32(f"{b}.{n}").astype(np.float64)
        if quant == "int8" and n.endswith("_proj.weight"):
            return _int8_roundtrip(w)
        return w
    hq, hkv, hd = cfg.num_heads, cfg.num_kv_heads, cfg.head_dim
    w_len = x.shape[0]
    h = _rms(x, g("input_layernorm.weight"), cfg.rms_norm_eps)
    q = (h @ g("self_attn.q_proj.weight").T).reshape(w_len, hq, hd).transpose(1, 0, 2)
    k = (h @ g("self_attn.k_proj.weight").T).reshape(w_len, hkv, hd).transpose(1, 0, 2)
    v = (h @ g("self_attn.v_proj.weight").T).reshape(w_len, hkv, hd).transpose(1, 0, 2)
    if cfg.qk_norm:
        q = _rms(q, g("self_attn.q_norm.weight"), cfg.rms_norm_eps)
        k = _rms(k, g("self_attn.k_norm.weight"), cfg.rms_norm_eps)
    q = _rope(q, cos, sin)
    k = _rope(k, cos, sin)
    kf = np.concatenate([k_cache, k], axis=1)
    vf = np.concatenate([v_cache, v], axis=1)
    rep = hq // hkv
    kf = np.repeat(kf, rep, axis=0)
    vf = np.repeat(vf, rep, axis=0)
    s = q @ kf.transpose(0, 2, 1) * hd ** -0.5 + mask[None]
    s = s - s.max(axis=-1, keepdims=True)
    p = np.exp(s)
    p /= p.sum(axis=-1, keepdims=True)
    a = (p @ vf).transpose(1, 0, 2).reshape(w_len, hq * hd)
    x1 = x + a @ g("self_attn.o_proj.weight").T
    h2 = _rms(x1, g("post_attention_layernorm.weight"), cfg.rms_norm_eps)
    gt = h2 @ g("mlp.gate_proj.weight").T
    ff = (gt / (1.0 + np.exp(-gt))) * (h2 @ g("mlp.up_proj.weight").T)
    y = x1 + ff @ g("mlp.down_proj.weight").T
    return y, k, v


def find_vane_bin() -> Optional[Path]:
    env = os.environ.get("VANE_BIN")
    if env and Path(env).exists():
        return Path(env)
    cand = REPO_ROOT / ".lake" / "build" / "bin" / "vane"
    return cand if cand.exists() else None


# ----------------------------------------------------------------------------
# Tests
# ----------------------------------------------------------------------------


class Qwen3ConfigTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="vane_qwen3_cfg_")
        self.root = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_qwen3_config_enables_qk_norm_tied_head_and_qwen3_template(self) -> None:
        d = make_model_dir(self.root, qwen3_config())
        cfg = eld.load_decoder_config(d)
        self.assertEqual(cfg.arch, "qwen3")
        self.assertTrue(cfg.qk_norm)
        self.assertTrue(cfg.tie_word_embeddings)
        self.assertEqual(cfg.head_dim, 64)
        self.assertEqual(cfg.rope_theta, 1000000.0)
        self.assertEqual(cfg.chat_template, "qwen3")
        self.assertEqual(cfg.eos_token_ids, [91, 90])
        self.assertEqual(cfg.bos_token_id, -1)

    def test_qwen2_keeps_plain_chatml_and_no_qk_norm(self) -> None:
        d = make_model_dir(self.root, qwen3_config(model_type="qwen2", tie_word_embeddings=False),
                           template=QWEN25_TEMPLATE, with_lm_head=True)
        cfg = eld.load_decoder_config(d)
        self.assertEqual(cfg.arch, "qwen2")
        self.assertFalse(cfg.qk_norm)
        self.assertFalse(cfg.tie_word_embeddings)
        self.assertEqual(cfg.chat_template, "chatml")

    def test_thinking_2507_template_prefills_open_think(self) -> None:
        d = make_model_dir(self.root, qwen3_config(), template=QWEN3_THINKING_2507_TEMPLATE)
        self.assertEqual(eld.load_decoder_config(d).chat_template, "qwen3_thinking")

    def test_instruct_2507_template_stays_chatml(self) -> None:
        d = make_model_dir(self.root, qwen3_config(), template=QWEN3_INSTRUCT_2507_TEMPLATE)
        self.assertEqual(eld.load_decoder_config(d).chat_template, "chatml")

    def test_think_in_history_without_prefill_stays_chatml(self) -> None:
        d = make_model_dir(self.root, qwen3_config(), template=THINK_HISTORY_NO_PREFILL_TEMPLATE)
        self.assertEqual(eld.load_decoder_config(d).chat_template, "chatml")

    def test_rope_parameters_layout_supplies_theta(self) -> None:
        c = qwen3_config()
        del c["rope_theta"]
        del c["rope_scaling"]
        c["rope_parameters"] = {"rope_type": "default", "rope_theta": 5000000.0}
        cfg = eld.load_decoder_config(make_model_dir(self.root, c))
        self.assertEqual(cfg.rope_theta, 5000000.0)

    def test_scaled_rope_is_rejected(self) -> None:
        for scaling in ({"rope_type": "yarn", "factor": 4.0}, {"type": "linear", "factor": 2.0}):
            with self.subTest(scaling=scaling):
                sub = self.root / scaling.get("rope_type", scaling.get("type", ""))
                sub.mkdir()
                d = make_model_dir(sub, qwen3_config(rope_scaling=scaling))
                with self.assertRaisesRegex(ValueError, "RoPE scaling"):
                    eld.load_decoder_config(d)

    def test_sliding_window_is_rejected(self) -> None:
        d = make_model_dir(self.root, qwen3_config(use_sliding_window=True, sliding_window=64))
        with self.assertRaisesRegex(ValueError, "sliding"):
            eld.load_decoder_config(d)

    def test_hybrid_qwen_models_are_rejected_with_reason(self) -> None:
        for mt in ("qwen3_next", "qwen3_5", "qwen3_moe"):
            with self.subTest(model_type=mt):
                sub = self.root / mt
                sub.mkdir()
                d = make_model_dir(sub, qwen3_config(model_type=mt))
                with self.assertRaisesRegex(ValueError, mt):
                    eld.load_decoder_config(d)

    def test_untied_checkpoint_without_lm_head_fails(self) -> None:
        d = make_model_dir(self.root, qwen3_config(tie_word_embeddings=False))
        cfg = eld.load_decoder_config(d)
        store = SafetensorsStore(d)
        embed = store.get_f32("model.embed_tokens.weight")
        with self.assertRaisesRegex(ValueError, "lm_head.weight"):
            eld.select_lm_head_weight(cfg, store, embed)

    def test_tied_checkpoint_uses_embedding_even_with_stale_lm_head(self) -> None:
        d = make_model_dir(self.root, qwen3_config(), with_lm_head=True)
        cfg = eld.load_decoder_config(d)
        store = SafetensorsStore(d)
        embed = store.get_f32("model.embed_tokens.weight")
        self.assertIs(eld.select_lm_head_weight(cfg, store, embed), embed)

    def test_missing_q_norm_weight_fails_loudly(self) -> None:
        d = make_model_dir(self.root, qwen3_config(), drop=("model.layers.0.self_attn.q_norm.weight",))
        cfg = eld.load_decoder_config(d)
        store = SafetensorsStore(d)
        with self.assertRaisesRegex(KeyError, "q_norm"):
            eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g")

    def test_ffn_down_prescale_keeps_quantized_down_inputs_under_4096(self) -> None:
        # NE quantized-weight MACs (macProdQuant) turn |x| >= 4096 into +-Inf, and Qwen3-0.6B
        # layer 2 feeds 4211 into down_proj for the first token. The exporter must fold an
        # exact power-of-two prescale into up_proj (and undo it in down_proj) for qwen3.
        d = make_model_dir(self.root, qwen3_config())
        cfg = eld.load_decoder_config(d)
        self.assertEqual(eld.default_ffn_down_prescale(cfg), 0.125)
        store = SafetensorsStore(d)
        g8 = eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g", ffn_down_prescale=0.125)
        g1 = eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g", ffn_down_prescale=1.0)
        self.assertNotEqual(g8, g1)
        with self.assertRaisesRegex(ValueError, "power of two"):
            eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g", ffn_down_prescale=0.2)
        q2_root = self.root / "q2"
        q2_root.mkdir()
        c2 = eld.load_decoder_config(make_model_dir(q2_root, qwen3_config(model_type="qwen2")))
        self.assertEqual(eld.default_ffn_down_prescale(c2), 1.0)

    def test_qk_norm_prescale_must_be_power_of_two(self) -> None:
        d = make_model_dir(self.root, qwen3_config())
        cfg = eld.load_decoder_config(d)
        store = SafetensorsStore(d)
        with self.assertRaisesRegex(ValueError, "power of two"):
            eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g", qk_norm_prescale=0.3)

    def _load(self, name: str, cfg: dict):
        sub = self.root / name
        sub.mkdir()
        return eld.load_decoder_config(make_model_dir(sub, cfg))

    def test_nested_rope_parameters_are_rejected(self) -> None:
        c = qwen3_config()
        del c["rope_theta"]
        c["rope_parameters"] = {"full_attention": {"rope_type": "default", "rope_theta": 1e6},
                                "sliding_attention": {"rope_type": "default", "rope_theta": 1e4}}
        with self.assertRaisesRegex(ValueError, "nested"):
            self._load("nested", c)

    def test_explicit_null_rope_type_falls_back_to_type(self) -> None:
        # {"rope_type": null, "type": "yarn"} is scaled RoPE, not "none".
        with self.assertRaisesRegex(ValueError, "RoPE scaling 'yarn'"):
            self._load("nulltype", qwen3_config(rope_scaling={"rope_type": None, "type": "yarn", "factor": 4.0}))
        cfg = self._load("nullboth", qwen3_config(rope_parameters={"rope_type": None, "rope_theta": 2e6}))
        self.assertEqual(cfg.rope_theta, 1000000.0)

    def test_partial_rotary_factor_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "partial_rotary_factor"):
            self._load("top", qwen3_config(partial_rotary_factor=0.5))
        with self.assertRaisesRegex(ValueError, "partial_rotary_factor"):
            self._load("rp", qwen3_config(rope_parameters={"rope_type": "default", "partial_rotary_factor": 0.25}))
        cfg = self._load("one", qwen3_config(partial_rotary_factor=1.0))
        self.assertEqual(cfg.arch, "qwen3")

    def test_non_full_attention_layer_types_are_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "layer_types"):
            self._load("swa", qwen3_config(layer_types=["full_attention", "sliding_attention"]))
        with self.assertRaisesRegex(ValueError, "layer_types"):
            self._load("lin", qwen3_config(layer_types=["linear_attention", "full_attention"]))
        cfg = self._load("full", qwen3_config(layer_types=["full_attention", "full_attention"]))
        self.assertEqual(cfg.num_layers, 2)

    def test_sliding_window_without_explicit_disable_is_rejected(self) -> None:
        c = qwen3_config(sliding_window=4096)
        del c["use_sliding_window"]
        with self.assertRaisesRegex(ValueError, "sliding_window"):
            self._load("implicit", c)
        # Qwen2.5 ships sliding_window set with use_sliding_window=false: full attention.
        cfg = self._load("disabled", qwen3_config(sliding_window=131072, use_sliding_window=False))
        self.assertEqual(cfg.arch, "qwen3")

    def test_prescales_must_be_normal_fp16_powers_of_two(self) -> None:
        d = make_model_dir(self.root, qwen3_config())
        cfg = eld.load_decoder_config(d)
        store = SafetensorsStore(d)
        self.assertFalse(eld._is_pow2_le1(2.0 ** -20))
        self.assertFalse(eld._is_pow2_le1(2.0 ** -15))
        self.assertTrue(eld._is_pow2_le1(2.0 ** -14))
        with self.assertRaisesRegex(ValueError, "power of two"):
            eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g", qk_norm_prescale=2.0 ** -20)
        with self.assertRaisesRegex(ValueError, "power of two"):
            eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g", ffn_down_prescale=2.0 ** -11)
        eld.build_decoder_chunk_onnx(cfg, store, 0, 1, 1, 16, "fp16", "g", ffn_down_prescale=2.0 ** -10)
        for flag, val in (("--qk-norm-prescale", 2.0 ** -20), ("--ffn-down-prescale", 2.0 ** -11)):
            with self.subTest(flag=flag), self.assertRaises(SystemExit):
                with open(os.devnull, "w") as devnull:
                    old, sys.stderr = sys.stderr, devnull
                    try:
                        eld.main(["--model", str(d), "--out", str(self.root / "o"), flag, repr(val)])
                    finally:
                        sys.stderr = old

    def test_fp16_down_proj_skips_ffn_down_prescale(self) -> None:
        cfg = eld.load_decoder_config(make_model_dir(self.root, qwen3_config()))
        self.assertEqual(eld.default_ffn_down_prescale(cfg, "int8"), 0.125)
        self.assertEqual(eld.default_ffn_down_prescale(cfg, "fp16"), 1.0)
        # --int8-layers forces quantized down_proj in those layers, so the prescale stays.
        self.assertEqual(eld.default_ffn_down_prescale(cfg, "fp16", frozenset({0})), 0.125)

    def test_qwen3_mask_value_defaults_to_minus_10000(self) -> None:
        cfg = eld.load_decoder_config(make_model_dir(self.root, qwen3_config()))
        self.assertEqual(eld.resolve_mask_value(None, cfg), -10000.0)
        self.assertEqual(eld.resolve_mask_value(-1000.0, cfg), -1000.0)
        q2 = self._load("q2", qwen3_config(model_type="qwen2"))
        self.assertEqual(eld.resolve_mask_value(None, q2), eld.DEFAULT_MASK_VALUE)

    def test_rms_norm_eps_validation_and_fp16_floor(self) -> None:
        min_f16 = float(np.float16(2.0 ** -24))
        self.assertEqual(eld._prescaled_rms_eps(1e-8, 1.0), min_f16)
        self.assertEqual(eld._prescaled_rms_eps(1e-6, 1.0 / 128.0), min_f16)
        for bad_eps in (0.0, -1e-6, float("nan"), float("inf")):
            with self.subTest(eps=bad_eps):
                with self.assertRaisesRegex(ValueError, "rms_norm_eps"):
                    self._load(f"bad_eps_{bad_eps}", qwen3_config(rms_norm_eps=bad_eps))

    @unittest.skipIf(ort is None, "onnxruntime not installed")
    def test_tiny_rms_norm_eps_prefill_does_not_underflow_to_nan(self) -> None:
        d = make_model_dir(self.root, qwen3_config(rms_norm_eps=1e-8, num_hidden_layers=1), seed=2)
        cfg = eld.load_decoder_config(d)
        store = SafetensorsStore(d)
        onnx_bytes = eld.build_decoder_chunk_onnx(
            cfg, store, 0, 1, 4, 16, "fp16", "pre_tiny_eps", rms_prescale=1.0 / 128.0, qk_norm_prescale=1.0
        )
        dm, hkv, hd = cfg.hidden_size, cfg.num_kv_heads, cfg.head_dim
        feeds = {
            "x": np.zeros((1, dm, 1, 4), dtype=np.float16),
            "cos": np.ones((1, 1, hd // 2, 4), dtype=np.float16),
            "sin": np.zeros((1, 1, hd // 2, 4), dtype=np.float16),
            "mask": np.zeros((1, 1, 4, 16), dtype=np.float16),
            "k_cache_0": np.zeros((1, hkv, 12, hd), dtype=np.float16),
            "v_cache_0": np.zeros((1, hkv, 12, hd), dtype=np.float16),
        }
        sess = ort.InferenceSession(onnx_bytes, providers=["CPUExecutionProvider"])
        for out in sess.run(None, feeds):
            self.assertTrue(np.all(np.isfinite(out)))


@unittest.skipIf(ort is None, "onnxruntime not installed")
class Qwen3GraphSemanticsTest(unittest.TestCase):
    """Exported ONNX chunk (ORT, FP16) vs FP32 reference of HF Qwen3 layers."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="vane_qwen3_sem_")
        self.root = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _check(self, model_type: str, w_len: int, ctx_len: int, qk_norm_prescale: float,
               ffn_down_prescale: float = 1.0, quant: str = "fp16") -> None:
        c = qwen3_config(model_type=model_type)
        case_root = Path(tempfile.mkdtemp(prefix="case_", dir=self.root))
        d = make_model_dir(case_root, c, seed=7)
        cfg = eld.load_decoder_config(d)
        store = SafetensorsStore(d)
        layers = cfg.num_layers
        onnx_bytes = eld.build_decoder_chunk_onnx(
            cfg, store, 0, layers, w_len, ctx_len, quant, "chunk", rms_prescale=1.0 / 128.0,
            qk_norm_prescale=qk_norm_prescale, ffn_down_prescale=ffn_down_prescale,
        )
        path = case_root / "chunk.onnx"
        path.write_bytes(onnx_bytes)

        rng = np.random.default_rng(11)
        p_len = ctx_len - w_len
        dm, hkv, hd = cfg.hidden_size, cfg.num_kv_heads, cfg.head_dim
        half = hd // 2
        x = rng.normal(0, 1.0, (w_len, dm)).astype(np.float16).astype(np.float64)
        caches = [
            (rng.normal(0, 1.0, (hkv, p_len, hd)).astype(np.float16).astype(np.float64),
             rng.normal(0, 1.0, (hkv, p_len, hd)).astype(np.float16).astype(np.float64))
            for _ in range(layers)
        ]
        pos = p_len + np.arange(w_len)
        inv = 1.0 / cfg.rope_theta ** (np.arange(half) * 2.0 / hd)
        ang = pos[:, None] * inv[None, :]
        cos = np.cos(ang).astype(np.float16).astype(np.float64)
        sin = np.sin(ang).astype(np.float16).astype(np.float64)
        mask = np.zeros((w_len, ctx_len))
        for i in range(w_len):
            mask[i, p_len + i + 1:] = -10000.0

        feeds = {
            "x": x.T.reshape(1, dm, 1, w_len).astype(np.float16),
            "cos": cos.T.reshape(1, 1, half, w_len).astype(np.float16),
            "sin": sin.T.reshape(1, 1, half, w_len).astype(np.float16),
            "mask": mask.reshape(1, 1, w_len, ctx_len).astype(np.float16),
        }
        for k, (kc, vc) in enumerate(caches):
            feeds[f"k_cache_{k}"] = kc[None].astype(np.float16)
            feeds[f"v_cache_{k}"] = vc[None].astype(np.float16)
        sess = ort.InferenceSession(str(path), providers=["CPUExecutionProvider"])
        names = [o.name for o in sess.get_outputs()]
        got = dict(zip(names, sess.run(None, feeds)))

        cur = x
        for li in range(layers):
            cur, k_ref, v_ref = reference_layer(store, cfg, li, cur, caches[li][0], caches[li][1], cos, sin, mask,
                                              quant)
            for nm, ref in ((f"k_new_{li}", k_ref), (f"v_new_{li}", v_ref)):
                out = got[nm][0].astype(np.float64)
                err = np.max(np.abs(out - ref)) / max(1.0, np.max(np.abs(ref)))
                # ARM64 ORT uses native FP16 FMA accumulation (vs x86_64 FP32 accumulation),
                # reaching ~2.1e-2 relative error on int8 W=32 against float64 reference.
                self.assertLess(err, 3e-2, f"{model_type} {quant} W={w_len} {nm} rel err {err:.3e}")
        y = got["y"][0, :, 0, :].T.astype(np.float64)
        cos_sim = float(np.sum(y * cur) / (np.linalg.norm(y) * np.linalg.norm(cur)))
        err = np.max(np.abs(y - cur)) / max(1.0, np.max(np.abs(cur)))
        self.assertGreater(cos_sim, 0.9999, f"{model_type} {quant} W={w_len} y cos {cos_sim:.6f}")
        self.assertLess(err, 3e-2, f"{model_type} {quant} W={w_len} y rel err {err:.3e}")

    def test_qwen3_decode_w1_matches_reference(self) -> None:
        self._check("qwen3", 1, 16, 0.25)

    def test_qwen3_prefill_w32_matches_reference(self) -> None:
        self._check("qwen3", 32, 64, 0.25)

    def test_qwen3_ffn_down_prescale_matches_reference(self) -> None:
        self._check("qwen3", 1, 16, 0.25, ffn_down_prescale=0.125)
        self._check("qwen3", 32, 64, 0.25, ffn_down_prescale=0.125)

    def test_qwen3_int8_decode_and_prefill_match_reference(self) -> None:
        self._check("qwen3", 1, 16, 0.25, ffn_down_prescale=0.125, quant="int8")
        self._check("qwen3", 32, 64, 0.25, ffn_down_prescale=0.125, quant="int8")

    def test_qwen3_without_prescale_matches_reference(self) -> None:
        self._check("qwen3", 1, 16, 1.0)

    def test_qwen2_layout_still_matches_reference(self) -> None:
        self._check("qwen2", 4, 16, 0.25)


@unittest.skipIf(find_vane_bin() is None, "vane binary not found (set VANE_BIN or run lake build vane)")
class Qwen3VaneCompileTest(unittest.TestCase):
    """Compile Qwen3 decode + prefill chunks with vane and require semantic verification."""

    def test_qwen3_chunks_compile_and_validate(self) -> None:
        vane = find_vane_bin()
        assert vane is not None
        for target in ("h16", "h17"):
            for w_len, ctx_len in ((1, 64), (32, 64)):
                with self.subTest(target=target, w_len=w_len), \
                        tempfile.TemporaryDirectory(prefix="vane_qwen3_cc_") as tmp:
                    root = Path(tmp)
                    d = make_model_dir(root, qwen3_config(num_hidden_layers=1), seed=3)
                    cfg = eld.load_decoder_config(d)
                    store = SafetensorsStore(d)
                    onnx_bytes = eld.build_decoder_chunk_onnx(
                        cfg, store, 0, 1, w_len, ctx_len, "int8", "c",
                        ffn_down_prescale=eld.default_ffn_down_prescale(cfg, "int8"),
                    )
                    job = CompileJob(label=f"c{w_len}", onnx_bytes=onnx_bytes, out_dir=root / "out")
                    _, n_st, n_tasks, _, _ = compile_and_validate_job(job, vane, target, False)
                    self.assertGreaterEqual(n_st, 1)
                    self.assertGreater(n_tasks, 0)


class ServerElfHelpersTest(unittest.TestCase):
    """Unit tests for --server-elf RoPE/mask helpers and CLI validation."""

    def test_build_rope_tables_canonicalized_and_exact(self) -> None:
        cos_f16, sin_f16 = eld.build_rope_tables(ctx_len=16, head_dim=64, rope_theta=100000.0)
        self.assertEqual(cos_f16.shape, (16, 32))
        self.assertEqual(sin_f16.shape, (16, 32))
        self.assertEqual(cos_f16.dtype, np.dtype("<f2"))
        self.assertEqual(sin_f16.dtype, np.dtype("<f2"))
        cos_u16 = cos_f16.view(np.uint16)
        sin_u16 = sin_f16.view(np.uint16)
        self.assertFalse(np.any(cos_u16 == 0x8000))
        self.assertFalse(np.any(sin_u16 == 0x8000))
        self.assertTrue(np.all(np.isfinite(cos_f16)))
        self.assertTrue(np.all(np.isfinite(sin_f16)))
        # pos=0 -> cos=1.0 (0x3c00), sin=0.0 (0x0000)
        self.assertTrue(np.all(cos_u16[0] == 0x3C00))
        self.assertTrue(np.all(sin_u16[0] == 0x0000))
        # canonicalize_fp16_u16 maps -0.0 -> 0x0000 and -1000.0 -> 0xe3d0
        self.assertEqual(eld.canonicalize_fp16_u16(-0.0), 0x0000)
        self.assertEqual(eld.canonicalize_fp16_u16(-1000.0), 0xE3D0)

    def test_server_elf_cli_flag_validation(self) -> None:
        with tempfile.TemporaryDirectory(prefix="vane_srv_cli_") as tmp:
            root = Path(tmp)
            d = make_model_dir(root, qwen3_config(model_type="qwen2", num_hidden_layers=1))
            bad_cases = [
                ["--target", "h16"],
                ["--max-slots", "1"],
                ["--top-k", "0"],
                ["--ctx-len", "64", "--prefill-len", "32", "--max-prefill-tokens", "16"],
                ["--ctx-len", "64", "--max-prefill-tokens", "65"],
            ]
            for extra in bad_cases:
                with self.subTest(extra=extra), self.assertRaises(SystemExit):
                    with open(os.devnull, "w") as devnull:
                        old, sys.stderr = sys.stderr, devnull
                        try:
                            eld.main(["--model", str(d), "--out", str(root / "o"), "--server-elf", *extra])
                        finally:
                            sys.stderr = old


@unittest.skipIf(find_vane_bin() is None, "vane binary not found (set VANE_BIN or run lake build vane)")
class LlmServerElfExportTest(unittest.TestCase):
    """End-to-end synthetic --server-elf export (with prefill and decode-only)."""

    def _run_export(self, model_dir: Path, out_dir: Path, vane: Path, extra: list[str]) -> dict:
        with open(os.devnull, "w") as devnull:
            old_out = sys.stdout
            sys.stdout = devnull
            try:
                rc = eld.main([
                    "--model", str(model_dir),
                    "--out", str(out_dir),
                    "--vane", str(vane),
                    "--target", "h17",
                    "--ctx-len", "64",
                    "--layers-per-chunk", "1",
                    "--quant", "int8",
                    "--lm-head-quant", "int8",
                    "--lm-head-chunk-size", "48",
                    "--max-slots", "3",
                    "--top-k", "16",
                    "--jobs", "2",
                    "--server-elf",
                    *extra,
                ])
            finally:
                sys.stdout = old_out
        self.assertEqual(rc, 0)
        elf = out_dir / "model.elf"
        bundle = out_dir / "model.bundle"
        meta_path = out_dir / "server_meta.json"
        tok_path = out_dir / "tokenizer.json"
        self.assertTrue(elf.is_file())
        self.assertTrue(bundle.is_file())
        self.assertTrue(meta_path.is_file())
        self.assertTrue(tok_path.is_file())
        self.assertEqual(stat.S_IMODE(elf.stat().st_mode), 0o755)
        self.assertEqual(elf.read_bytes()[:4], b"\x7fELF")
        bsize = bundle.stat().st_size
        self.assertGreater(bsize, 0)
        self.assertEqual(bsize % 16384, 0)
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        self.assertEqual(meta["version"], 1)
        self.assertEqual(meta["format"], "vaneserver-llm")
        self.assertEqual(meta["elf_path"], "model.elf")
        self.assertEqual(meta["bundle_path"], "model.bundle")
        self.assertEqual(meta["tokenizer_path"], "tokenizer.json")
        self.assertEqual(meta["elf_bytes"], elf.stat().st_size)
        self.assertEqual(meta["bundle_bytes"], bsize)
        self.assertEqual(meta["max_slots"], 3)
        self.assertEqual(meta["top_k"], 16)
        self.assertEqual(meta["ctx_len"], 64)
        self.assertEqual(meta["vocab_size"], 96)
        self.assertEqual(meta["hidden_size"], 128)
        self.assertEqual(meta["num_layers"], 1)
        self.assertGreater(meta["num_progs"], 0)
        lay = meta["shm_slot_layout"]
        self.assertEqual(lay["num_slots"], 3)
        self.assertEqual(lay["total_size"] % 16384, 0)
        self.assertNotEqual(meta["mask_fp16"], 0x8000)
        return meta

    def test_server_elf_with_prefill_and_decode_only(self) -> None:
        vane = find_vane_bin()
        assert vane is not None
        with tempfile.TemporaryDirectory(prefix="vane_llm_srv_exp_") as tmp:
            root = Path(tmp)
            d = make_model_dir(
                root,
                qwen3_config(model_type="qwen2", num_hidden_layers=1, tie_word_embeddings=True),
                template=QWEN25_TEMPLATE,
                seed=5,
            )

            # 1. With prefill (W_p=32), default cleanup (no intermediate .onnx files)
            out_pre = root / "out_pre"
            meta_pre = self._run_export(d, out_pre, vane, ["--prefill-len", "32"])
            self.assertEqual(meta_pre["prefill_len"], 32)
            self.assertEqual(meta_pre["max_prefill_tokens"], 64)
            self.assertFalse((out_pre / "onnx_manifest.json").exists())
            self.assertEqual(list(out_pre.rglob("*.onnx")), [])

            # 2. Decode-only (--prefill-len 0) with --keep-onnx
            out_dec = root / "out_dec"
            meta_dec = self._run_export(d, out_dec, vane, ["--prefill-len", "0", "--keep-onnx"])
            self.assertEqual(meta_dec["prefill_len"], 0)
            self.assertLess(meta_dec["num_progs"], meta_pre["num_progs"])
            self.assertTrue((out_dec / "onnx_manifest.json").is_file())
            om = json.loads((out_dec / "onnx_manifest.json").read_text(encoding="utf-8"))
            self.assertEqual(om["prefill_len"], 0)
            self.assertNotIn("prefill_chunks", om)
            self.assertTrue((out_dec / "decode" / "chunk_00.onnx").is_file())
            self.assertTrue((out_dec / "final_norm.onnx").is_file())
            self.assertTrue((out_dec / "lm_head" / "chunk_00.onnx").is_file())

            # 3. Decode-only via --no-prefill
            out_np = root / "out_no_pre"
            meta_np = self._run_export(d, out_np, vane, ["--no-prefill", "--max-prefill-tokens", "32"])
            self.assertEqual(meta_np["prefill_len"], 0)
            self.assertEqual(meta_np["max_prefill_tokens"], 32)
            self.assertEqual(meta_np["num_progs"], meta_dec["num_progs"])
            self.assertEqual(list(out_np.rglob("*.onnx")), [])


if __name__ == "__main__":
    unittest.main()
