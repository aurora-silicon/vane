#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Offline verified full-FP16 ANE exporter for NVIDIA Parakeet-TDT FastConformer ASR models.

Supports both HuggingFace safetensors checkpoints (e.g. `nvidia/parakeet-tdt-0.6b-v3`,
local directory or Hub repo ID) and NVIDIA NeMo `.nemo` tar/zip archives (e.g.
`nvidia/parakeet-tdt-0.6b-v2`, pure Python `tarfile` + `zipfile` + `pickle.Unpickler`
honoring `storage_offset` and strides).

Writes:
  - `embed.bin`       ([vocab_size + 1, pred_hidden] raw little-endian FP16, -0.0 -> +0.0,
                       blank row zeroed)
  - `vocab.json`      (JSON array of `vocab_size` SentencePiece piece strings)
  - `tokenizer.json`  (copied from checkpoint when present)
  - `enc_stem/`       ([1, 1, t_mel, num_mel_bins] -> [1, d_model, t_enc], 5-conv dw_striding
                       2D subsampling + transpose/reshape + linear projection)
  - `encoder/chunk_XX/` ([1, d_model, t_enc] + enc_mask [1, 1, 1, t_enc] + conv_mask [1, 1, t_enc]
                         -> [1, d_model, t_enc], or [1, joint_hidden, t_enc] on the final chunk
                         with `joint.enc` / `encoder_projector` fused; uses verified opset-21
                         ONNX `BatchNormalization`, precomputed static `P_pad`, and exact H-axis
                         0-ULP `rel_shift`)
  - `pred_step/`      (2-layer LSTM prediction network + `joint.pred`, 5 runtime inputs
                       `x_t, h0, c0, h1, c1` [1, pred_hidden, 1, 1] -> 5 outputs
                       `pred_u, h0_out, c0_out, h1_out, c1_out`, ~14 MiB FP16 resident)
  - `joint_step/`     (TDT joint `ReLU(enc_t + pred_u) -> Linear(joint_hidden -> vocab+1+D)`,
                       ~10 MiB FP16 resident)
  - `manifest.json`   (model config, NeMo Mel parameters, TDT metadata, chain descriptors & shapes)

Dependencies: Python 3 stdlib + NumPy only (zero PyTorch, onnx, or PyYAML required).
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import io
import json
import math
import os
import pickle
import shutil
import sys
import tarfile
import tempfile
import time
import zipfile
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

_SCRIPTS_DIR = str(Path(__file__).resolve().parent)
if _SCRIPTS_DIR not in sys.path:
    sys.path.insert(0, _SCRIPTS_DIR)

from _export_common import (  # noqa: E402
    DEFAULT_MASK_VALUE,
    INT4_CLIP_CHOICES,
    CompileJob,
    SafetensorsStore,
    _cast_fp16_no_warn,
    _download_hf_file,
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
)

QUANT_CHOICES = ("fp16", "int8", "int4", "pal4", "pal8")

# Exact NeMo AudioToMelSpectrogramPreprocessor / ParakeetFeatureExtractor defaults
SAMPLE_RATE = 16000
N_FFT = 512
WIN_LENGTH = 400
HOP_LENGTH = 160
PREEMPHASIS = 0.97
LOG_ZERO_GUARD = 2.0 ** -24
NORM_EPS = 1e-5
DEFAULT_LN_EPS = 1e-5
DEFAULT_BN_EPS = 1e-5
# Exact power-of-two pre-scale (2^-8 = 1/256): keeps both (x - mean)^2 and ANE
# ReduceMean's FP16 SUM((x - mean)^2) across D=1024 channels well below 65,504
# (real Parakeet-TDT-0.6B-v3 L0 activations reach |x| ~ 7,284, SUM(d^2) ~ 5.3e8 -> 8,098).
DEFAULT_LN_PRESCALE = 1.0 / 256.0
DEFAULT_T_MEL = 1280  # T_enc = 160 (12.8s audio; unblocked H-axis rel_shift: 2*160^2 = 51,200 <= 65,535)
ANE_MAX_DIM = 65535
ANE_W_ALIGN = 32


def _prescaled_ln_eps(eps: float, prescale: float) -> float:
    """Compute FP16-floored epsilon for scale-invariant LayerNorm pre-scaling.

    Both explicit FP16 `Add` LayerNorm and Vane's `LayerNormalization` lowering
    (`lowerLayerNorm` in `Vane/Frontend/Lower.lean` and `evalOnnxLayerNorm` in
    `Vane/Spec/OnnxGraphSem.lean`) quantize epsilon via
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


def _require_shape(arr: np.ndarray, expected: Tuple[int, ...], label: str) -> None:
    if arr.shape != expected:
        raise ValueError(f"{label} shape {arr.shape} != expected {expected}")


# ============================================================================
# Pure-Python PyTorch Zip Checkpoint (.ckpt) & NeMo (.nemo) Reader
# ============================================================================


@dataclass
class _StorageRef:
    dtype: np.dtype
    key: str
    n_elems: int
    is_bf16: bool = False


@dataclass
class _TensorRef:
    storage: _StorageRef
    storage_offset: int
    size: Tuple[int, ...]
    stride: Tuple[int, ...]


_TORCH_STORAGE_TYPES: Dict[str, Tuple[np.dtype, bool]] = {
    "FloatStorage": (np.dtype("<f4"), False),
    "HalfStorage": (np.dtype("<f2"), False),
    "BFloat16Storage": (np.dtype("<u2"), True),
    "DoubleStorage": (np.dtype("<f8"), False),
    "LongStorage": (np.dtype("<i8"), False),
    "IntStorage": (np.dtype("<i4"), False),
    "ShortStorage": (np.dtype("<i2"), False),
    "CharStorage": (np.dtype("<i1"), False),
    "ByteStorage": (np.dtype("<u1"), False),
    "BoolStorage": (np.dtype("?"), False),
}


def _rebuild_tensor_v2(
    storage: _StorageRef,
    storage_offset: int,
    size: Sequence[int],
    stride: Sequence[int],
    *args: Any,
) -> _TensorRef:
    return _TensorRef(
        storage=storage,
        storage_offset=int(storage_offset),
        size=tuple(int(d) for d in size),
        stride=tuple(int(s) for s in stride),
    )


def _rebuild_tensor(storage: _StorageRef, storage_offset: int, size: Sequence[int], stride: Sequence[int]) -> _TensorRef:
    return _rebuild_tensor_v2(storage, storage_offset, size, stride)


class _TorchStateDictUnpickler(pickle.Unpickler):
    """Minimal safe unpickler for PyTorch zip checkpoints (zero torch dependency)."""

    def find_class(self, module: str, name: str) -> Any:
        if module == "collections" and name == "OrderedDict":
            return collections.OrderedDict
        if module == "torch._utils" and name == "_rebuild_tensor_v2":
            return _rebuild_tensor_v2
        if module == "torch._utils" and name == "_rebuild_tensor":
            return _rebuild_tensor
        if module == "torch" and name in _TORCH_STORAGE_TYPES:
            return name
        raise pickle.UnpicklingError(f"Unsupported pickle global {module}.{name}")

    def persistent_load(self, saved_id: Any) -> _StorageRef:
        if not (isinstance(saved_id, tuple) and len(saved_id) >= 5 and saved_id[0] == "storage"):
            raise pickle.UnpicklingError(f"Unsupported persistent_load payload: {saved_id!r}")
        st_type = saved_id[1]
        if st_type not in _TORCH_STORAGE_TYPES:
            raise pickle.UnpicklingError(f"Unsupported torch storage type: {st_type!r}")
        dtype, is_bf16 = _TORCH_STORAGE_TYPES[st_type]
        return _StorageRef(dtype=dtype, key=str(saved_id[2]), n_elems=int(saved_id[4]), is_bf16=is_bf16)


class _TorchZipStore:
    """Pure-Python reader for a PyTorch zip `model_weights.ckpt` (honoring storage_offset & stride)."""

    def __init__(self, ckpt_file: Any) -> None:
        self._zf = zipfile.ZipFile(ckpt_file, "r")
        try:
            pkl_members = [n for n in self._zf.namelist() if n.endswith("/data.pkl") or n == "data.pkl"]
            if not pkl_members:
                raise ValueError("PyTorch checkpoint archive missing data.pkl")
            pkl_name = pkl_members[0]
            self._prefix = pkl_name[: -len("data.pkl")]
            raw_pkl = self._zf.read(pkl_name)
            loaded = _TorchStateDictUnpickler(io.BytesIO(raw_pkl)).load()
            if isinstance(loaded, dict) and "state_dict" in loaded and isinstance(loaded["state_dict"], dict):
                loaded = loaded["state_dict"]
            if not isinstance(loaded, dict):
                raise ValueError(f"Expected dict state_dict in checkpoint, got {type(loaded).__name__}")
            self.tensors: Dict[str, _TensorRef] = {
                k: v for k, v in loaded.items() if isinstance(v, _TensorRef)
            }
        except Exception:
            self._zf.close()
            raise

    def close(self) -> None:
        self._zf.close()

    def has(self, name: str) -> bool:
        return name in self.tensors

    def get_f32(self, name: str) -> np.ndarray:
        if name not in self.tensors:
            raise KeyError(f"Missing tensor '{name}' in PyTorch zip checkpoint")
        tref = self.tensors[name]
        st = tref.storage
        member = f"{self._prefix}data/{st.key}"
        raw = self._zf.read(member)
        itemsize = st.dtype.itemsize
        total_elems = len(raw) // itemsize
        if tref.storage_offset < 0 or tref.storage_offset > total_elems:
            raise ValueError(
                f"Tensor '{name}' storage_offset={tref.storage_offset} out of range for {total_elems} elements"
            )
        base = np.frombuffer(raw, dtype=st.dtype)
        if len(tref.size) == 0:
            if tref.storage_offset >= total_elems:
                raise ValueError(f"Scalar tensor '{name}' storage_offset={tref.storage_offset} out of bounds")
            raw_arr = base[tref.storage_offset : tref.storage_offset + 1].reshape(())
        else:
            if len(tref.size) != len(tref.stride):
                raise ValueError(
                    f"Tensor '{name}' size/stride rank mismatch: size={tref.size}, stride={tref.stride}"
                )
            if any(d < 0 for d in tref.size):
                raise ValueError(f"Tensor '{name}' has negative dimension in shape {tref.size}")
            if any(s < 0 for s in tref.stride):
                raise ValueError(f"Tensor '{name}' has unsupported negative stride {tref.stride}")
            if any(d == 0 for d in tref.size):
                return np.empty(tref.size, dtype=np.float32)
            # Verify maximum accessed element index is within storage bounds
            max_idx = tref.storage_offset
            for d, s in zip(tref.size, tref.stride):
                max_idx += (d - 1) * s
            if max_idx >= total_elems:
                raise ValueError(
                    f"Tensor '{name}' strided slice max_idx={max_idx} exceeds storage size {total_elems}"
                )
            byte_off = tref.storage_offset * itemsize
            byte_strides = tuple(s * itemsize for s in tref.stride)
            raw_arr = np.ndarray(
                shape=tref.size,
                dtype=st.dtype,
                buffer=raw,
                offset=byte_off,
                strides=byte_strides,
            )
        if st.is_bf16:
            return (np.ascontiguousarray(raw_arr, dtype="<u2").astype(np.uint32) << 16).view(np.float32)
        return np.ascontiguousarray(raw_arr, dtype=np.float32)


def _parse_simple_yaml_scalar(val: str) -> Any:
    s = val.strip()
    if s in ("null", "Null", "NULL", "~", ""):
        return None
    if s in ("true", "True", "TRUE"):
        return True
    if s in ("false", "False", "FALSE"):
        return False
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        return s[1:-1].replace("''", "'")
    if len(s) >= 2 and s[0] == '"' and s[-1] == '"':
        try:
            return json.loads(s)
        except json.JSONDecodeError:
            return s[1:-1]
    try:
        return int(s)
    except ValueError:
        pass
    try:
        return float(s)
    except ValueError:
        return s


def _strip_yaml_comment(line: str) -> str:
    """Strip an unquoted YAML `#` comment while preserving `#` inside single/double quotes."""
    in_single = False
    in_double = False
    escaped = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if in_double:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_double = False
        elif in_single:
            if ch == "'":
                if i + 1 < n and line[i + 1] == "'":
                    i += 1  # YAML escaped single quote ''
                else:
                    in_single = False
        else:
            if ch in ('"', "'") and (i == 0 or line[i - 1].isspace() or line[i - 1] in "[:,{"):
                if ch == '"':
                    in_double = True
                else:
                    in_single = True
            elif ch == "#" and (i == 0 or line[i - 1].isspace()):
                return line[:i]
        i += 1
    return line


def _parse_nemo_yaml(text: str) -> Dict[str, Any]:
    """Minimal indentation-based YAML reader for NeMo `model_config.yaml` (zero PyYAML)."""
    root: Dict[str, Any] = {}
    # Stack holds (indent, container) where container is dict or list
    stack: List[Tuple[int, Any]] = [(-1, root)]
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        raw = _strip_yaml_comment(lines[i])
        i += 1
        stripped = raw.strip()
        if not stripped:
            continue
        indent = len(raw) - len(raw.lstrip(" "))
        is_list_item = stripped.startswith("- ")
        while len(stack) > 1 and (
            indent < stack[-1][0]
            or (indent == stack[-1][0] and not (is_list_item and isinstance(stack[-1][1], list)))
        ):
            stack.pop()
        parent = stack[-1][1]
        if is_list_item:
            item_str = stripped[2:].strip()
            if isinstance(parent, list):
                parent.append(_parse_simple_yaml_scalar(item_str))
            continue
        if ":" not in stripped:
            continue
        key, _, rest = stripped.partition(":")
        key = key.strip().strip("'\"")
        val_str = rest.strip()
        if val_str == "":
            # Peek next non-empty line to see if child is a list or dict
            j = i
            next_is_list = False
            while j < len(lines):
                ns_raw = _strip_yaml_comment(lines[j])
                ns = ns_raw.strip()
                if ns:
                    next_indent = len(ns_raw) - len(ns_raw.lstrip(" "))
                    if next_indent > indent and ns.startswith("- "):
                        next_is_list = True
                    elif next_indent == indent and ns.startswith("- "):
                        next_is_list = True
                    break
                j += 1
            child: Any = [] if next_is_list else {}
            if isinstance(parent, dict):
                parent[key] = child
            stack.append((indent, child))
        else:
            if val_str.startswith("[") and val_str.endswith("]"):
                inner = val_str[1:-1].strip()
                parsed_list = [_parse_simple_yaml_scalar(x) for x in inner.split(",")] if inner else []
                if isinstance(parent, dict):
                    parent[key] = parsed_list
            else:
                if isinstance(parent, dict):
                    parent[key] = _parse_simple_yaml_scalar(val_str)
    return root


# ============================================================================
# Unified Parakeet Config & Weight Store (HF Safetensors + NeMo .nemo)
# ============================================================================


@dataclass
class ParakeetConfig:
    source_format: str  # "hf_safetensors" or "nemo"
    d_model: int
    intermediate_size: int
    encoder_layers: int
    num_heads: int
    head_dim: int
    num_mel_bins: int
    conv_kernel_size: int
    subsampling_factor: int
    subsampling_conv_channels: int
    scale_input: bool
    pred_hidden: int
    pred_layers: int
    joint_hidden: int
    vocab_size: int  # number of non-blank tokens (8192 for v3, 1024 for v2)
    blank_token_id: int  # == vocab_size
    durations: List[int]
    max_symbols_per_step: int
    sample_rate: int
    n_fft: int
    win_length: int
    hop_length: int
    preemphasis: float
    vocab: List[str]
    tokenizer_json_path: Optional[Path] = None
    processor_config_path: Optional[Path] = None


def _hf_to_nemo_key(hf_key: str) -> str:
    """Translate canonical HF `ParakeetForTDT` key to NeMo `EncDecRNNTBPEModel` key."""
    if hf_key.startswith("encoder.subsampling.layers."):
        return "encoder.pre_encode.conv." + hf_key[len("encoder.subsampling.layers.") :]
    if hf_key.startswith("encoder.subsampling.linear."):
        return "encoder.pre_encode.out." + hf_key[len("encoder.subsampling.linear.") :]
    if hf_key.startswith("encoder.layers."):
        k = hf_key
        k = k.replace(".self_attn.q_proj.", ".self_attn.linear_q.")
        k = k.replace(".self_attn.k_proj.", ".self_attn.linear_k.")
        k = k.replace(".self_attn.v_proj.", ".self_attn.linear_v.")
        k = k.replace(".self_attn.o_proj.", ".self_attn.linear_out.")
        k = k.replace(".self_attn.relative_k_proj.", ".self_attn.linear_pos.")
        k = k.replace(".self_attn.bias_u", ".self_attn.pos_bias_u")
        k = k.replace(".self_attn.bias_v", ".self_attn.pos_bias_v")
        k = k.replace(".conv.norm.", ".conv.batch_norm.")
        return k
    if hf_key.startswith("encoder_projector."):
        return "joint.enc." + hf_key[len("encoder_projector.") :]
    if hf_key == "decoder.embedding.weight":
        return "decoder.prediction.embed.weight"
    if hf_key.startswith("decoder.lstm."):
        return "decoder.prediction.dec_rnn.lstm." + hf_key[len("decoder.lstm.") :]
    if hf_key.startswith("decoder.decoder_projector."):
        return "joint.pred." + hf_key[len("decoder.decoder_projector.") :]
    if hf_key.startswith("joint.head."):
        return "joint.joint_net.2." + hf_key[len("joint.head.") :]
    return hf_key


class ParakeetWeightStore:
    """Unified weight reader supporting HF `safetensors` and NeMo `.nemo` checkpoints."""

    def __init__(
        self,
        *,
        hf_store: Optional[SafetensorsStore] = None,
        nemo_zip: Optional[_TorchZipStore] = None,
        nemo_tar: Optional[tarfile.TarFile] = None,
        nemo_tmp_ckpt: Optional[Path] = None,
    ) -> None:
        self._hf = hf_store
        self._nemo = nemo_zip
        self._tar = nemo_tar
        self._tmp_ckpt = nemo_tmp_ckpt

    def close(self) -> None:
        if self._nemo is not None:
            self._nemo.close()
            self._nemo = None
        if self._tar is not None:
            self._tar.close()
            self._tar = None
        if self._tmp_ckpt is not None and self._tmp_ckpt.exists():
            self._tmp_ckpt.unlink()
            self._tmp_ckpt = None

    def has(self, canonical_key: str) -> bool:
        if self._hf is not None:
            return self._hf.has(canonical_key)
        if self._nemo is not None:
            return self._nemo.has(_hf_to_nemo_key(canonical_key))
        return False

    def get_f32(self, canonical_key: str) -> np.ndarray:
        if self._hf is not None:
            return self._hf.get_f32(canonical_key)
        if self._nemo is not None:
            return self._nemo.get_f32(_hf_to_nemo_key(canonical_key))
        raise RuntimeError("ParakeetWeightStore is closed")


def _extract_vocab_from_tokenizer_json(tok_path: Path, expected_vocab: int) -> List[str]:
    tok = json.loads(tok_path.read_text(encoding="utf-8"))
    vmap = tok.get("model", {}).get("vocab", {})
    if isinstance(vmap, dict):
        vocab = [""] * len(vmap)
        for piece, idx in vmap.items():
            ii = int(idx)
            if 0 <= ii < len(vocab):
                vocab[ii] = str(piece)
    elif isinstance(vmap, list):
        vocab = [str(entry[0]) if isinstance(entry, list) else str(entry) for entry in vmap]
    else:
        raise ValueError(f"Unsupported vocab format in {tok_path}")
    if len(vocab) != expected_vocab:
        raise ValueError(f"tokenizer.json vocab length {len(vocab)} != expected {expected_vocab}")
    return vocab


def _load_hf_parakeet(model_dir: Path) -> Tuple[ParakeetConfig, ParakeetWeightStore]:
    cfg_raw = json.loads((model_dir / "config.json").read_text(encoding="utf-8"))
    mtype = str(cfg_raw.get("model_type", "")).lower()
    if mtype != "parakeet_tdt":
        raise ValueError(f"Unsupported model_type '{mtype}' in {model_dir / 'config.json'} (expected 'parakeet_tdt')")

    enc = cfg_raw["encoder_config"]
    d_model = int(enc["hidden_size"])
    num_heads = int(enc["num_attention_heads"])
    if num_heads <= 0 or d_model % num_heads != 0:
        raise ValueError(f"Invalid d_model={d_model}, num_heads={num_heads}")
    head_dim = d_model // num_heads
    if enc.get("attention_bias", False):
        raise ValueError("encoder_config.attention_bias=true is not supported")
    if enc.get("convolution_bias", False):
        raise ValueError("encoder_config.convolution_bias=true is not supported")
    if enc.get("scale_input", False):
        raise ValueError("encoder_config.scale_input=true is not supported")
    if int(enc.get("subsampling_factor", 8)) != 8:
        raise ValueError(f"Unsupported subsampling_factor={enc.get('subsampling_factor')} (expected 8)")
    if int(enc.get("subsampling_conv_kernel_size", 3)) != 3 or int(enc.get("subsampling_conv_stride", 2)) != 2:
        raise ValueError("Only dw_striding 3x3 stride-2 subsampling is supported")
    if str(enc.get("hidden_act", "silu")).lower() != "silu":
        raise ValueError(f"Unsupported encoder hidden_act '{enc.get('hidden_act')}' (expected 'silu')")
    if str(cfg_raw.get("hidden_act", "relu")).lower() != "relu":
        raise ValueError(f"Unsupported joint hidden_act '{cfg_raw.get('hidden_act')}' (expected 'relu')")

    # HF config stores vocab_size = blank_token_id + 1 (8193)
    blank_id = int(cfg_raw["blank_token_id"])
    hf_vocab_size = int(cfg_raw["vocab_size"])
    if hf_vocab_size != blank_id + 1:
        raise ValueError(f"Expected vocab_size == blank_token_id + 1, got {hf_vocab_size} vs {blank_id}")
    vocab_size = blank_id

    proc_path = model_dir / "processor_config.json"
    sr, n_fft, win_len, hop_len, preemph = SAMPLE_RATE, N_FFT, WIN_LENGTH, HOP_LENGTH, PREEMPHASIS
    if proc_path.exists():
        pcfg = json.loads(proc_path.read_text(encoding="utf-8")).get("feature_extractor", {})
        sr = int(pcfg.get("sampling_rate", sr))
        n_fft = int(pcfg.get("n_fft", n_fft))
        win_len = int(pcfg.get("win_length", win_len))
        hop_len = int(pcfg.get("hop_length", hop_len))
        preemph = float(pcfg.get("preemphasis", preemph))

    tok_path = model_dir / "tokenizer.json"
    if not tok_path.exists():
        raise FileNotFoundError(f"Missing tokenizer.json in {model_dir}")
    vocab = _extract_vocab_from_tokenizer_json(tok_path, vocab_size)

    durations = [int(d) for d in cfg_raw["durations"]]
    if not durations:
        raise ValueError("durations must be non-empty")

    cfg = ParakeetConfig(
        source_format="hf_safetensors",
        d_model=d_model,
        intermediate_size=int(enc["intermediate_size"]),
        encoder_layers=int(enc["num_hidden_layers"]),
        num_heads=num_heads,
        head_dim=head_dim,
        num_mel_bins=int(enc["num_mel_bins"]),
        conv_kernel_size=int(enc["conv_kernel_size"]),
        subsampling_factor=int(enc.get("subsampling_factor", 8)),
        subsampling_conv_channels=int(enc.get("subsampling_conv_channels", 256)),
        scale_input=bool(enc.get("scale_input", False)),
        pred_hidden=int(cfg_raw["decoder_hidden_size"]),
        pred_layers=int(cfg_raw.get("num_decoder_layers", 2)),
        joint_hidden=int(cfg_raw["decoder_hidden_size"]),
        vocab_size=vocab_size,
        blank_token_id=blank_id,
        durations=durations,
        max_symbols_per_step=int(cfg_raw.get("max_symbols_per_step", 10)),
        sample_rate=sr,
        n_fft=n_fft,
        win_length=win_len,
        hop_length=hop_len,
        preemphasis=preemph,
        vocab=vocab,
        tokenizer_json_path=tok_path,
        processor_config_path=proc_path if proc_path.exists() else None,
    )
    return cfg, ParakeetWeightStore(hf_store=SafetensorsStore(model_dir))


def _load_nemo_parakeet(nemo_path: Path) -> Tuple[ParakeetConfig, ParakeetWeightStore]:
    tf = tarfile.open(nemo_path, mode="r:*")
    tmp_ckpt: Optional[Path] = None
    zstore: Optional[_TorchZipStore] = None
    try:
        members = {m.name.lstrip("./"): m for m in tf.getmembers()}
        if "model_config.yaml" not in members:
            raise ValueError(f"NeMo archive '{nemo_path}' missing model_config.yaml")
        if "model_weights.ckpt" not in members:
            raise ValueError(f"NeMo archive '{nemo_path}' missing model_weights.ckpt")

        yaml_f = tf.extractfile(members["model_config.yaml"])
        if yaml_f is None:
            raise ValueError("Failed to read model_config.yaml from .nemo archive")
        ycfg = _parse_nemo_yaml(yaml_f.read().decode("utf-8"))

        enc = ycfg.get("encoder", {})
        dec = ycfg.get("decoder", {})
        prednet = dec.get("prednet", {})
        joint = ycfg.get("joint", {})
        jointnet = joint.get("jointnet", {})
        mdef = ycfg.get("model_defaults", {})
        pre = ycfg.get("preprocessor", {})

        d_model = int(enc["d_model"])
        num_heads = int(enc["n_heads"])
        if num_heads <= 0 or d_model % num_heads != 0:
            raise ValueError(f"Invalid d_model={d_model}, n_heads={num_heads}")
        if str(enc.get("subsampling", "dw_striding")) != "dw_striding":
            raise ValueError(f"Unsupported NeMo subsampling '{enc.get('subsampling')}' (expected 'dw_striding')")
        if int(enc.get("subsampling_factor", 8)) != 8:
            raise ValueError(f"Unsupported NeMo subsampling_factor={enc.get('subsampling_factor')} (expected 8)")
        if str(enc.get("conv_norm_type", "batch_norm")) != "batch_norm":
            raise ValueError(f"Unsupported NeMo conv_norm_type '{enc.get('conv_norm_type')}'")
        if bool(enc.get("xscaling", False)):
            raise ValueError("encoder.xscaling=true is not supported")
        if bool(enc.get("use_bias", False)):
            raise ValueError("encoder.use_bias=true is not supported")
        if str(enc.get("self_attention_model", "rel_pos")) != "rel_pos":
            raise ValueError(
                f"Unsupported NeMo self_attention_model '{enc.get('self_attention_model')}' (expected 'rel_pos')"
            )

        vocab_size = int(dec.get("vocab_size", joint.get("num_classes", 0)))
        vocab_list: List[str] = []
        # Prefer *_tokenizer.vocab TSV inside the .nemo archive (avoids YAML quoting edge cases)
        spe_members = sorted(nm for nm in members if nm.endswith("_tokenizer.vocab") or nm == "tokenizer.vocab")
        if spe_members:
            sf = tf.extractfile(members[spe_members[0]])
            if sf is not None:
                for line in sf.read().decode("utf-8").splitlines():
                    if line:
                        vocab_list.append(line.split("\t", 1)[0])
        if len(vocab_list) != vocab_size:
            joint_vocab = joint.get("vocabulary")
            if isinstance(joint_vocab, list) and len(joint_vocab) == vocab_size:
                vocab_list = [str(v) for v in joint_vocab]
        if len(vocab_list) != vocab_size:
            raise ValueError(f"NeMo vocab size mismatch: parsed {len(vocab_list)} vs config vocab_size={vocab_size}")

        durations = [int(d) for d in mdef.get("tdt_durations", [0, 1, 2, 3, 4])]
        if not durations:
            raise ValueError("NeMo tdt_durations must be non-empty")

        sr = int(pre.get("sample_rate", SAMPLE_RATE))
        win_len = int(round(float(pre.get("window_size", 0.025)) * sr))
        hop_len = int(round(float(pre.get("window_stride", 0.01)) * sr))
        n_fft = int(pre.get("n_fft", N_FFT))
        preemph = float(pre.get("preemph", PREEMPHASIS))

        # Stream model_weights.ckpt to a temporary file so ZipFile can seek randomly
        fd, tmp_ckpt_str = tempfile.mkstemp(prefix="vane_nemo_ckpt_", suffix=".ckpt")
        os.close(fd)
        tmp_ckpt = Path(tmp_ckpt_str)
        ckpt_src = tf.extractfile(members["model_weights.ckpt"])
        if ckpt_src is None:
            raise ValueError("Failed to read model_weights.ckpt from .nemo archive")
        with ckpt_src, tmp_ckpt.open("wb") as dst:
            shutil.copyfileobj(ckpt_src, dst, length=1024 * 1024)

        zstore = _TorchZipStore(tmp_ckpt)
        cfg = ParakeetConfig(
            source_format="nemo",
            d_model=d_model,
            intermediate_size=d_model * int(enc.get("ff_expansion_factor", 4)),
            encoder_layers=int(enc["n_layers"]),
            num_heads=num_heads,
            head_dim=d_model // num_heads,
            num_mel_bins=int(enc.get("feat_in", 128)),
            conv_kernel_size=int(enc.get("conv_kernel_size", 9)),
            subsampling_factor=int(enc.get("subsampling_factor", 8)),
            subsampling_conv_channels=int(enc.get("subsampling_conv_channels", 256)),
            scale_input=False,
            pred_hidden=int(prednet.get("pred_hidden", mdef.get("pred_hidden", 640))),
            pred_layers=int(prednet.get("pred_rnn_layers", 2)),
            joint_hidden=int(jointnet.get("joint_hidden", mdef.get("joint_hidden", 640))),
            vocab_size=vocab_size,
            blank_token_id=vocab_size,
            durations=durations,
            max_symbols_per_step=10,
            sample_rate=sr,
            n_fft=n_fft,
            win_length=win_len,
            hop_length=hop_len,
            preemphasis=preemph,
            vocab=vocab_list,
            tokenizer_json_path=None,
            processor_config_path=None,
        )
        return cfg, ParakeetWeightStore(nemo_zip=zstore, nemo_tar=tf, nemo_tmp_ckpt=tmp_ckpt)
    except Exception:
        if zstore is not None:
            zstore.close()
        tf.close()
        if tmp_ckpt is not None:
            tmp_ckpt.unlink(missing_ok=True)
        raise


def resolve_and_load_parakeet(model_arg: str, cache_root: Path) -> Tuple[ParakeetConfig, ParakeetWeightStore]:
    """Resolve local dir, local `.nemo` file, or HF repo ID and load config + weights."""
    p = Path(model_arg)
    if p.exists():
        if p.is_file() and p.suffix == ".nemo":
            return _load_nemo_parakeet(p.resolve())
        if p.is_dir():
            if (p / "config.json").exists() and (
                (p / "model.safetensors").exists() or (p / "model.safetensors.index.json").exists()
            ):
                return _load_hf_parakeet(p.resolve())
            nemo_files = sorted(p.glob("*.nemo"))
            if nemo_files:
                return _load_nemo_parakeet(nemo_files[0].resolve())
            raise FileNotFoundError(
                f"Directory '{p}' contains neither HF model.safetensors + config.json nor a *.nemo archive"
            )
        raise ValueError(f"Unsupported local model path '{p}' (expected HF dir or .nemo file)")

    # Remote HuggingFace repo ID
    local_dir = cache_root / model_arg.replace("/", "__")
    local_dir.mkdir(parents=True, exist_ok=True)
    ua = "vane-parakeet-exporter/1.0"

    cfg_dl = _download_hf_file(model_arg, "config.json", local_dir, optional=True, user_agent=ua)
    if cfg_dl is not None:
        _download_hf_file(model_arg, "tokenizer.json", local_dir, optional=False, user_agent=ua)
        for opt in ("processor_config.json", "generation_config.json", "tokenizer_config.json"):
            _download_hf_file(model_arg, opt, local_dir, optional=True, user_agent=ua)
        idx = _download_hf_file(model_arg, "model.safetensors.index.json", local_dir, optional=True, user_agent=ua)
        if idx is not None:
            index = json.loads(idx.read_text(encoding="utf-8"))
            for shard in sorted(set(index["weight_map"].values())):
                _download_hf_file(model_arg, shard, local_dir, optional=False, user_agent=ua)
        else:
            _download_hf_file(model_arg, "model.safetensors", local_dir, optional=False, user_agent=ua)
        return _load_hf_parakeet(local_dir)

    # Fallback: NeMo-only repo (e.g. nvidia/parakeet-tdt-0.6b-v2 -> parakeet-tdt-0.6b-v2.nemo)
    repo_basename = model_arg.rstrip("/").split("/")[-1]
    nemo_file = _download_hf_file(model_arg, f"{repo_basename}.nemo", local_dir, optional=False, user_agent=ua)
    if nemo_file is None:
        raise FileNotFoundError(f"Could not download HF safetensors or {repo_basename}.nemo from {model_arg}")
    return _load_nemo_parakeet(nemo_file)


# ============================================================================
# Relative Positional Encoding & ONNX Graph Builders
# ============================================================================


def compute_rel_pos_encoding(t_enc: int, d_model: int) -> np.ndarray:
    """Compute exact NeMo/Parakeet RelPositionalEncoding `[2*T - 1, D]` in FP32.

    Index 0 corresponds to relative distance `+(T - 1)`, index `T - 1` to distance `0`,
    and index `2*T - 2` to distance `-(T - 1)`.
    """
    pos = np.arange(0, t_enc, dtype=np.float64)[:, None]
    div = np.exp(np.arange(0, d_model, 2, dtype=np.float64) * -(math.log(10000.0) / float(d_model)))[None, :]
    pe_pos = np.zeros((t_enc, d_model), dtype=np.float64)
    pe_neg = np.zeros((t_enc, d_model), dtype=np.float64)
    pe_pos[:, 0::2] = np.sin(pos * div)
    pe_pos[:, 1::2] = np.cos(pos * div)
    pe_neg[:, 0::2] = np.sin(-pos * div)
    pe_neg[:, 1::2] = np.cos(-pos * div)
    return np.concatenate([pe_pos[::-1], pe_neg[1:]], axis=0).astype(np.float32)


def _emit_prescaled_layernorm_3d(
    pfx: str,
    inp: str,
    out: str,
    gamma: np.ndarray,
    beta: np.ndarray,
    d_model: int,
    use_prescale: bool,
    inits: List[Tuple[str, np.ndarray]],
    nodes: List[bytes],
) -> None:
    """Emit scale-invariant pre-scaled channels-first LayerNorm on `[1, D, T]` along `axis=1`.

    Uses `Unsqueeze(axis=2)` -> 4D `[1, D, 1, T]` -> `ReduceMean(axis=1)` -> `Squeeze(axis=2)`
    (sharing graph-level `ax1`, `ax2`, `ln_eps`, and optional `ln_alpha` initializers).
    """
    _require_shape(gamma, (d_model,), f"{pfx}.weight")
    _require_shape(beta, (d_model,), f"{pfx}.bias")
    inits.append((f"{pfx}_g", canonicalize_fp16(gamma.reshape(1, d_model, 1, 1), f"{pfx}_g")))
    inits.append((f"{pfx}_b", canonicalize_fp16(beta.reshape(1, d_model, 1, 1), f"{pfx}_b")))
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


def _emit_silu(pfx: str, inp: str, out: str, nodes: List[bytes]) -> None:
    nodes.append(_pb_node("Sigmoid", f"{pfx}_sig", [inp], [f"{pfx}_s"]))
    nodes.append(_pb_node("Mul", f"{pfx}_mul", [inp, f"{pfx}_s"], [out]))


def build_enc_stem_onnx(cfg: ParakeetConfig, store: ParakeetWeightStore, t_mel: int) -> bytes:
    """Build `enc_stem`: `[1, 1, t_mel, num_mel_bins]` -> `[1, d_model, t_enc]`."""
    c_sub = cfg.subsampling_conv_channels
    f_mel = cfg.num_mel_bins
    t_enc = t_mel // 8
    f_out = f_mel // 8
    flat_dim = c_sub * f_out

    w0 = store.get_f32("encoder.subsampling.layers.0.weight")
    b0 = store.get_f32("encoder.subsampling.layers.0.bias")
    w2 = store.get_f32("encoder.subsampling.layers.2.weight")
    b2 = store.get_f32("encoder.subsampling.layers.2.bias")
    w3 = store.get_f32("encoder.subsampling.layers.3.weight")
    b3 = store.get_f32("encoder.subsampling.layers.3.bias")
    w5 = store.get_f32("encoder.subsampling.layers.5.weight")
    b5 = store.get_f32("encoder.subsampling.layers.5.bias")
    w6 = store.get_f32("encoder.subsampling.layers.6.weight")
    b6 = store.get_f32("encoder.subsampling.layers.6.bias")
    lw = store.get_f32("encoder.subsampling.linear.weight")
    lb = store.get_f32("encoder.subsampling.linear.bias")

    _require_shape(w0, (c_sub, 1, 3, 3), "subsampling.layers.0.weight")
    _require_shape(b0, (c_sub,), "subsampling.layers.0.bias")
    _require_shape(w2, (c_sub, 1, 3, 3), "subsampling.layers.2.weight")
    _require_shape(b2, (c_sub,), "subsampling.layers.2.bias")
    _require_shape(w3, (c_sub, c_sub, 1, 1), "subsampling.layers.3.weight")
    _require_shape(b3, (c_sub,), "subsampling.layers.3.bias")
    _require_shape(w5, (c_sub, 1, 3, 3), "subsampling.layers.5.weight")
    _require_shape(b5, (c_sub,), "subsampling.layers.5.bias")
    _require_shape(w6, (c_sub, c_sub, 1, 1), "subsampling.layers.6.weight")
    _require_shape(b6, (c_sub,), "subsampling.layers.6.bias")
    _require_shape(lw, (cfg.d_model, flat_dim), "subsampling.linear.weight")
    _require_shape(lb, (cfg.d_model,), "subsampling.linear.bias")

    inits: List[Tuple[str, np.ndarray]] = [
        ("c0_w", canonicalize_fp16(w0, "c0_w")),
        ("c0_b", canonicalize_fp16(b0, "c0_b")),
        ("dw1_w", canonicalize_fp16(w2, "dw1_w")),
        ("dw1_b", canonicalize_fp16(b2, "dw1_b")),
        ("pw1_w", canonicalize_fp16(w3, "pw1_w")),
        ("pw1_b", canonicalize_fp16(b3, "pw1_b")),
        ("dw2_w", canonicalize_fp16(w5, "dw2_w")),
        ("dw2_b", canonicalize_fp16(b5, "dw2_b")),
        ("pw2_w", canonicalize_fp16(w6, "pw2_w")),
        ("pw2_b", canonicalize_fp16(b6, "pw2_b")),
    ]
    extra: List[bytes] = [_pb_tensor_i64("sh_flat", [1, flat_dim, t_enc])]
    nodes: List[bytes] = [
        _pb_node(
            "Conv", "c0", ["mel", "c0_w", "c0_b"], ["h0"],
            [_pb_attr_ints("kernel_shape", [3, 3]), _pb_attr_ints("strides", [2, 2]), _pb_attr_ints("pads", [1, 1, 1, 1])],
        ),
        _pb_node("Relu", "r0", ["h0"], ["a0"]),
        _pb_node(
            "Conv", "dw1", ["a0", "dw1_w", "dw1_b"], ["h1"],
            [
                _pb_attr_ints("kernel_shape", [3, 3]),
                _pb_attr_ints("strides", [2, 2]),
                _pb_attr_ints("pads", [1, 1, 1, 1]),
                _pb_attr_int("group", c_sub),
            ],
        ),
        _pb_node(
            "Conv", "pw1", ["h1", "pw1_w", "pw1_b"], ["h2"],
            [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])],
        ),
        _pb_node("Relu", "r1", ["h2"], ["a1"]),
        _pb_node(
            "Conv", "dw2", ["a1", "dw2_w", "dw2_b"], ["h3"],
            [
                _pb_attr_ints("kernel_shape", [3, 3]),
                _pb_attr_ints("strides", [2, 2]),
                _pb_attr_ints("pads", [1, 1, 1, 1]),
                _pb_attr_int("group", c_sub),
            ],
        ),
        _pb_node(
            "Conv", "pw2", ["h3", "pw2_w", "pw2_b"], ["h4"],
            [_pb_attr_ints("kernel_shape", [1, 1]), _pb_attr_ints("strides", [1, 1])],
        ),
        _pb_node("Relu", "r2", ["h4"], ["a2"]),
        # [1, C_sub, T_enc, F_out] -> Transpose([0,1,3,2]) -> [1, C_sub, F_out, T_enc] -> Reshape([1, C_sub*F_out, T_enc])
        _pb_node("Transpose", "tr_cf", ["a2"], ["a2_t"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
        _pb_node("Reshape", "flat_cf", ["a2_t", "sh_flat"], ["flat"]),
    ]
    emit_conv_pointwise("pre_out", "flat", "y", lw, lb, "fp16", inits, extra, nodes, is_1d=True)
    return _pb_model(
        "parakeet_enc_stem",
        [("mel", [1, 1, t_mel, f_mel])],
        [("y", [1, cfg.d_model, t_enc])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def _emit_h_axis_rel_shift(
    pfx: str,
    bd_pad: str,
    out: str,
    n_heads: int,
    t_enc: int,
    extra: List[bytes],
    nodes: List[bytes],
) -> None:
    """Emit exact H-axis 0-ULP `rel_shift` on `bd_pad [1, H, T, 2*T]` -> `out [1, H, T, T]`.

    Pads H up to a multiple of 32 (64-byte DMA line width) along the channel axis, transposes
    H to W (`[1, T, 2*T, H_pad]`), executes the shift purely along the H axis (direct flat
    4-op path whenever `2 * T^2 <= 65,535`, with automatic sequential query blocking for larger
    `T`), transposes back, and slices `0:H`.
    """
    h_pad = ((n_heads + ANE_W_ALIGN - 1) // ANE_W_ALIGN) * ANE_W_ALIGN
    if h_pad == n_heads:
        bd_hp = bd_pad
    elif h_pad % n_heads == 0:
        reps = h_pad // n_heads
        bd_hp = f"{pfx}_bd_hp"
        nodes.append(_pb_node("Concat", f"{pfx}_pad_h", [bd_pad] * reps, [bd_hp], [_pb_attr_int("axis", 1)]))
    else:
        bd_hp = f"{pfx}_bd_hp"
        extra.append(_pb_tensor_i64(f"{pfx}_hpad_v", [0, 0, 0, 0, 0, h_pad - n_heads, 0, 0]))
        nodes.append(_pb_node("Pad", f"{pfx}_pad_h", [bd_pad, f"{pfx}_hpad_v"], [bd_hp]))

    nodes.append(_pb_node("Transpose", f"{pfx}_tr0", [bd_hp], [f"{pfx}_th"], [_pb_attr_ints("perm", [0, 2, 3, 1])]))

    extra.extend([
        _pb_tensor_i64(f"{pfx}_c0", [0]),
        _pb_tensor_i64(f"{pfx}_c1", [1]),
        _pb_tensor_i64(f"{pfx}_ax1", [1]),
        _pb_tensor_i64(f"{pfx}_ax2", [2]),
        _pb_tensor_i64(f"{pfx}_ct", [t_enc]),
    ])

    max_q_blk = ANE_MAX_DIM // (2 * t_enc)
    if max_q_blk <= 0:
        raise ValueError(f"t_enc={t_enc} too large for ANE rel_shift (2*T = {2 * t_enc} > {ANE_MAX_DIM})")

    if t_enc <= max_q_blk:
        # Fast unblocked path: 2 * T^2 <= 65,535 (e.g. T=160 -> 51,200)
        extra.extend([
            _pb_tensor_i64(f"{pfx}_sh_fl", [1, 1, 2 * t_enc * t_enc, h_pad]),
            _pb_tensor_i64(f"{pfx}_c2tt", [2 * t_enc * t_enc]),
            _pb_tensor_i64(f"{pfx}_sh_uf", [1, t_enc, 2 * t_enc - 1, h_pad]),
        ])
        nodes.extend([
            _pb_node("Reshape", f"{pfx}_fl", [f"{pfx}_th", f"{pfx}_sh_fl"], [f"{pfx}_flat"]),
            _pb_node("Slice", f"{pfx}_sl0", [f"{pfx}_flat", f"{pfx}_ct", f"{pfx}_c2tt", f"{pfx}_ax2", f"{pfx}_c1"], [f"{pfx}_drop"]),
            _pb_node("Reshape", f"{pfx}_uf", [f"{pfx}_drop", f"{pfx}_sh_uf"], [f"{pfx}_ufv"]),
            _pb_node("Slice", f"{pfx}_sl1", [f"{pfx}_ufv", f"{pfx}_c0", f"{pfx}_ct", f"{pfx}_ax2", f"{pfx}_c1"], [f"{pfx}_shifted_th"]),
        ])
    else:
        # Query-blocked path for large T (2 * T^2 > 65,535, i.e. T >= 182).
        # Non-final blocks slice one extra trailing row ([q0 : q1+1]) so the linear slice
        # [T - q0 : T - q0 + bsz * (2*T - 1)] fits strictly within (bsz + 1) * 2*T <= 65,535.
        blk_cap = max_q_blk - 1
        if blk_cap <= 0:
            raise ValueError(f"t_enc={t_enc} too large for query-blocked ANE rel_shift")
        blk_outs: List[str] = []
        bi = 0
        for q0 in range(0, t_enc, blk_cap):
            q1 = min(q0 + blk_cap, t_enc)
            bsz = q1 - q0
            slice_end = q1 if q1 == t_enc else q1 + 1
            in_rows = slice_end - q0
            bp = f"{pfx}_b{bi}"
            start_h = t_enc - q0
            end_h = start_h + bsz * (2 * t_enc - 1)
            extra.extend([
                _pb_tensor_i64(f"{bp}_q0", [q0]),
                _pb_tensor_i64(f"{bp}_q1", [slice_end]),
                _pb_tensor_i64(f"{bp}_sh_fl", [1, 1, in_rows * 2 * t_enc, h_pad]),
                _pb_tensor_i64(f"{bp}_s0", [start_h]),
                _pb_tensor_i64(f"{bp}_e0", [end_h]),
                _pb_tensor_i64(f"{bp}_sh_uf", [1, bsz, 2 * t_enc - 1, h_pad]),
            ])
            nodes.extend([
                _pb_node("Slice", f"{bp}_qsl", [f"{pfx}_th", f"{bp}_q0", f"{bp}_q1", f"{pfx}_ax1", f"{pfx}_c1"], [f"{bp}_in"]),
                _pb_node("Reshape", f"{bp}_fl", [f"{bp}_in", f"{bp}_sh_fl"], [f"{bp}_flat"]),
                _pb_node("Slice", f"{bp}_sl0", [f"{bp}_flat", f"{bp}_s0", f"{bp}_e0", f"{pfx}_ax2", f"{pfx}_c1"], [f"{bp}_drop"]),
                _pb_node("Reshape", f"{bp}_uf", [f"{bp}_drop", f"{bp}_sh_uf"], [f"{bp}_ufv"]),
                _pb_node("Slice", f"{bp}_sl1", [f"{bp}_ufv", f"{pfx}_c0", f"{pfx}_ct", f"{pfx}_ax2", f"{pfx}_c1"], [f"{bp}_out"]),
            ])
            blk_outs.append(f"{bp}_out")
            bi += 1
        nodes.append(_pb_node("Concat", f"{pfx}_blk_cat", blk_outs, [f"{pfx}_shifted_th"], [_pb_attr_int("axis", 1)]))

    # Return transpose [1, T, T, H_pad] -> [1, H, T, T].
    # ANE T-mode transpose requires the axis moving into W (axis 2 here, size T) to be <= 128.
    # Chunk along axis 2 in 128-wide blocks (every non-final block is 128 = 4*32, so all W-concat
    # start offsets are 64-byte DMA-aligned even when T is not a multiple of 32).
    t_mode_max_c = 128
    if h_pad != n_heads:
        extra.append(_pb_tensor_i64(f"{pfx}_ch", [n_heads]))

    if t_enc <= t_mode_max_c:
        if h_pad == n_heads:
            nodes.append(
                _pb_node("Transpose", f"{pfx}_tr1", [f"{pfx}_shifted_th"], [out], [_pb_attr_ints("perm", [0, 3, 1, 2])])
            )
        else:
            nodes.extend([
                _pb_node("Transpose", f"{pfx}_tr1", [f"{pfx}_shifted_th"], [f"{pfx}_hp_out"], [_pb_attr_ints("perm", [0, 3, 1, 2])]),
                _pb_node("Slice", f"{pfx}_sl2", [f"{pfx}_hp_out", f"{pfx}_c0", f"{pfx}_ch", f"{pfx}_ax1", f"{pfx}_c1"], [out]),
            ])
    else:
        tr_parts: List[str] = []
        ci = 0
        for k0 in range(0, t_enc, t_mode_max_c):
            k1 = min(k0 + t_mode_max_c, t_enc)
            tp = f"{pfx}_rt{ci}"
            extra.extend([
                _pb_tensor_i64(f"{tp}_k0", [k0]),
                _pb_tensor_i64(f"{tp}_k1", [k1]),
            ])
            nodes.append(
                _pb_node("Slice", f"{tp}_slk", [f"{pfx}_shifted_th", f"{tp}_k0", f"{tp}_k1", f"{pfx}_ax2", f"{pfx}_c1"], [f"{tp}_in"])
            )
            if h_pad == n_heads:
                nodes.append(
                    _pb_node("Transpose", f"{tp}_tr", [f"{tp}_in"], [f"{tp}_out"], [_pb_attr_ints("perm", [0, 3, 1, 2])])
                )
            else:
                nodes.extend([
                    _pb_node("Transpose", f"{tp}_tr", [f"{tp}_in"], [f"{tp}_hp"], [_pb_attr_ints("perm", [0, 3, 1, 2])]),
                    _pb_node("Slice", f"{tp}_slh", [f"{tp}_hp", f"{pfx}_c0", f"{pfx}_ch", f"{pfx}_ax1", f"{pfx}_c1"], [f"{tp}_out"]),
                ])
            tr_parts.append(f"{tp}_out")
            ci += 1
        nodes.append(_pb_node("Concat", f"{pfx}_rt_cat", tr_parts, [out], [_pb_attr_int("axis", 3)]))


def build_encoder_chunk_onnx(
    cfg: ParakeetConfig,
    store: ParakeetWeightStore,
    pos_emb: np.ndarray,
    layer_start: int,
    layer_count: int,
    t_enc: int,
    *,
    include_joint_enc: bool,
    ln_prescale: float,
    graph_name: str,
    quant: str = "fp16",
    joint_quant: str = "fp16",
    int4_clip: str = "max",
) -> bytes:
    """Build a FastConformer encoder chunk covering layers `[layer_start, layer_start + layer_count)`.

    Runtime inputs:
      - `x`:         `[1, d_model, t_enc]`
      - `enc_mask`:  `[1, 1, 1, t_enc]` (0.0 for valid frames, `mask_value` for padding frames)
      - `conv_mask`: `[1, 1, t_enc]`    (1.0 for valid frames, 0.0 for padding frames)
    Output:
      - `y`:         `[1, joint_hidden, t_enc]` if `include_joint_enc` else `[1, d_model, t_enc]`
    """
    d = cfg.d_model
    f_dim = cfg.intermediate_size
    h = cfg.num_heads
    dh = cfg.head_dim
    k_conv = cfg.conv_kernel_size
    pad_conv = (k_conv - 1) // 2

    use_prescale = ln_prescale != 1.0
    eps_val = _prescaled_ln_eps(DEFAULT_LN_EPS, ln_prescale) if use_prescale else DEFAULT_LN_EPS

    inits: List[Tuple[str, np.ndarray]] = [
        ("inv_sqrt_dh", canonicalize_fp16(np.array([dh ** -0.5], dtype=np.float32), "inv_sqrt_dh")),
        ("ln_eps", canonicalize_fp16(np.array([eps_val], dtype=np.float32), "ln_eps")),
    ]
    if use_prescale:
        inits.append(("ln_alpha", canonicalize_fp16(np.array([ln_prescale], dtype=np.float32), "ln_alpha")))

    extra: List[bytes] = [
        _pb_tensor_i64("ax1", [1]),
        _pb_tensor_i64("ax2", [2]),
        _pb_tensor_i64("sh_hd", [1, h, dh, t_enc]),
        _pb_tensor_i64("sh_3d", [1, d, t_enc]),
    ]
    nodes: List[bytes] = []

    cur = "x"
    for offset in range(layer_count):
        li = layer_start + offset
        lp = f"encoder.layers.{li}"
        pfx = f"l{li}"

        # 1. Macaron FFN 1: x = x + 0.5 * ff1(ln(x))  (0.5 folded into linear2)
        _emit_prescaled_layernorm_3d(
            f"{pfx}_nff1",
            cur,
            f"{pfx}_ff1_in",
            store.get_f32(f"{lp}.norm_feed_forward1.weight"),
            store.get_f32(f"{lp}.norm_feed_forward1.bias"),
            d,
            use_prescale,
            inits,
            nodes,
        )
        ff1_w1 = store.get_f32(f"{lp}.feed_forward1.linear1.weight")
        ff1_w2 = store.get_f32(f"{lp}.feed_forward1.linear2.weight")
        _require_shape(ff1_w1, (f_dim, d), f"{lp}.feed_forward1.linear1.weight")
        _require_shape(ff1_w2, (d, f_dim), f"{lp}.feed_forward1.linear2.weight")
        emit_conv_pointwise(f"{pfx}_ff1_l1", f"{pfx}_ff1_in", f"{pfx}_ff1_h1", ff1_w1, None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        _emit_silu(f"{pfx}_ff1_act", f"{pfx}_ff1_h1", f"{pfx}_ff1_a1", nodes)
        emit_conv_pointwise(f"{pfx}_ff1_l2", f"{pfx}_ff1_a1", f"{pfx}_ff1_out", 0.5 * ff1_w2, None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        nodes.append(_pb_node("Add", f"{pfx}_res1", [cur, f"{pfx}_ff1_out"], [f"{pfx}_x1"]))

        # 2. Relative-position Multi-Head Self-Attention
        _emit_prescaled_layernorm_3d(
            f"{pfx}_nsa",
            f"{pfx}_x1",
            f"{pfx}_sa_in",
            store.get_f32(f"{lp}.norm_self_att.weight"),
            store.get_f32(f"{lp}.norm_self_att.bias"),
            d,
            use_prescale,
            inits,
            nodes,
        )
        qw = store.get_f32(f"{lp}.self_attn.q_proj.weight")
        kw = store.get_f32(f"{lp}.self_attn.k_proj.weight")
        vw = store.get_f32(f"{lp}.self_attn.v_proj.weight")
        ow = store.get_f32(f"{lp}.self_attn.o_proj.weight")
        pw = store.get_f32(f"{lp}.self_attn.relative_k_proj.weight")
        bu = store.get_f32(f"{lp}.self_attn.bias_u")
        bv = store.get_f32(f"{lp}.self_attn.bias_v")
        _require_shape(qw, (d, d), f"{lp}.self_attn.q_proj.weight")
        _require_shape(kw, (d, d), f"{lp}.self_attn.k_proj.weight")
        _require_shape(vw, (d, d), f"{lp}.self_attn.v_proj.weight")
        _require_shape(ow, (d, d), f"{lp}.self_attn.o_proj.weight")
        _require_shape(pw, (d, d), f"{lp}.self_attn.relative_k_proj.weight")
        _require_shape(bu, (h, dh), f"{lp}.self_attn.bias_u")
        _require_shape(bv, (h, dh), f"{lp}.self_attn.bias_v")

        # Precompute static P_pad [1, H, d_h, 2*T] with col 0 = 0.0 and cols 1..2T-1 = linear_pos(pos_emb)
        p_raw = (pos_emb @ pw.T).reshape(2 * t_enc - 1, h, dh).transpose(1, 2, 0)  # [H, dh, 2T-1]
        p_pad = np.zeros((1, h, dh, 2 * t_enc), dtype=np.float32)
        p_pad[0, :, :, 1:] = p_raw
        inits.extend([
            (f"{pfx}_bu", canonicalize_fp16(bu.reshape(1, h, 1, dh), f"{pfx}_bu")),
            (f"{pfx}_bv", canonicalize_fp16(bv.reshape(1, h, 1, dh), f"{pfx}_bv")),
            (f"{pfx}_ppad", canonicalize_fp16(p_pad, f"{pfx}_ppad")),
        ])

        qkv_w = np.concatenate([qw, kw, vw], axis=0)
        emit_conv_pointwise(f"{pfx}_qkv", f"{pfx}_sa_in", f"{pfx}_qkv_cat", qkv_w, None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        nodes.extend([
            _pb_node("Split", f"{pfx}_qkv_sp", [f"{pfx}_qkv_cat"], [f"{pfx}_q3", f"{pfx}_k3", f"{pfx}_v3"], [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 3)]),
            _pb_node("Reshape", f"{pfx}_rq", [f"{pfx}_q3", "sh_hd"], [f"{pfx}_qh"]),
            _pb_node("Reshape", f"{pfx}_rk", [f"{pfx}_k3", "sh_hd"], [f"{pfx}_kh"]),
            _pb_node("Reshape", f"{pfx}_rv", [f"{pfx}_v3", "sh_hd"], [f"{pfx}_vh"]),
            _pb_node("Transpose", f"{pfx}_trq", [f"{pfx}_qh"], [f"{pfx}_qt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Transpose", f"{pfx}_trv", [f"{pfx}_vh"], [f"{pfx}_vt"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Add", f"{pfx}_qu_a", [f"{pfx}_qt", f"{pfx}_bu"], [f"{pfx}_qu"]),
            _pb_node("Add", f"{pfx}_qv_a", [f"{pfx}_qt", f"{pfx}_bv"], [f"{pfx}_qv"]),
            _pb_node("MatMul", f"{pfx}_mm_ac", [f"{pfx}_qu", f"{pfx}_kh"], [f"{pfx}_ac"]),
            _pb_node("MatMul", f"{pfx}_mm_bd", [f"{pfx}_qv", f"{pfx}_ppad"], [f"{pfx}_bd_pad"]),
        ])
        _emit_h_axis_rel_shift(f"{pfx}_rs", f"{pfx}_bd_pad", f"{pfx}_bd_sh", h, t_enc, extra, nodes)
        nodes.extend([
            _pb_node("Add", f"{pfx}_add_sc", [f"{pfx}_ac", f"{pfx}_bd_sh"], [f"{pfx}_sc_raw"]),
            _pb_node("Mul", f"{pfx}_mul_sc", [f"{pfx}_sc_raw", "inv_sqrt_dh"], [f"{pfx}_sc_s"]),
            _pb_node("Add", f"{pfx}_msk_sc", [f"{pfx}_sc_s", "enc_mask"], [f"{pfx}_sc_m"]),
            _pb_node("Softmax", f"{pfx}_sm", [f"{pfx}_sc_m"], [f"{pfx}_probs"], [_pb_attr_int("axis", -1)]),
            _pb_node("MatMul", f"{pfx}_mm_av", [f"{pfx}_probs", f"{pfx}_vt"], [f"{pfx}_avt"]),
            _pb_node("Transpose", f"{pfx}_trav", [f"{pfx}_avt"], [f"{pfx}_avh"], [_pb_attr_ints("perm", [0, 1, 3, 2])]),
            _pb_node("Reshape", f"{pfx}_rav", [f"{pfx}_avh", "sh_3d"], [f"{pfx}_av3"]),
        ])
        emit_conv_pointwise(f"{pfx}_oproj", f"{pfx}_av3", f"{pfx}_sa_out", ow, None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        nodes.append(_pb_node("Add", f"{pfx}_res2", [f"{pfx}_x1", f"{pfx}_sa_out"], [f"{pfx}_x2"]))

        # 3. Conformer Conv Module: LN -> PW1 -> GLU -> conv_mask -> DW(k=9) -> BatchNormalization -> SiLU -> PW2
        _emit_prescaled_layernorm_3d(
            f"{pfx}_nc",
            f"{pfx}_x2",
            f"{pfx}_c_in",
            store.get_f32(f"{lp}.norm_conv.weight"),
            store.get_f32(f"{lp}.norm_conv.bias"),
            d,
            use_prescale,
            inits,
            nodes,
        )
        cpw1 = store.get_f32(f"{lp}.conv.pointwise_conv1.weight")
        cdw = store.get_f32(f"{lp}.conv.depthwise_conv.weight")
        bn_w = store.get_f32(f"{lp}.conv.norm.weight")
        bn_b = store.get_f32(f"{lp}.conv.norm.bias")
        bn_m = store.get_f32(f"{lp}.conv.norm.running_mean")
        bn_v = store.get_f32(f"{lp}.conv.norm.running_var")
        cpw2 = store.get_f32(f"{lp}.conv.pointwise_conv2.weight")
        _require_shape(cpw1, (2 * d, d, 1), f"{lp}.conv.pointwise_conv1.weight")
        _require_shape(cdw, (d, 1, k_conv), f"{lp}.conv.depthwise_conv.weight")
        _require_shape(bn_w, (d,), f"{lp}.conv.norm.weight")
        _require_shape(bn_b, (d,), f"{lp}.conv.norm.bias")
        _require_shape(bn_m, (d,), f"{lp}.conv.norm.running_mean")
        _require_shape(bn_v, (d,), f"{lp}.conv.norm.running_var")
        _require_shape(cpw2, (d, d, 1), f"{lp}.conv.pointwise_conv2.weight")

        emit_conv_pointwise(f"{pfx}_cpw1", f"{pfx}_c_in", f"{pfx}_cpw1_o", cpw1[:, :, 0], None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        inits.extend([
            (f"{pfx}_cdw_w", canonicalize_fp16(cdw, f"{pfx}_cdw_w")),
            (f"{pfx}_bn_s", canonicalize_fp16(bn_w, f"{pfx}_bn_s")),
            (f"{pfx}_bn_b", canonicalize_fp16(bn_b, f"{pfx}_bn_b")),
            (f"{pfx}_bn_m", canonicalize_fp16(bn_m, f"{pfx}_bn_m")),
            (f"{pfx}_bn_v", canonicalize_fp16(bn_v, f"{pfx}_bn_v")),
        ])
        nodes.extend([
            _pb_node("Split", f"{pfx}_glu_sp", [f"{pfx}_cpw1_o"], [f"{pfx}_glu_a", f"{pfx}_glu_b"], [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 2)]),
            _pb_node("Sigmoid", f"{pfx}_glu_sig", [f"{pfx}_glu_b"], [f"{pfx}_glu_bs"]),
            _pb_node("Mul", f"{pfx}_glu_mul", [f"{pfx}_glu_a", f"{pfx}_glu_bs"], [f"{pfx}_glu_raw"]),
            _pb_node("Mul", f"{pfx}_glu_msk", [f"{pfx}_glu_raw", "conv_mask"], [f"{pfx}_glu"]),
            _pb_node(
                "Conv", f"{pfx}_cdw", [f"{pfx}_glu", f"{pfx}_cdw_w"], [f"{pfx}_dw_o"],
                [
                    _pb_attr_ints("kernel_shape", [k_conv]),
                    _pb_attr_ints("strides", [1]),
                    _pb_attr_ints("pads", [pad_conv, pad_conv]),
                    _pb_attr_int("group", d),
                ],
            ),
            _pb_node(
                "BatchNormalization", f"{pfx}_bn", [f"{pfx}_dw_o", f"{pfx}_bn_s", f"{pfx}_bn_b", f"{pfx}_bn_m", f"{pfx}_bn_v"], [f"{pfx}_bn_o"],
                [_pb_attr_float("epsilon", DEFAULT_BN_EPS)],
            ),
        ])
        _emit_silu(f"{pfx}_c_act", f"{pfx}_bn_o", f"{pfx}_c_silu", nodes)
        emit_conv_pointwise(f"{pfx}_cpw2", f"{pfx}_c_silu", f"{pfx}_c_out", cpw2[:, :, 0], None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        nodes.append(_pb_node("Add", f"{pfx}_res3", [f"{pfx}_x2", f"{pfx}_c_out"], [f"{pfx}_x3"]))

        # 4. Macaron FFN 2: x = x + 0.5 * ff2(ln(x))  (0.5 folded into linear2)
        _emit_prescaled_layernorm_3d(
            f"{pfx}_nff2",
            f"{pfx}_x3",
            f"{pfx}_ff2_in",
            store.get_f32(f"{lp}.norm_feed_forward2.weight"),
            store.get_f32(f"{lp}.norm_feed_forward2.bias"),
            d,
            use_prescale,
            inits,
            nodes,
        )
        ff2_w1 = store.get_f32(f"{lp}.feed_forward2.linear1.weight")
        ff2_w2 = store.get_f32(f"{lp}.feed_forward2.linear2.weight")
        _require_shape(ff2_w1, (f_dim, d), f"{lp}.feed_forward2.linear1.weight")
        _require_shape(ff2_w2, (d, f_dim), f"{lp}.feed_forward2.linear2.weight")
        emit_conv_pointwise(f"{pfx}_ff2_l1", f"{pfx}_ff2_in", f"{pfx}_ff2_h1", ff2_w1, None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        _emit_silu(f"{pfx}_ff2_act", f"{pfx}_ff2_h1", f"{pfx}_ff2_a1", nodes)
        emit_conv_pointwise(f"{pfx}_ff2_l2", f"{pfx}_ff2_a1", f"{pfx}_ff2_out", 0.5 * ff2_w2, None, quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        nodes.append(_pb_node("Add", f"{pfx}_res4", [f"{pfx}_x3", f"{pfx}_ff2_out"], [f"{pfx}_x4"]))

        # 5. Final layer norm_out
        is_last_in_chunk = offset == layer_count - 1
        out_name = "y" if (is_last_in_chunk and not include_joint_enc) else f"{pfx}_out"
        _emit_prescaled_layernorm_3d(
            f"{pfx}_nout",
            f"{pfx}_x4",
            out_name,
            store.get_f32(f"{lp}.norm_out.weight"),
            store.get_f32(f"{lp}.norm_out.bias"),
            d,
            use_prescale,
            inits,
            nodes,
        )
        cur = out_name

    out_dim = d
    if include_joint_enc:
        ep_w = store.get_f32("encoder_projector.weight")
        ep_b = store.get_f32("encoder_projector.bias")
        _require_shape(ep_w, (cfg.joint_hidden, d), "encoder_projector.weight")
        _require_shape(ep_b, (cfg.joint_hidden,), "encoder_projector.bias")
        emit_conv_pointwise("joint_enc", cur, "y", ep_w, ep_b, joint_quant, inits, extra, nodes, is_1d=True, int4_clip=int4_clip)
        out_dim = cfg.joint_hidden

    return _pb_model(
        graph_name,
        [("x", [1, d, t_enc]), ("enc_mask", [1, 1, 1, t_enc]), ("conv_mask", [1, 1, t_enc])],
        [("y", [1, out_dim, t_enc])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def build_pred_step_onnx(
    cfg: ParakeetConfig,
    store: ParakeetWeightStore,
    *,
    quant: str = "fp16",
    joint_quant: str = "fp16",
    int4_clip: str = "max",
) -> bytes:
    """Build 2-layer LSTM prediction step + `joint.pred` (`5` runtime inputs -> `5` outputs)."""
    if cfg.pred_layers != 2:
        raise ValueError(f"Only 2-layer LSTM prediction network is supported, got {cfg.pred_layers}")
    h = cfg.pred_hidden
    jh = cfg.joint_hidden
    inits: List[Tuple[str, np.ndarray]] = []
    extra: List[bytes] = []
    nodes: List[bytes] = []

    cur_in = "x_t"
    for li in range(cfg.pred_layers):
        w_ih = store.get_f32(f"decoder.lstm.weight_ih_l{li}")
        w_hh = store.get_f32(f"decoder.lstm.weight_hh_l{li}")
        b_ih = store.get_f32(f"decoder.lstm.bias_ih_l{li}")
        b_hh = store.get_f32(f"decoder.lstm.bias_hh_l{li}")
        _require_shape(w_ih, (4 * h, h), f"decoder.lstm.weight_ih_l{li}")
        _require_shape(w_hh, (4 * h, h), f"decoder.lstm.weight_hh_l{li}")
        _require_shape(b_ih, (4 * h,), f"decoder.lstm.bias_ih_l{li}")
        _require_shape(b_hh, (4 * h,), f"decoder.lstm.bias_hh_l{li}")
        b_tot = b_ih + b_hh

        p = f"l{li}"
        h_in, c_in = f"h{li}", f"c{li}"
        h_out, c_out = f"h{li}_out", f"c{li}_out"

        emit_conv_pointwise(f"{p}_ih", cur_in, f"{p}_gi", w_ih, b_tot, quant, inits, extra, nodes, is_1d=False, int4_clip=int4_clip)
        emit_conv_pointwise(f"{p}_hh", h_in, f"{p}_gh", w_hh, None, quant, inits, extra, nodes, is_1d=False, int4_clip=int4_clip)
        nodes.extend([
            _pb_node("Add", f"{p}_gadd", [f"{p}_gi", f"{p}_gh"], [f"{p}_gates"]),
            _pb_node(
                "Split", f"{p}_sp", [f"{p}_gates"],
                [f"{p}_i_pre", f"{p}_f_pre", f"{p}_g_pre", f"{p}_o_pre"],
                [_pb_attr_int("axis", 1), _pb_attr_int("num_outputs", 4)],
            ),
            _pb_node("Sigmoid", f"{p}_si", [f"{p}_i_pre"], [f"{p}_i"]),
            _pb_node("Sigmoid", f"{p}_sf", [f"{p}_f_pre"], [f"{p}_f"]),
            _pb_node("Tanh", f"{p}_tg", [f"{p}_g_pre"], [f"{p}_g"]),
            _pb_node("Sigmoid", f"{p}_so", [f"{p}_o_pre"], [f"{p}_o"]),
            _pb_node("Mul", f"{p}_fc", [f"{p}_f", c_in], [f"{p}_fc_v"]),
            _pb_node("Mul", f"{p}_ig", [f"{p}_i", f"{p}_g"], [f"{p}_ig_v"]),
            _pb_node("Add", f"{p}_cnew", [f"{p}_fc_v", f"{p}_ig_v"], [c_out]),
            _pb_node("Tanh", f"{p}_tc", [c_out], [f"{p}_tc_v"]),
            _pb_node("Mul", f"{p}_hnew", [f"{p}_o", f"{p}_tc_v"], [h_out]),
        ])
        cur_in = h_out

    dp_w = store.get_f32("decoder.decoder_projector.weight")
    dp_b = store.get_f32("decoder.decoder_projector.bias")
    _require_shape(dp_w, (jh, h), "decoder.decoder_projector.weight")
    _require_shape(dp_b, (jh,), "decoder.decoder_projector.bias")
    emit_conv_pointwise("joint_pred", cur_in, "pred_u", dp_w, dp_b, joint_quant, inits, extra, nodes, is_1d=False, int4_clip=int4_clip)

    sh_h = [1, h, 1, 1]
    sh_j = [1, jh, 1, 1]
    return _pb_model(
        "parakeet_pred_step",
        [("x_t", sh_h), ("h0", sh_h), ("c0", sh_h), ("h1", sh_h), ("c1", sh_h)],
        [("pred_u", sh_j), ("h0_out", sh_h), ("c0_out", sh_h), ("h1_out", sh_h), ("c1_out", sh_h)],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


def build_joint_step_onnx(
    cfg: ParakeetConfig,
    store: ParakeetWeightStore,
    *,
    quant: str = "fp16",
    int4_clip: str = "max",
) -> bytes:
    """Build TDT joint step: `ReLU(enc_t + pred_u) -> Linear(joint_hidden -> vocab+1+D)`."""
    jh = cfg.joint_hidden
    out_dim = cfg.vocab_size + 1 + len(cfg.durations)
    jw = store.get_f32("joint.head.weight")
    jb = store.get_f32("joint.head.bias")
    _require_shape(jw, (out_dim, jh), "joint.head.weight")
    _require_shape(jb, (out_dim,), "joint.head.bias")

    inits: List[Tuple[str, np.ndarray]] = []
    extra: List[bytes] = []
    nodes: List[bytes] = [
        _pb_node("Add", "j_add", ["enc_t", "pred_u"], ["j_sum"]),
        _pb_node("Relu", "j_relu", ["j_sum"], ["j_act"]),
    ]
    emit_conv_pointwise("joint_out", "j_act", "logits", jw, jb, quant, inits, extra, nodes, is_1d=False, int4_clip=int4_clip)

    sh_j = [1, jh, 1, 1]
    return _pb_model(
        "parakeet_joint_step",
        [("enc_t", sh_j), ("pred_u", sh_j)],
        [("logits", [1, out_dim, 1, 1])],
        nodes,
        initializers=inits,
        extra_initializers=extra,
        opset=21,
    )


# ============================================================================
# CLI Driver
# ============================================================================


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Offline verified ANE exporter for NVIDIA Parakeet-TDT ASR models."
    )
    ap.add_argument(
        "--model",
        default="nvidia/parakeet-tdt-0.6b-v3",
        help="HF repo ID, local HF directory, or local .nemo archive (default: nvidia/parakeet-tdt-0.6b-v3)",
    )
    ap.add_argument("--out", required=True, help="Output bundle directory")
    ap.add_argument("--target", choices=("h16", "h17"), default="h17", help="ANE target chip (default: h17)")
    ap.add_argument(
        "--quant",
        choices=QUANT_CHOICES,
        default="fp16",
        help="Weight format for pointwise projections (default: fp16; int8/int4/pal4/pal8 supported)",
    )
    ap.add_argument(
        "--encoder-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight format for encoder pointwise projections (default: inherits --quant)",
    )
    ap.add_argument(
        "--decoder-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight format for LSTM prediction network (default: inherits --quant)",
    )
    ap.add_argument(
        "--joint-quant",
        choices=QUANT_CHOICES,
        default=None,
        help="Weight format for joint projections and head (default: inherits --quant)",
    )
    ap.add_argument(
        "--int4-clip",
        choices=INT4_CLIP_CHOICES,
        default="mse",
        help="INT4 symmetric scale calibration mode (default: mse)",
    )
    ap.add_argument(
        "--t-mel",
        type=int,
        default=DEFAULT_T_MEL,
        help=f"Fixed mel frame bucket (multiple of 8; default: {DEFAULT_T_MEL} -> T_enc={DEFAULT_T_MEL // 8}, 12.8s)",
    )
    ap.add_argument(
        "--encoder-layers-per-chunk",
        type=int,
        default=1,
        help="FastConformer encoder layers per compiled chain chunk (default: 1)",
    )
    ap.add_argument(
        "--ln-prescale",
        type=float,
        default=DEFAULT_LN_PRESCALE,
        help=f"Exact scale-invariant LayerNorm pre-scale (default: {DEFAULT_LN_PRESCALE} = 2^-8; 1.0 disables)",
    )
    ap.add_argument(
        "--mask-value",
        type=float,
        default=DEFAULT_MASK_VALUE,
        help=f"Additive FP16 attention mask value written to manifest.json (default: {DEFAULT_MASK_VALUE})",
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

    if args.t_mel <= 0 or args.t_mel % 8 != 0:
        ap.error("--t-mel must be a positive multiple of 8")
    t_enc = args.t_mel // 8
    if t_enc < 2 or 2 * t_enc > ANE_MAX_DIM:
        ap.error(f"--t-mel={args.t_mel} produces unsupported t_enc={t_enc}")
    if args.encoder_layers_per_chunk <= 0:
        ap.error("--encoder-layers-per-chunk must be positive")
    ln_prescale_f16 = _cast_fp16_no_warn(args.ln_prescale)
    if ln_prescale_f16 is None or ln_prescale_f16 <= 0.0:
        ap.error("--ln-prescale must be a finite positive FP16-representable float")
    mask_value_f16 = _cast_fp16_no_warn(args.mask_value)
    if mask_value_f16 is None or mask_value_f16 >= 0.0:
        ap.error("--mask-value must be a finite negative FP16-representable float")
    if args.jobs <= 0:
        ap.error("--jobs must be positive")

    encoder_quant = args.encoder_quant or args.quant
    decoder_quant = args.decoder_quant or args.quant
    joint_quant = args.joint_quant or args.quant

    vane_bin = detect_vane_bin(args.vane)
    out_dir = Path(args.out).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    t_all = time.monotonic()
    tmp_cache: Optional[tempfile.TemporaryDirectory[str]] = None
    if args.cache_dir:
        cache_root = Path(args.cache_dir).resolve()
    else:
        tmp_cache = tempfile.TemporaryDirectory(prefix="vane_parakeet_hf_cache_")
        cache_root = Path(tmp_cache.name)

    store: Optional[ParakeetWeightStore] = None
    try:
        cfg, store = resolve_and_load_parakeet(args.model, cache_root)
        if cfg.num_mel_bins % 8 != 0:
            raise ValueError(f"num_mel_bins={cfg.num_mel_bins} must be a multiple of 8")

        print(
            f"[export] model={args.model} fmt={cfg.source_format} D={cfg.d_model} F={cfg.intermediate_size} "
            f"H={cfg.num_heads} dh={cfg.head_dim} L={cfg.encoder_layers} k_conv={cfg.conv_kernel_size} "
            f"predH={cfg.pred_hidden}x{cfg.pred_layers} jointH={cfg.joint_hidden} "
            f"V={cfg.vocab_size} (+1 blank + {len(cfg.durations)} durs) "
            f"t_mel={args.t_mel} t_enc={t_enc} quant={args.quant} "
            f"enc_q={encoder_quant} dec_q={decoder_quant} joint_q={joint_quant} ln_prescale={ln_prescale_f16}",
            flush=True,
        )

        # 1. Export embedding table ([vocab_size + 1, pred_hidden] FP16, blank row zeroed) + vocab.json
        embed_f32 = store.get_f32("decoder.embedding.weight")
        _require_shape(embed_f32, (cfg.vocab_size + 1, cfg.pred_hidden), "decoder.embedding.weight")
        embed_copy = np.array(embed_f32, dtype=np.float32, copy=True)
        embed_copy[cfg.blank_token_id, :] = 0.0
        embed_f16 = canonicalize_fp16(embed_copy, "decoder.embedding.weight")
        (out_dir / "embed.bin").write_bytes(embed_f16.tobytes(order="C"))

        (out_dir / "vocab.json").write_text(
            json.dumps(cfg.vocab, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )
        tok_rel: Optional[str] = None
        if cfg.tokenizer_json_path is not None and cfg.tokenizer_json_path.exists():
            shutil.copy2(cfg.tokenizer_json_path, out_dir / "tokenizer.json")
            tok_rel = "tokenizer.json"
        if cfg.processor_config_path is not None and cfg.processor_config_path.exists():
            shutil.copy2(cfg.processor_config_path, out_dir / "processor_config.json")
        print(
            f"[export] wrote embed.bin ({embed_f16.nbytes:,} B) + vocab.json ({len(cfg.vocab)} pieces)"
            + (" + tokenizer.json" if tok_rel else ""),
            flush=True,
        )

        # 2. Build ONNX graphs for all chains
        pos_emb = compute_rel_pos_encoding(t_enc, cfg.d_model)
        jobs: List[CompileJob] = []
        encoder_refs: List[dict] = []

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

        add_job("enc_stem", build_enc_stem_onnx(cfg, store, args.t_mel))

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
                    pos_emb,
                    ls,
                    lc,
                    t_enc,
                    include_joint_enc=is_last,
                    ln_prescale=ln_prescale_f16,
                    graph_name=f"parakeet_enc_chunk_{ci:02d}",
                    quant=encoder_quant,
                    joint_quant=joint_quant,
                    int4_clip=args.int4_clip,
                ),
            )
            ref_entry: dict = (
                {"elf": f"{rel}.elf", "meta": f"{rel}.meta.json"}
                if args.server_elf
                else {"chain": f"{rel}/chain.json"}
            )
            ref_entry.update({
                "layer_start": ls,
                "layer_count": lc,
                "includes_joint_enc": is_last,
                "input_shapes": {
                    "x": [1, cfg.d_model, t_enc],
                    "enc_mask": [1, 1, 1, t_enc],
                    "conv_mask": [1, 1, t_enc],
                },
                "output_shape": [1, cfg.joint_hidden if is_last else cfg.d_model, t_enc],
            })
            encoder_refs.append(ref_entry)

        add_job(
            "pred_step",
            build_pred_step_onnx(cfg, store, quant=decoder_quant, joint_quant=joint_quant, int4_clip=args.int4_clip),
        )
        add_job(
            "joint_step",
            build_joint_step_onnx(cfg, store, quant=joint_quant, int4_clip=args.int4_clip),
        )

        print(f"[export] built {len(jobs)} ONNX graphs; compiling with {args.jobs} workers...", flush=True)

        # 3. Compile & validate all stages in parallel (cancel remaining on first error)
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
        joint_out_dim = cfg.vocab_size + 1 + len(cfg.durations)
        enc_stem_ref: dict = (
            {"elf": "enc_stem.elf", "meta": "enc_stem.meta.json"}
            if args.server_elf
            else {"chain": "enc_stem/chain.json"}
        )
        enc_stem_ref.update({
            "input_shape": [1, 1, args.t_mel, cfg.num_mel_bins],
            "output_shape": [1, cfg.d_model, t_enc],
        })
        pred_step_ref: dict = (
            {"elf": "pred_step.elf", "meta": "pred_step.meta.json"}
            if args.server_elf
            else {"chain": "pred_step/chain.json"}
        )
        pred_step_ref.update({
            "input_names": ["x_t", "h0", "c0", "h1", "c1"],
            "output_names": ["pred_u", "h0_out", "c0_out", "h1_out", "c1_out"],
            "state_shape": [1, cfg.pred_hidden, 1, 1],
            "pred_shape": [1, cfg.joint_hidden, 1, 1],
        })
        joint_step_ref: dict = (
            {"elf": "joint_step.elf", "meta": "joint_step.meta.json"}
            if args.server_elf
            else {"chain": "joint_step/chain.json"}
        )
        joint_step_ref.update({
            "input_names": ["enc_t", "pred_u"],
            "input_shape": [1, cfg.joint_hidden, 1, 1],
            "output_shape": [1, joint_out_dim, 1, 1],
        })
        manifest: dict = {
            "version": 1,
            **({"format": "vaneserver"} if args.server_elf else {}),
            "model_type": "parakeet_tdt",
            "model_name": str(args.model),
            "source_format": cfg.source_format,
            "target": args.target,
            "dtype": "fp16",
            "quant": args.quant,
            "encoder_quant": encoder_quant,
            "decoder_quant": decoder_quant,
            "joint_quant": joint_quant,
            "d_model": cfg.d_model,
            "intermediate_size": cfg.intermediate_size,
            "num_heads": cfg.num_heads,
            "head_dim": cfg.head_dim,
            "encoder_layers": cfg.encoder_layers,
            "conv_kernel_size": cfg.conv_kernel_size,
            "subsampling_factor": cfg.subsampling_factor,
            "subsampling_conv_channels": cfg.subsampling_conv_channels,
            "pred_hidden": cfg.pred_hidden,
            "pred_layers": cfg.pred_layers,
            "joint_hidden": cfg.joint_hidden,
            "vocab_size": cfg.vocab_size,
            "blank_id": cfg.blank_token_id,
            "durations": cfg.durations,
            "joint_out_dim": joint_out_dim,
            "max_symbols": cfg.max_symbols_per_step,
            "t_mel": args.t_mel,
            "t_enc": t_enc,
            "mel": {
                "sample_rate": cfg.sample_rate,
                "num_mel_bins": cfg.num_mel_bins,
                "n_fft": cfg.n_fft,
                "win_length": cfg.win_length,
                "hop_length": cfg.hop_length,
                "preemphasis": cfg.preemphasis,
                "window": "hann_symmetric",
                "mel_scale": "slaney",
                "log_zero_guard": LOG_ZERO_GUARD,
                "normalize": "per_feature_ddof1",
                "norm_eps": NORM_EPS,
            },
            "ln_eps": DEFAULT_LN_EPS,
            "bn_eps": DEFAULT_BN_EPS,
            "ln_prescale": ln_prescale_f16,
            "mask_value": mask_value_f16,
            "embed_path": "embed.bin",
            "embed_shape": [cfg.vocab_size + 1, cfg.pred_hidden],
            "vocab_path": "vocab.json",
            "tokenizer_path": tok_rel,
            "enc_stem": enc_stem_ref,
            "encoder_chunks": encoder_refs,
            "pred_step": pred_step_ref,
            "joint_step": joint_step_ref,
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
        if store is not None:
            store.close()
        if tmp_cache is not None:
            tmp_cache.cleanup()


if __name__ == "__main__":
    sys.exit(main())
