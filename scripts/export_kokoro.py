#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Export pretrained Kokoro-82M-v1.0 (Apache-2.0) to modular opset-20 FP16 ONNX chains.

Downloads the official open-license pretrained Kokoro-82M TTS model
(`onnx-community/Kokoro-82M-v1.0-ONNX`, Apache-2.0) from HuggingFace Hub at a
pinned commit revision with fail-closed SHA-256 verification before loading, and
exports all ANE-eligible neural chains (57 chains at default `--t-aln 96`, 55 at
`--t-aln 48`; `69.78M` parameters, >99% of Kokoro's MACs) to static-bucket
opset-20 FP16 ONNX (`-0.0 -> +0.0` canonicalized) with ZERO random weights and
ZERO architectural changes:

  Front-end & Acoustic Backbone (7 chains, 50.11M params):
    - `albert_bert`:      12-layer weight-shared ALBERT + `bert_encoder` (`6.01M` params)
    - `text_encoder_cnn`: 3x Conv1d + LayerNorm + LeakyRelu (`3.94M` params)
    - `f0_blk0`, `f0_tail`, `n_blk0`, `n_tail`:
                          `F0.{0..2}` + `N.{0..2}` + `F0_proj`/`N_proj` `AdaINResBlk1d` (`6.57M` params)
    - `decoder_core`:     `F0_conv` + `N_conv` + `asr_res` + `encode` + `decode.{0..3}` (`33.59M` params)

  Flagship ISTFTNet Vocoder (`generator`, 50 chains at `--t-aln 96` / 48 at `--t-aln 48`, 19.67M params, ~88% of MACs):
    - Stage 0 (`T_u0 = 10 * T_aln`):
      `gen_up0_ups` (`ups.0` `512->256, k=20, s=10, p=5`), `gen_up0_nconv` (`noise_convs.0` `k=12, s=6`),
      `nr0_*` (`noise_res.0`), `gen_up0_add`, `rb{0,1,2}_*` (`resblocks.{0..2}`), `gen_up0_avg`
    - Stage 1 (`T_har = 60 * T_aln + 1`):
      `gen_up1_ups` (`ups.1` `256->128, k=12, s=6, p=3` + `reflection_pad` `Pad(reflect, [1,0])`),
      `gen_up1_nconv` (`noise_convs.1`), `nr1_*` (`noise_res.1`), `gen_up1_add`,
      `rb{3,4,5}_*` (`resblocks.{3..5}`), `gen_post` (`conv_post` `128->22, k=7`)

Each `AdaINResBlock1` is split cleanly at its natural PyTorch sub-layer boundaries
(separating the dilated `d=3` and `d=5` convolutions from the `AdaIN+Snake1d`
sub-blocks) so every `AdaIN` `ReduceMean` stays L2-resident inside a `< 256`-task
stage and never triggers the Linux kernel `ane_hx_dma_tile` conservative bound
check on standalone 1-task spatial reductions (`2*W + (C-1)*64 > alloc_size`).

Static bucket geometry:
  - `T_tok`: token bucket length (default `64`, with additive attention mask)
  - `T_aln`: aligned frame bucket length (default `96` = `1.20s` at 24 kHz; must be
    divisible by `48` so `T_dur = T_aln // 2`, `T_u0 = 10 * T_aln`, and
    `T_u1 = 60 * T_aln` are multiples of `32 * 3 * 5 = 480`)
  - Stage 1 operates on `T_har = 60 * T_aln + 1` frames after `reflection_pad(1, 0)`;
    Stage 1 dilated 1D `Conv` ops (`d in {3, 5}`) are emitted directly on `T_har`
    since Vane's C-as-W dilated 1D lowering handles `win % d != 0` natively.

Example:
  python3 scripts/export_kokoro.py \\
    --out-dir /tmp/m19_kokoro/onnx \\
    --dump-inputs-dir /tmp/m19_kokoro/inputs \\
    --t-tok 64 --t-aln 96
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import TYPE_CHECKING, Dict, List, Optional, Sequence, Tuple

if TYPE_CHECKING:
    import numpy as np
    import onnx

DEFAULT_REPO_ID = "onnx-community/Kokoro-82M-v1.0-ONNX"
DEFAULT_REVISION = "1939ad2a8e416c0acfeecc08a694d14ef25f2231"
DEFAULT_MODEL_FILENAME = "onnx/model.onnx"
DEFAULT_VOICE_FILENAME = "voices/af_heart.bin"
DEFAULT_TOKENIZER_FILENAME = "tokenizer.json"

EXPECTED_MODEL_SHA256 = "8fbea51ea711f2af382e88c833d9e288c6dc82ce5e98421ea61c058ce21a34cb"
EXPECTED_VOICE_SHA256 = "d583ccff3cdca2f7fae535cb998ac07e9fcb90f09737b9a41fa2734ec44a8f0b"
EXPECTED_TOKENIZER_SHA256 = "77a02c8e164413299b4b4c403b14f8e0e1c1b727db4d46a09d6327b861060a34"

# Default real English utterance ("Hi there.") whose exact Kokoro-82M FP32
# duration at speed=1.25 with voice af_heart is T_dur=48 / T_aln=96 (1.20s, 28,800 samples).
DEFAULT_TEXT = "Hi there."
DEFAULT_PHONEMES = "hˈaɪ ðˈɛɹ."
DEFAULT_SPEED = 1.25

DMA_LINE_BYTES = 64
SAMPLE_RATE = 24000
SAMPLES_PER_ALN_FRAME = 300  # 10 (ups.0) * 6 (ups.1) * 5 (iSTFT hop)

FRONTEND_CHAIN_NAMES: Tuple[str, ...] = (
    "albert_bert",
    "text_encoder_cnn",
    "f0_blk0",
    "f0_tail",
    "n_blk0",
    "n_tail",
    "decoder_core",
)


def verify_sha256(path: Path, expected_sha256: Optional[str]) -> str:
    """Compute file SHA-256 and fail closed if `expected_sha256` does not match."""
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    actual = h.hexdigest()
    if expected_sha256 is not None and actual != expected_sha256.lower():
        raise ValueError(
            f"SHA-256 mismatch for {path}: got {actual}, expected {expected_sha256.lower()}"
        )
    return actual


def _align_up(n: int, align: int = DMA_LINE_BYTES) -> int:
    return ((n + align - 1) // align) * align


def _logical_to_chw(shape: Sequence[int]) -> Tuple[int, int, int]:
    sh = list(shape)
    if len(sh) == 4:
        if sh[0] != 1:
            raise ValueError(f"Expected batch N=1 for 4D tensor, got {sh}")
        return sh[1], sh[2], sh[3]
    if len(sh) == 3:
        return sh[0] * sh[1], 1, sh[2]
    if len(sh) == 2:
        if sh[0] == 1:
            return sh[1], 1, 1
        return sh[0], 1, sh[1]
    if len(sh) == 1:
        return 1, 1, sh[0]
    raise ValueError(f"Unsupported tensor rank for ANE surface packing: {sh}")


def canonicalize_fp16(arr: "np.ndarray", name: str = "tensor") -> "np.ndarray":
    """Convert array to finite little-endian FP16 with -0.0 canonicalized to +0.0."""
    import numpy as np

    arr_np = np.asarray(arr)
    if not np.all(np.isfinite(arr_np)):
        raise ValueError(f"Tensor '{name}' contains non-finite values")
    with np.errstate(over="ignore"):
        arr16 = np.ascontiguousarray(arr_np, dtype="<f2")
    if not np.all(np.isfinite(arr16)):
        raise ValueError(f"Tensor '{name}' overflows finite FP16")
    u = arr16.view(np.uint16).copy()
    u = np.where(u == 0x8000, np.uint16(0x0000), u)
    return u.view("<f2").reshape(arr16.shape)


def pack_surface(arr: "np.ndarray", name: str = "input") -> bytes:
    """Pack a 1D/2D/3D/4D FP16 tensor into canonical 64B row-aligned ANE surface bytes."""
    arr16 = canonicalize_fp16(arr, name)
    c, h, w = _logical_to_chw(arr16.shape)
    row_stride = _align_up(2 * w)
    plane_stride = h * row_stride
    buf = bytearray(c * plane_stride)
    flat = arr16.reshape(c, h, w)
    for ch in range(c):
        for r in range(h):
            off = ch * plane_stride + r * row_stride
            buf[off : off + 2 * w] = flat[ch, r].tobytes()
    return bytes(buf)


def unpack_surface(raw: bytes, shape: Sequence[int]) -> "np.ndarray":
    """Unpack 64B row-aligned ANE surface bytes into a little-endian FP16 array of `shape`."""
    import numpy as np

    c, h, w = _logical_to_chw(shape)
    row_stride = _align_up(2 * w)
    plane_stride = h * row_stride
    expected = c * plane_stride
    if len(raw) != expected:
        raise ValueError(f"Surface size {len(raw)} != expected {expected} for shape {list(shape)}")
    out = np.empty((c, h, w), dtype="<f2")
    for ch in range(c):
        for r in range(h):
            off = ch * plane_stride + r * row_stride
            out[ch, r] = np.frombuffer(raw[off : off + 2 * w], dtype="<f2")
    return out.reshape(shape)


def kokoro_istft(
    conv_post: "np.ndarray",
    inverse_basis: "np.ndarray",
    window_sum: "np.ndarray",
) -> "np.ndarray":
    """Exact 20-point Hann overlap-add iSTFT matching Kokoro-82M's ONNX graph."""
    import numpy as np

    cp = np.asarray(conv_post, dtype=np.float32)
    if cp.ndim != 3 or cp.shape[0] != 1 or cp.shape[1] != 22:
        raise ValueError(f"Expected conv_post [1, 22, T_har], got {cp.shape}")
    t_har = cp.shape[2]
    spec = np.exp(cp[0, :11, :])          # [11, T_har]
    phase = np.sin(cp[0, 11:, :])         # [11, T_har]
    re = spec * np.cos(phase)             # [11, T_har]
    im = spec * np.sin(phase)             # [11, T_har]
    ri = np.concatenate([re, im], axis=0) # [22, T_har]

    basis = np.asarray(inverse_basis, dtype=np.float32)[:, 0, :]  # [22, 20]
    frames = basis.T @ ri                                         # [20, T_har]
    hop = 5
    n_fft = 20
    full_len = (t_har - 1) * hop + n_fft
    y = np.zeros(full_len, dtype=np.float32)
    for k in range(n_fft):
        y[k : k + t_har * hop : hop] += frames[k]

    wsum = np.asarray(window_sum, dtype=np.float32).ravel()
    nz = np.where(wsum[:full_len] > 1.1754944e-38)[0]
    y[nz] /= wsum[nz]
    y *= 4.0
    pad = n_fft // 2  # 10 samples stripped from each side
    return y[pad:-pad][None, :].astype(np.float32)


def tensor_metrics(a: "np.ndarray", b: "np.ndarray") -> Dict[str, float]:
    """Compute cosine similarity, RMSE, max_abs, and SNR (dB) between two tensors."""
    import numpy as np

    af = np.asarray(a, dtype=np.float64).ravel()
    bf = np.asarray(b, dtype=np.float64).ravel()
    diff = af - bf
    abs_diff = np.abs(diff)
    na = float(np.linalg.norm(af))
    nb = float(np.linalg.norm(bf))
    cos = float(np.dot(af, bf) / (na * nb + 1e-18))
    rmse = float(np.sqrt(np.mean(diff * diff)))
    max_abs = float(np.max(abs_diff))
    sig_pow = float(np.mean(bf * bf))
    err_pow = float(np.mean(diff * diff))
    snr_db = float(10.0 * np.log10((sig_pow + 1e-18) / (err_pow + 1e-18)))
    return {
        "cos": cos,
        "rmse": rmse,
        "max_abs": max_abs,
        "snr_db": snr_db,
    }


def _add_adain_resblock_specs(
    out: Dict[str, dict],
    short_prefix: str,
    onnx_blk: str,
    in_tensor: str,
    channels: int,
    width: int,
    *,
    split_step0: bool,
) -> None:
    """Register clean sub-layer chain specs for one Kokoro `AdaINResBlock1`."""
    sh = [1, channels, width]
    s_in = ("/decoder/Slice_output_0", [1, 128])
    p = f"/decoder/decoder/generator/{onnx_blk}"

    if split_step0:
        # For Stage 1 k=11 (W=5761), split convs1.0 and convs2.0 so each stage stays < 256 tasks.
        out[f"{short_prefix}_p0a"] = {
            "inputs": [(in_tensor, sh), s_in],
            "outputs": [(f"{p}/convs1.0/Conv_output_0", sh)],
            "fold_albert_sqrt": False,
        }
        out[f"{short_prefix}_p0b"] = {
            "inputs": [(f"{p}/convs1.0/Conv_output_0", sh), (in_tensor, sh), s_in],
            "outputs": [(f"{p}/Add_2_output_0", sh), (f"{p}/Add_3_output_0", sh)],
            "fold_albert_sqrt": False,
        }
    else:
        out[f"{short_prefix}_p0"] = {
            "inputs": [(in_tensor, sh), s_in],
            "outputs": [(f"{p}/Add_2_output_0", sh), (f"{p}/Add_3_output_0", sh)],
            "fold_albert_sqrt": False,
        }

    out[f"{short_prefix}_d3"] = {
        "inputs": [(f"{p}/Add_3_output_0", sh)],
        "outputs": [(f"{p}/convs1.1/Conv_output_0", sh)],
        "fold_albert_sqrt": False,
    }
    out[f"{short_prefix}_p1"] = {
        "inputs": [(f"{p}/convs1.1/Conv_output_0", sh), (f"{p}/Add_2_output_0", sh), s_in],
        "outputs": [(f"{p}/Add_5_output_0", sh), (f"{p}/Add_6_output_0", sh)],
        "fold_albert_sqrt": False,
    }
    out[f"{short_prefix}_d5"] = {
        "inputs": [(f"{p}/Add_6_output_0", sh)],
        "outputs": [(f"{p}/convs1.2/Conv_output_0", sh)],
        "fold_albert_sqrt": False,
    }
    out[f"{short_prefix}_p2"] = {
        "inputs": [(f"{p}/convs1.2/Conv_output_0", sh), (f"{p}/Add_5_output_0", sh), s_in],
        "outputs": [(f"{p}/Add_8_output_0", sh)],
        "fold_albert_sqrt": False,
    }


def chain_specs(t_tok: int, t_aln: int) -> Dict[str, dict]:
    """Return exact boundary tensor specifications for Kokoro-82M chains (57 at --t-aln 96, 55 at --t-aln 48)."""
    if t_tok < 2 or t_tok > 512:
        raise ValueError(f"--t-tok must be in [2, 512], got {t_tok}")
    if t_aln < 48 or t_aln % 48 != 0:
        raise ValueError(
            f"--t-aln must be a positive multiple of 48 (so T_u0=10*T_aln and T_u1=60*T_aln "
            f"are divisible by 32*3*5=480), got {t_aln}"
        )
    t_dur = t_aln // 2
    t_u0 = 10 * t_aln
    t_har = 60 * t_aln + 1
    split_k11_s1 = t_har > 3000

    specs: Dict[str, dict] = {
        "albert_bert": {
            "inputs": [
                ("/encoder/bert/embeddings/LayerNorm/LayerNormalization_output_0", [1, t_tok, 128]),
                ("/encoder/bert/Where_2_output_0", [1, 1, 1, t_tok]),
            ],
            "outputs": [
                ("/encoder/bert_encoder/Add_output_0", [1, t_tok, 512]),
            ],
            "fold_albert_sqrt": True,
        },
        "text_encoder_cnn": {
            "inputs": [
                ("/encoder/text_encoder/embedding/Gather_output_0", [1, t_tok, 512]),
            ],
            "outputs": [
                ("/encoder/text_encoder/cnn.2/cnn.0.2/LeakyRelu_output_0", [1, 512, t_tok]),
            ],
            "fold_albert_sqrt": False,
        },
        "f0_blk0": {
            "inputs": [
                ("/encoder/Transpose_2_output_0", [1, 512, t_dur]),
                ("/encoder/Slice_output_0", [1, 128]),
            ],
            "outputs": [
                ("/encoder/F0.0/Div_2_output_0", [1, 512, t_dur]),
            ],
            "fold_albert_sqrt": False,
        },
        "f0_tail": {
            "inputs": [
                ("/encoder/F0.0/Div_2_output_0", [1, 512, t_dur]),
                ("/encoder/Slice_output_0", [1, 128]),
            ],
            "outputs": [
                ("/encoder/Reshape_output_0", [1, t_aln]),
            ],
            "fold_albert_sqrt": False,
        },
        "n_blk0": {
            "inputs": [
                ("/encoder/Transpose_2_output_0", [1, 512, t_dur]),
                ("/encoder/Slice_output_0", [1, 128]),
            ],
            "outputs": [
                ("/encoder/N.0/Div_2_output_0", [1, 512, t_dur]),
            ],
            "fold_albert_sqrt": False,
        },
        "n_tail": {
            "inputs": [
                ("/encoder/N.0/Div_2_output_0", [1, 512, t_dur]),
                ("/encoder/Slice_output_0", [1, 128]),
            ],
            "outputs": [
                ("/encoder/Reshape_1_output_0", [1, t_aln]),
            ],
            "fold_albert_sqrt": False,
        },
        "decoder_core": {
            "inputs": [
                ("/encoder/MatMul_1_output_0", [1, 512, t_dur]),
                ("/encoder/Reshape_output_0", [1, t_aln]),
                ("/encoder/Reshape_1_output_0", [1, t_aln]),
                ("/decoder/Slice_output_0", [1, 128]),
            ],
            "outputs": [
                ("/decoder/decoder/decode.3/Div_4_output_0", [1, 512, t_aln]),
            ],
            "fold_albert_sqrt": False,
        },
        # ---- Stage 0 ISTFTNet vocoder (T_u0 = 10 * T_aln) ----
        "gen_up0_ups": {
            "inputs": [
                ("/decoder/decoder/decode.3/Div_4_output_0", [1, 512, t_aln]),
            ],
            "outputs": [
                ("/decoder/decoder/generator/ups.0/ConvTranspose_output_0", [1, 256, t_u0]),
            ],
            "fold_albert_sqrt": False,
        },
        "gen_up0_nconv": {
            "inputs": [
                ("/decoder/decoder/generator/Concat_3_output_0", [1, 22, t_har]),
            ],
            "outputs": [
                ("/decoder/decoder/generator/noise_convs.0/Conv_output_0", [1, 256, t_u0]),
            ],
            "fold_albert_sqrt": False,
        },
    }

    _add_adain_resblock_specs(
        specs,
        "gen_nr0",
        "noise_res.0",
        "/decoder/decoder/generator/noise_convs.0/Conv_output_0",
        256,
        t_u0,
        split_step0=False,
    )
    specs["gen_up0_add"] = {
        "inputs": [
            ("/decoder/decoder/generator/ups.0/ConvTranspose_output_0", [1, 256, t_u0]),
            ("/decoder/decoder/generator/noise_res.0/Add_8_output_0", [1, 256, t_u0]),
        ],
        "outputs": [
            ("/decoder/decoder/generator/Add_2_output_0", [1, 256, t_u0]),
        ],
        "fold_albert_sqrt": False,
    }
    for rb_i in (0, 1, 2):
        _add_adain_resblock_specs(
            specs,
            f"gen_rb{rb_i}",
            f"resblocks.{rb_i}",
            "/decoder/decoder/generator/Add_2_output_0",
            256,
            t_u0,
            split_step0=False,
        )
    specs["gen_up0_avg"] = {
        "inputs": [
            ("/decoder/decoder/generator/resblocks.0/Add_8_output_0", [1, 256, t_u0]),
            ("/decoder/decoder/generator/resblocks.1/Add_8_output_0", [1, 256, t_u0]),
            ("/decoder/decoder/generator/resblocks.2/Add_8_output_0", [1, 256, t_u0]),
        ],
        "outputs": [
            ("/decoder/decoder/generator/Div_2_output_0", [1, 256, t_u0]),
        ],
        "fold_albert_sqrt": False,
    }

    # ---- Stage 1 ISTFTNet vocoder (T_har = 60 * T_aln + 1) ----
    specs["gen_up1_ups"] = {
        "inputs": [
            ("/decoder/decoder/generator/Div_2_output_0", [1, 256, t_u0]),
        ],
        "outputs": [
            ("/decoder/decoder/generator/reflection_pad/Pad_output_0", [1, 128, t_har]),
        ],
        "fold_albert_sqrt": False,
    }
    specs["gen_up1_nconv"] = {
        "inputs": [
            ("/decoder/decoder/generator/Concat_3_output_0", [1, 22, t_har]),
        ],
        "outputs": [
            ("/decoder/decoder/generator/noise_convs.1/Conv_output_0", [1, 128, t_har]),
        ],
        "fold_albert_sqrt": False,
    }
    _add_adain_resblock_specs(
        specs,
        "gen_nr1",
        "noise_res.1",
        "/decoder/decoder/generator/noise_convs.1/Conv_output_0",
        128,
        t_har,
        split_step0=split_k11_s1,
    )
    specs["gen_up1_add"] = {
        "inputs": [
            ("/decoder/decoder/generator/reflection_pad/Pad_output_0", [1, 128, t_har]),
            ("/decoder/decoder/generator/noise_res.1/Add_8_output_0", [1, 128, t_har]),
        ],
        "outputs": [
            ("/decoder/decoder/generator/Add_5_output_0", [1, 128, t_har]),
        ],
        "fold_albert_sqrt": False,
    }
    for rb_i in (3, 4, 5):
        _add_adain_resblock_specs(
            specs,
            f"gen_rb{rb_i}",
            f"resblocks.{rb_i}",
            "/decoder/decoder/generator/Add_5_output_0",
            128,
            t_har,
            split_step0=(split_k11_s1 and rb_i == 5),
        )
    specs["gen_post"] = {
        "inputs": [
            ("/decoder/decoder/generator/resblocks.3/Add_8_output_0", [1, 128, t_har]),
            ("/decoder/decoder/generator/resblocks.4/Add_8_output_0", [1, 128, t_har]),
            ("/decoder/decoder/generator/resblocks.5/Add_8_output_0", [1, 128, t_har]),
        ],
        "outputs": [
            ("/decoder/decoder/generator/conv_post/Conv_output_0", [1, 22, t_har]),
        ],
        "fold_albert_sqrt": False,
    }
    return specs


def _consumer_local_topo(
    nodes: Sequence["onnx.NodeProto"],
    output_names: Sequence[str],
) -> List["onnx.NodeProto"]:
    """Reorder DAG nodes in consumer-local topological order (heavier backbone first,
    lightweight style-Gemm subtrees immediately before their consumer)."""
    prod = {o: n for n in nodes for o in n.output}
    memo_sz: Dict[str, int] = {}

    def _sz(t: str) -> int:
        if t not in prod:
            return 0
        if t in memo_sz:
            return memo_sz[t]
        n = prod[t]
        s = 1 + sum(_sz(i) for i in n.input)
        for o in n.output:
            memo_sz[o] = s
        return s

    visited = set()
    ordered: List["onnx.NodeProto"] = []

    def _dfs(t: str) -> None:
        if t not in prod or t in visited:
            return
        n = prod[t]
        visited.add(t)
        for o in n.output:
            visited.add(o)
        for inp in sorted(n.input, key=lambda x: -_sz(x)):
            _dfs(inp)
        ordered.append(n)

    for out_name in output_names:
        _dfs(out_name)
    return ordered


def _to_exact_int(x: object) -> Optional[int]:
    """Convert an exact integer value (rejecting None, bool, non-finite, or fractional values)."""
    import numpy as np

    if x is None or isinstance(x, (bool, np.bool_)):
        return None
    if isinstance(x, (int, np.integer)):
        return int(x)
    if isinstance(x, (float, np.floating)):
        xf = float(x)
        if not math.isfinite(xf) or not xf.is_integer():
            return None
        return int(xf)
    return None


def _to_numeric_float_array(arr: "np.ndarray") -> Optional["np.ndarray"]:
    """Convert an array to finite float64, returning None if any element is None, bool, or non-numeric."""
    import numpy as np

    flat = arr.reshape(-1).tolist()
    vals: List[float] = []
    for elem in flat:
        if elem is None or isinstance(elem, (bool, np.bool_)):
            return None
        try:
            v = float(elem)
        except (TypeError, ValueError):
            return None
        if not math.isfinite(v):
            return None
        vals.append(v)
    return np.array(vals, dtype=np.float64).reshape(arr.shape)


def _to_exact_int_object_array(arr: "np.ndarray") -> Optional["np.ndarray"]:
    """Return an object array of exact Python ints if `arr` is integer-typed (not bool), else None."""
    import numpy as np

    if arr.dtype == np.bool_:
        return None
    if np.issubdtype(arr.dtype, np.integer):
        vals = [int(x) for x in arr.reshape(-1).tolist()]
        return np.array(vals, dtype=object).reshape(arr.shape)
    if arr.dtype == object:
        vals = []
        for x in arr.reshape(-1).tolist():
            if isinstance(x, (bool, np.bool_)) or not isinstance(x, (int, np.integer)):
                return None
            vals.append(int(x))
        return np.array(vals, dtype=object).reshape(arr.shape)
    return None


def _merge_shapes(
    a: Optional[List[Optional[int]]],
    b: Optional[List[Optional[int]]],
) -> Optional[List[Optional[int]]]:
    """Merge two partial static shapes, failing closed on rank or concrete-dim conflict."""
    if a is None:
        return b
    if b is None:
        return a
    if len(a) != len(b):
        return None
    merged: List[Optional[int]] = []
    for da, db in zip(a, b):
        if da is not None and db is not None and da != db:
            return None
        merged.append(da if da is not None else db)
    return merged


def _resolve_static_shape(
    tensor_name: str,
    init_map: Dict[str, "onnx.TensorProto"],
    prod_map: Dict[str, "onnx.NodeProto"],
    shape_map: Dict[str, List[Optional[int]]],
    seen: set,
) -> Optional[List[Optional[int]]]:
    """Resolve static dimensions for a tensor (None marks an unknown/dynamic dim)."""
    known: Optional[List[Optional[int]]] = (
        list(shape_map[tensor_name]) if tensor_name in shape_map else None
    )
    if known is not None and all(d is not None for d in known):
        return known
    if tensor_name in init_map:
        return _merge_shapes(known, [int(d) for d in init_map[tensor_name].dims])
    if tensor_name in seen:
        return None
    if tensor_name not in prod_map:
        return known
    seen.add(tensor_name)
    try:
        n = prod_map[tensor_name]
        inferred: Optional[List[Optional[int]]] = None
        if n.op_type == "Reshape" and len(n.input) >= 2:
            sh_arr = _resolve_const_array(n.input[1], init_map, prod_map, shape_map, seen)
            if sh_arr is not None and sh_arr.ndim == 1:
                in_sh = _resolve_static_shape(n.input[0], init_map, prod_map, shape_map, seen)
                allowzero = any(a.name == "allowzero" and a.i != 0 for a in n.attribute)
                out_sh: List[Optional[int]] = []
                for idx, d_raw in enumerate(sh_arr.tolist()):
                    d = _to_exact_int(d_raw)
                    if d is None:
                        out_sh.append(None)
                    elif d > 0:
                        out_sh.append(d)
                    elif d == 0:
                        if allowzero:
                            out_sh.append(0)
                        elif in_sh is not None and idx < len(in_sh):
                            out_sh.append(in_sh[idx])
                        else:
                            out_sh.append(None)
                    else:
                        out_sh.append(None)
                inferred = out_sh
        elif n.op_type == "Transpose" and len(n.input) >= 1:
            in_sh = _resolve_static_shape(n.input[0], init_map, prod_map, shape_map, seen)
            if in_sh is not None:
                perm = None
                for a in n.attribute:
                    if a.name == "perm":
                        perm = list(a.ints)
                        break
                if perm is None:
                    perm = list(reversed(range(len(in_sh))))
                if len(perm) == len(in_sh) and all(0 <= p < len(in_sh) for p in perm):
                    inferred = [in_sh[p] for p in perm]
        return _merge_shapes(known, inferred)
    finally:
        seen.discard(tensor_name)


def _resolve_const_array(
    tensor_name: str,
    init_map: Dict[str, "onnx.TensorProto"],
    prod_map: Dict[str, "onnx.NodeProto"],
    shape_map: Dict[str, List[Optional[int]]],
    seen: set,
) -> Optional["np.ndarray"]:
    """Resolve a compile-time constant tensor/scalar feeding an attention Sqrt node."""
    import numpy as np
    from onnx import numpy_helper

    if not tensor_name or tensor_name in seen:
        return None
    if tensor_name in init_map:
        return np.asarray(numpy_helper.to_array(init_map[tensor_name]))
    if tensor_name not in prod_map:
        return None
    seen.add(tensor_name)
    try:
        n = prod_map[tensor_name]
        if n.op_type == "Constant":
            for a in n.attribute:
                if a.name == "value":
                    return np.asarray(numpy_helper.to_array(a.t))
                if a.name == "value_float":
                    return np.array(a.f, dtype=np.float32)
                if a.name == "value_int":
                    return np.array(a.i, dtype=np.int64)
                if a.name == "value_floats":
                    return np.array(list(a.floats), dtype=np.float32)
                if a.name == "value_ints":
                    return np.array(list(a.ints), dtype=np.int64)
            return None
        if n.op_type == "Cast" and len(n.input) == 1:
            arr = _resolve_const_array(n.input[0], init_map, prod_map, shape_map, seen)
            if arr is None:
                return None
            to_dtype = None
            for a in n.attribute:
                if a.name == "to":
                    to_dtype = int(a.i)
            from onnx import TensorProto

            if to_dtype in (TensorProto.FLOAT, TensorProto.DOUBLE, TensorProto.FLOAT16):
                f_arr = _to_numeric_float_array(arr)
                return f_arr if f_arr is not None else arr
            return arr
        if n.op_type == "Unsqueeze" and len(n.input) in (1, 2):
            arr = _resolve_const_array(n.input[0], init_map, prod_map, shape_map, seen)
            if arr is None or arr.size != 1:
                return None
            axes_list: Optional[List[int]] = None
            if len(n.input) == 2:
                if n.attribute:
                    return None
                ax_arr = _resolve_const_array(n.input[1], init_map, prod_map, shape_map, seen)
                if ax_arr is None or ax_arr.ndim != 1 or ax_arr.size == 0:
                    return None
                parsed_ax: List[int] = []
                for a_raw in ax_arr.tolist():
                    ai = _to_exact_int(a_raw)
                    if ai is None:
                        return None
                    parsed_ax.append(ai)
                axes_list = parsed_ax
            else:
                for a in n.attribute:
                    if a.name == "axes":
                        axes_list = [int(v) for v in a.ints]
                    else:
                        return None
            if not axes_list:
                return None
            out_rank = arr.ndim + len(axes_list)
            norm_axes: List[int] = []
            for ax in axes_list:
                na = ax + out_rank if ax < 0 else ax
                if not (0 <= na < out_rank) or na in norm_axes:
                    return None
                norm_axes.append(na)
            return np.expand_dims(arr, axis=tuple(sorted(norm_axes)))
        if n.op_type == "Squeeze" and len(n.input) in (1, 2):
            arr = _resolve_const_array(n.input[0], init_map, prod_map, shape_map, seen)
            return arr if arr is not None and arr.size == 1 else None
        if n.op_type == "Concat" and len(n.input) >= 1:
            axis: Optional[int] = None
            for a in n.attribute:
                if a.name == "axis":
                    axis = int(a.i)
                else:
                    return None
            if axis not in (0, -1):
                return None
            elems: List[object] = []
            for inp in n.input:
                part = _resolve_const_array(inp, init_map, prod_map, shape_map, seen)
                if part is None or part.ndim != 1:
                    return None
                elems.extend(part.tolist())
            return np.array(elems, dtype=object)
        if n.op_type == "Div" and len(n.input) == 2:
            if n.attribute:
                return None
            a_arr = _resolve_const_array(n.input[0], init_map, prod_map, shape_map, seen)
            b_arr = _resolve_const_array(n.input[1], init_map, prod_map, shape_map, seen)
            if a_arr is None or b_arr is None:
                return None
            a_i = _to_exact_int_object_array(a_arr)
            b_i = _to_exact_int_object_array(b_arr)
            if a_i is not None and b_i is not None:
                try:
                    ba, bb = np.broadcast_arrays(a_i, b_i)
                except ValueError:
                    return None
                int64_min = -(1 << 63)
                int64_max = (1 << 63) - 1
                quots: List[int] = []
                for av, bv in zip(ba.reshape(-1).tolist(), bb.reshape(-1).tolist()):
                    if bv == 0 or (av % bv) != 0:
                        return None
                    q = av // bv
                    if q < int64_min or q > int64_max:
                        return None
                    quots.append(q)
                return np.array(quots, dtype=np.int64).reshape(ba.shape)
            a_f = _to_numeric_float_array(a_arr)
            b_f = _to_numeric_float_array(b_arr)
            if a_f is None or b_f is None:
                return None
            if np.any(b_f == 0.0):
                return None
            try:
                with np.errstate(over="ignore", under="ignore", invalid="ignore", divide="ignore"):
                    res = np.divide(a_f, b_f)
            except ValueError:
                return None
            if not np.all(np.isfinite(res)):
                return None
            return res
        if n.op_type == "Sqrt" and len(n.input) == 1:
            if n.attribute:
                return None
            a_arr = _resolve_const_array(n.input[0], init_map, prod_map, shape_map, seen)
            if a_arr is None:
                return None
            a_f = _to_numeric_float_array(a_arr)
            if a_f is None or np.any(a_f <= 0.0):
                return None
            res = np.sqrt(a_f)
            if not np.all(np.isfinite(res)):
                return None
            return res
        if n.op_type == "Shape" and len(n.input) == 1:
            sh = _resolve_static_shape(n.input[0], init_map, prod_map, shape_map, seen)
            if sh is None:
                return None
            rank = len(sh)
            start = 0
            end = rank
            for a in n.attribute:
                if a.name == "start":
                    start = int(a.i)
                elif a.name == "end":
                    end = int(a.i)
                else:
                    return None
            if start < 0:
                start += rank
            if end < 0:
                end += rank
            start = max(0, min(rank, start))
            end = max(0, min(rank, end))
            sh = sh[start:end] if start < end else []
            return np.array(sh, dtype=object)
        if n.op_type == "Gather" and len(n.input) == 2:
            axis = 0
            for a in n.attribute:
                if a.name == "axis":
                    axis = int(a.i)
                else:
                    return None
            if axis not in (0, -1):
                return None
            idx = _resolve_const_array(n.input[1], init_map, prod_map, shape_map, seen)
            if idx is None or idx.size != 1:
                return None
            i_val = _to_exact_int(idx.reshape(-1)[0])
            if i_val is None:
                return None
            data = _resolve_const_array(n.input[0], init_map, prod_map, shape_map, seen)
            if data is None:
                # Shape(x) always outputs a 1D tensor, so Gather(Shape(x), scalar_idx) is
                # always a 0D dynamic scalar placeholder even when x's static shape is unknown.
                src_node = prod_map.get(n.input[0])
                if src_node is not None and src_node.op_type == "Shape" and idx.ndim == 0:
                    return np.array(None, dtype=object)
                return None
            if data.ndim != 1:
                return None
            if i_val < 0:
                i_val += len(data)
            if not (0 <= i_val < len(data)):
                return None
            elem = data[i_val]
            if idx.ndim == 0:
                return np.array(elem, dtype=object)
            return np.array([elem], dtype=object)
        if n.op_type == "Slice" and len(n.input) >= 3:
            if n.attribute:
                return None
            data = _resolve_const_array(n.input[0], init_map, prod_map, shape_map, seen)
            starts = _resolve_const_array(n.input[1], init_map, prod_map, shape_map, seen)
            ends = _resolve_const_array(n.input[2], init_map, prod_map, shape_map, seen)
            if data is None or starts is None or ends is None or data.ndim != 1:
                return None
            if starts.size != 1 or ends.size != 1:
                return None
            s_val = _to_exact_int(starts.reshape(-1)[0])
            e_val = _to_exact_int(ends.reshape(-1)[0])
            if s_val is None or e_val is None:
                return None
            if len(n.input) >= 4 and n.input[3]:
                axes = _resolve_const_array(n.input[3], init_map, prod_map, shape_map, seen)
                if axes is None or axes.size != 1:
                    return None
                ax_val = _to_exact_int(axes.reshape(-1)[0])
                if ax_val not in (0, -1):
                    return None
            step_val = 1
            if len(n.input) >= 5 and n.input[4]:
                steps = _resolve_const_array(n.input[4], init_map, prod_map, shape_map, seen)
                if steps is None or steps.size != 1:
                    return None
                step_val = _to_exact_int(steps.reshape(-1)[0])
                if step_val is None or step_val == 0:
                    return None
            sliced = data[s_val:e_val:step_val]
            if any(x is None for x in sliced.reshape(-1)):
                return None
            return np.array(sliced.tolist())
        return None
    finally:
        seen.discard(tensor_name)


def _resolve_albert_sqrt_scalar(
    node: "onnx.NodeProto",
    init_map: Dict[str, "onnx.TensorProto"],
    prod_map: Dict[str, "onnx.NodeProto"],
    shape_map: Dict[str, List[Optional[int]]],
) -> float:
    """Resolve and validate the positive finite scalar input to an ALBERT attention Sqrt node."""
    import numpy as np

    if len(node.input) != 1 or len(node.output) != 1:
        raise ValueError(
            f"Unexpected ALBERT Sqrt node '{node.name}': expected 1 input and 1 output, "
            f"got {len(node.input)} and {len(node.output)}"
        )
    arr = _resolve_const_array(node.input[0], init_map, prod_map, shape_map, set())
    if arr is None:
        raise ValueError(
            f"Cannot statically resolve constant input '{node.input[0]}' for ALBERT Sqrt node '{node.name}'"
        )
    if arr.size != 1:
        raise ValueError(
            f"Expected scalar constant for ALBERT Sqrt node '{node.name}', got shape {arr.shape}"
        )
    raw_val = arr.reshape(-1)[0]
    if raw_val is None:
        raise ValueError(
            f"Dynamic/unknown dimension feeding ALBERT Sqrt node '{node.name}'"
        )
    if isinstance(raw_val, (bool, np.bool_)):
        raise ValueError(
            f"Boolean constant {raw_val!r} feeding ALBERT Sqrt node '{node.name}'"
        )
    try:
        val = float(raw_val)
    except (TypeError, ValueError) as exc:
        raise ValueError(
            f"Non-numeric constant {raw_val!r} feeding ALBERT Sqrt node '{node.name}'"
        ) from exc
    if not math.isfinite(val) or val <= 0.0:
        raise ValueError(
            f"Expected positive finite scalar feeding ALBERT Sqrt node '{node.name}', got {val!r}"
        )
    return val


def extract_chain_fp16(
    m_full: "onnx.ModelProto",
    init_map: Dict[str, "onnx.TensorProto"],
    prod_map: Dict[str, "onnx.NodeProto"],
    name: str,
    spec: dict,
) -> Tuple["onnx.ModelProto", int]:
    """Extract one pretrained Kokoro-82M subgraph to opset-20 FP16 ONNX."""
    import numpy as np
    import onnx
    from onnx import TensorProto, helper, numpy_helper

    in_specs: List[Tuple[str, List[int]]] = spec["inputs"]
    out_specs: List[Tuple[str, List[int]]] = spec["outputs"]
    stop = {nm for nm, _ in in_specs}

    def _collect(stop_set: set) -> List[onnx.NodeProto]:
        visited = set()
        collected: List[onnx.NodeProto] = []

        def _dfs(t: str) -> None:
            if not t or t in stop_set or t in init_map or t in visited:
                return
            if t not in prod_map:
                return
            n = prod_map[t]
            visited.add(t)
            for o in n.output:
                visited.add(o)
            for inp in n.input:
                _dfs(inp)
            collected.append(n)

        for o, _ in out_specs:
            _dfs(o)
        return collected

    raw_nodes = _collect(stop)

    # Fold constant Shape->Slice->Cast(d_h)->Sqrt(sqrt(d_h)) attention scale in ALBERT.
    folded_fp16: Dict[str, np.ndarray] = {}
    if spec.get("fold_albert_sqrt"):
        shape_map: Dict[str, List[Optional[int]]] = {}
        for vi in list(m_full.graph.input) + list(m_full.graph.output) + list(m_full.graph.value_info):
            if vi.type.HasField("tensor_type") and vi.type.tensor_type.HasField("shape"):
                shape_map[vi.name] = [
                    int(d.dim_value) if d.HasField("dim_value") and d.dim_value > 0 else None
                    for d in vi.type.tensor_type.shape.dim
                ]
        for nm, sh in list(in_specs) + list(out_specs):
            shape_map[nm] = [int(d) for d in sh]
        for n in raw_nodes:
            if n.op_type == "Sqrt" and "/attention" in n.name and "/Sqrt" in n.name:
                val = _resolve_albert_sqrt_scalar(n, init_map, prod_map, shape_map)
                folded_fp16[n.output[0]] = canonicalize_fp16(
                    np.array([math.sqrt(val)], dtype=np.float32), n.output[0]
                )
        if folded_fp16:
            raw_nodes = _collect(stop | set(folded_fp16.keys()))

    ordered_nodes = _consumer_local_topo(raw_nodes, [o for o, _ in out_specs])

    # Keep Resize FLOAT32 roi/scales inputs intact per ONNX spec.
    keep_f32 = set()
    for n in ordered_nodes:
        if n.op_type == "Resize":
            if len(n.input) >= 2 and n.input[1]:
                keep_f32.add(n.input[1])
            if len(n.input) >= 3 and n.input[2]:
                keep_f32.add(n.input[2])

    new_inits: List[TensorProto] = []
    seen_inits = set()
    param_count = 0

    used_inputs = {inp for n in ordered_nodes for inp in n.input}
    for k, arr16 in folded_fp16.items():
        if k in used_inputs:
            new_inits.append(numpy_helper.from_array(arr16, name=k))
            seen_inits.add(k)

    for n in ordered_nodes:
        for inp in n.input:
            if inp in init_map and inp not in seen_inits:
                seen_inits.add(inp)
                orig = init_map[inp]
                nt = TensorProto()
                nt.CopyFrom(orig)
                if nt.data_type == TensorProto.FLOAT and nt.name not in keep_f32:
                    arr = numpy_helper.to_array(nt)
                    param_count += int(arr.size)
                    arr16 = canonicalize_fp16(arr, nt.name)
                    nt.CopyFrom(numpy_helper.from_array(arr16, name=nt.name))
                new_inits.append(nt)

    new_nodes: List[onnx.NodeProto] = []

    for n in ordered_nodes:
        nn = onnx.NodeProto()
        nn.CopyFrom(n)
        if nn.op_type == "Constant" and nn.output[0] not in keep_f32:
            for a in nn.attribute:
                if a.name == "value" and a.t.data_type == TensorProto.FLOAT:
                    arr = numpy_helper.to_array(a.t)
                    a.t.CopyFrom(
                        numpy_helper.from_array(canonicalize_fp16(arr, nn.output[0]), name=a.t.name)
                    )
        elif nn.op_type == "Cast":
            for a in nn.attribute:
                if a.name == "to" and a.i == TensorProto.FLOAT:
                    a.i = TensorProto.FLOAT16

        new_nodes.append(nn)

    g = helper.make_graph(
        new_nodes,
        f"kokoro_{name}",
        [helper.make_tensor_value_info(nm, TensorProto.FLOAT16, sh) for nm, sh in in_specs],
        [helper.make_tensor_value_info(nm, TensorProto.FLOAT16, sh) for nm, sh in out_specs],
        initializer=new_inits,
    )
    model = helper.make_model(g, opset_imports=[helper.make_opsetid("", 20)], ir_version=9)
    return model, param_count


def _pad_or_trim_last(arr: "np.ndarray", target_len: int, pad_val: float = 0.0) -> "np.ndarray":
    import numpy as np

    cur = arr.shape[-1]
    if cur == target_len:
        return arr
    if cur > target_len:
        return arr[..., :target_len].copy()
    pad_width = [(0, 0)] * (arr.ndim - 1) + [(0, target_len - cur)]
    return np.pad(arr, pad_width, mode="constant", constant_values=pad_val)


def _pad_or_trim_axis1(arr: "np.ndarray", target_len: int, pad_val: float = 0.0) -> "np.ndarray":
    import numpy as np

    cur = arr.shape[1]
    if cur == target_len:
        return arr
    if cur > target_len:
        return arr[:, :target_len, ...].copy()
    pad_width = [(0, 0), (0, target_len - cur)] + [(0, 0)] * (arr.ndim - 2)
    return np.pad(arr, pad_width, mode="constant", constant_values=pad_val)


def dump_real_speech_inputs(
    m_full: "onnx.ModelProto",
    voice_path: Path,
    tokenizer_path: Path,
    specs: Dict[str, dict],
    selected_chains: Sequence[str],
    onnx_dir: Path,
    dump_dir: Path,
    *,
    phonemes: str,
    speed: float,
    t_tok: int,
    t_aln: int,
) -> dict:
    """Run original Kokoro-82M FP32 on real speech, dump packed ANE inputs & ORT refs."""
    import numpy as np
    import onnx
    import onnxruntime as ort
    from onnx import TensorProto, helper, numpy_helper

    dump_dir.mkdir(parents=True, exist_ok=True)
    tok = json.loads(tokenizer_path.read_text(encoding="utf-8"))["model"]["vocab"]
    missing = [c for c in phonemes if c not in tok]
    if missing:
        raise ValueError(f"Phonemes contain characters not in Kokoro tokenizer vocab: {missing!r}")
    ids = [0] + [tok[c] for c in phonemes] + [0]
    n_tok = len(ids)

    voices = np.fromfile(voice_path, dtype=np.float32).reshape(-1, 1, 256)
    voice_idx = min(max(len(ids) - 2, 0), voices.shape[0] - 1)
    style = voices[voice_idx].astype(np.float32)  # [1, 256]

    probe_tensors: List[str] = []
    seen_t = set()
    for cn in selected_chains:
        for nm, _ in specs[cn]["inputs"] + specs[cn]["outputs"]:
            if nm not in seen_t:
                seen_t.add(nm)
                probe_tensors.append(nm)

    m_probe = onnx.ModelProto()
    m_probe.CopyFrom(m_full)
    for t_name in probe_tensors:
        m_probe.graph.output.append(helper.make_tensor_value_info(t_name, TensorProto.FLOAT, None))

    sess_fp32 = ort.InferenceSession(m_probe.SerializeToString(), providers=["CPUExecutionProvider"])
    outs = sess_fp32.run(
        ["waveform"] + probe_tensors,
        {
            "input_ids": np.array([ids], dtype=np.int64),
            "style": style,
            "speed": np.array([speed], dtype=np.float32),
        },
    )
    wav_fp32 = np.asarray(outs[0], dtype=np.float32)
    actual_t_aln = int(wav_fp32.shape[-1] // SAMPLES_PER_ALN_FRAME)
    tensors_fp32: Dict[str, np.ndarray] = {
        nm: np.asarray(val, dtype=np.float32) for nm, val in zip(probe_tensors, outs[1:])
    }

    init_map = {t.name: t for t in m_full.graph.initializer}
    inv_basis = numpy_helper.to_array(
        init_map["decoder.decoder.generator.stft.istft.stft.inverse_basis"]
    ).astype(np.float32)
    win_sum = numpy_helper.to_array(
        init_map["decoder.decoder.generator.stft.istft.stft.window_sum"]
    ).astype(np.float32)
    np.savez(
        dump_dir / "istft_params.npz",
        inverse_basis=inv_basis,
        window_sum=win_sum,
        waveform_fp32=wav_fp32,
    )

    conv_post_key = "/decoder/decoder/generator/conv_post/Conv_output_0"
    istft_check = None
    if conv_post_key in tensors_fp32:
        wav_rec = kokoro_istft(tensors_fp32[conv_post_key], inv_basis, win_sum)
        istft_check = tensor_metrics(wav_rec, wav_fp32)

    def _fit_tensor(nm: str, arr: np.ndarray, want_sh: Sequence[int]) -> np.ndarray:
        if list(arr.shape) == list(want_sh):
            return arr
        if nm == "/encoder/bert/Where_2_output_0":
            out = np.full(want_sh, -10000.0, dtype=np.float32)
            valid = min(arr.shape[-1], want_sh[-1])
            out[..., :valid] = arr[:, :, :1, :valid]
            return out
        if len(want_sh) == 3 and arr.shape[2] == want_sh[2] and arr.shape[1] != want_sh[1]:
            return _pad_or_trim_axis1(arr, want_sh[1], 0.0)
        return _pad_or_trim_last(arr, want_sh[-1], 0.0)

    chains_summary: Dict[str, dict] = {}
    for cn in selected_chains:
        cdir = dump_dir / cn
        cdir.mkdir(parents=True, exist_ok=True)
        in_specs = specs[cn]["inputs"]
        out_specs = specs[cn]["outputs"]

        feed_fp16: Dict[str, np.ndarray] = {}
        in_files: List[str] = []
        for idx, (nm, sh) in enumerate(in_specs):
            arr_f32 = _fit_tensor(nm, tensors_fp32[nm], sh)
            arr_f16 = canonicalize_fp16(arr_f32, f"{cn}.in_{idx}")
            feed_fp16[nm] = arr_f16
            in_bin = cdir / f"in_{idx}.bin"
            in_bin.write_bytes(pack_surface(arr_f16, f"{cn}.in_{idx}"))
            np.save(cdir / f"in_{idx}_fp16.npy", arr_f16)
            in_files.append(str(in_bin))

        sess_fp16 = ort.InferenceSession(str(onnx_dir / f"{cn}.onnx"), providers=["CPUExecutionProvider"])
        ort_fp16_outs = sess_fp16.run(None, feed_fp16)

        out_info = []
        for idx, ((nm, sh), ort16) in enumerate(zip(out_specs, ort_fp16_outs)):
            ref_f32 = _fit_tensor(nm, tensors_fp32[nm], sh)
            ort16_arr = np.asarray(ort16, dtype="<f2")
            np.save(cdir / f"ref_fp32_out_{idx}.npy", ref_f32)
            np.save(cdir / f"ref_ort_fp16_out_{idx}.npy", ort16_arr)
            if cn == "albert_bert":
                m_16_32 = tensor_metrics(ort16_arr[:, :n_tok, :], ref_f32[:, :n_tok, :])
            elif cn == "text_encoder_cnn":
                m_16_32 = tensor_metrics(ort16_arr[:, :, :n_tok], ref_f32[:, :, :n_tok])
            else:
                m_16_32 = tensor_metrics(ort16_arr, ref_f32)
            out_info.append(
                {
                    "name": nm,
                    "shape": list(sh),
                    "ort_fp16_vs_fp32": m_16_32,
                }
            )

        chains_summary[cn] = {
            "inputs": [{"name": nm, "shape": list(sh), "bin": f} for (nm, sh), f in zip(in_specs, in_files)],
            "outputs": out_info,
        }

    meta = {
        "phonemes": phonemes,
        "token_count": n_tok,
        "speed": speed,
        "voice": voice_path.name,
        "voice_index": voice_idx,
        "t_tok_bucket": t_tok,
        "t_aln_bucket": t_aln,
        "actual_t_aln": actual_t_aln,
        "exact_duration_match": (actual_t_aln == t_aln),
        "waveform_fp32_samples": int(wav_fp32.shape[-1]),
        "duration_s": float(wav_fp32.shape[-1] / SAMPLE_RATE),
        "istft_reconstruction_check": istft_check,
        "chains": chains_summary,
    }
    (dump_dir / "manifest.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
    return meta


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description=(
            "Export pretrained Kokoro-82M-v1.0 (Apache-2.0) to static-bucket "
            "opset-20 FP16 ONNX chains for Vane."
        )
    )
    ap.add_argument("--out-dir", type=Path, required=True, help="Output directory for exported FP16 ONNX chains")
    ap.add_argument("--repo-id", default=DEFAULT_REPO_ID, help=f"HuggingFace repo id (default: {DEFAULT_REPO_ID})")
    ap.add_argument("--revision", default=DEFAULT_REVISION, help=f"Pinned HF commit SHA (default: {DEFAULT_REVISION})")
    ap.add_argument(
        "--model-filename",
        default=DEFAULT_MODEL_FILENAME,
        help=f"ONNX path inside repo (default: {DEFAULT_MODEL_FILENAME})",
    )
    ap.add_argument(
        "--voice-filename",
        default=DEFAULT_VOICE_FILENAME,
        help=f"Voice embedding binary inside repo (default: {DEFAULT_VOICE_FILENAME})",
    )
    ap.add_argument(
        "--tokenizer-filename",
        default=DEFAULT_TOKENIZER_FILENAME,
        help=f"Tokenizer JSON inside repo (default: {DEFAULT_TOKENIZER_FILENAME})",
    )
    ap.add_argument(
        "--expected-model-sha256",
        default=None,
        help="Expected SHA-256 of model.onnx (defaults to pinned digest for default repo/revision)",
    )
    ap.add_argument("--cache-dir", type=Path, default=None, help="Optional HuggingFace download cache directory")
    ap.add_argument("--t-tok", type=int, default=64, help="Static token bucket length for ALBERT/text_encoder (default: 64)")
    ap.add_argument(
        "--t-aln",
        type=int,
        default=96,
        help="Static aligned frame bucket length (multiple of 48; default: 96 = 1.20s at 24 kHz)",
    )
    ap.add_argument(
        "--chains",
        default="all",
        help="Comma-separated chain names, 'all' (57 chains), 'frontend' (7 chains), or 'vocoder' (50 ISTFTNet chains)",
    )
    ap.add_argument(
        "--dump-inputs-dir",
        type=Path,
        default=None,
        help="Optional directory to dump packed 64B-aligned ANE inputs & ORT FP32/FP16 refs for real speech",
    )
    ap.add_argument("--phonemes", default=DEFAULT_PHONEMES, help=f"Kokoro IPA phonemes (default: {DEFAULT_PHONEMES!r})")
    ap.add_argument("--speed", type=float, default=DEFAULT_SPEED, help=f"Speech speed (default: {DEFAULT_SPEED})")
    ap.add_argument(
        "--compile-target",
        choices=("h16", "h17"),
        default=None,
        help="Optional Vane target to compile & validate every exported chain",
    )
    ap.add_argument("--vane", type=Path, default=None, help="Path to `vane` binary (required with --compile-target)")
    ap.add_argument("--hwx-dir", type=Path, default=None, help="Output directory for compiled HWX chains")
    ap.add_argument("--jobs", type=int, default=8, help="Parallel compile workers (default: 8)")
    args = ap.parse_args(argv)

    specs = chain_specs(args.t_tok, args.t_aln)
    all_names = list(specs.keys())
    vocoder_names = [n for n in all_names if n not in FRONTEND_CHAIN_NAMES]

    if args.chains == "all":
        selected = all_names
    elif args.chains == "frontend":
        selected = list(FRONTEND_CHAIN_NAMES)
    elif args.chains == "vocoder":
        selected = vocoder_names
    else:
        selected = [c.strip() for c in args.chains.split(",") if c.strip()]
        if not selected:
            ap.error("--chains produced an empty chain list")
        bad = [c for c in selected if c not in specs]
        if bad:
            ap.error(f"Unknown chain name(s): {bad}. Valid: {all_names}")

    if args.compile_target is not None and args.vane is None:
        ap.error("--vane is required when --compile-target is specified")

    import onnx
    from huggingface_hub import hf_hub_download

    is_default_model = (
        args.repo_id == DEFAULT_REPO_ID
        and args.revision == DEFAULT_REVISION
        and args.model_filename == DEFAULT_MODEL_FILENAME
    )
    expected_model_sha = (
        args.expected_model_sha256
        if args.expected_model_sha256 is not None
        else (EXPECTED_MODEL_SHA256 if is_default_model else None)
    )
    expected_voice_sha = (
        EXPECTED_VOICE_SHA256
        if (
            args.repo_id == DEFAULT_REPO_ID
            and args.revision == DEFAULT_REVISION
            and args.voice_filename == DEFAULT_VOICE_FILENAME
        )
        else None
    )
    expected_tok_sha = (
        EXPECTED_TOKENIZER_SHA256
        if (
            args.repo_id == DEFAULT_REPO_ID
            and args.revision == DEFAULT_REVISION
            and args.tokenizer_filename == DEFAULT_TOKENIZER_FILENAME
        )
        else None
    )

    cache_str = str(args.cache_dir) if args.cache_dir is not None else None
    model_path = Path(
        hf_hub_download(args.repo_id, args.model_filename, revision=args.revision, cache_dir=cache_str)
    )
    model_sha = verify_sha256(model_path, expected_model_sha)
    print(f"[download] {args.repo_id}@{args.revision[:12]} {args.model_filename}: sha256={model_sha}")

    voice_path: Optional[Path] = None
    tok_path: Optional[Path] = None
    if args.dump_inputs_dir is not None:
        voice_path = Path(
            hf_hub_download(args.repo_id, args.voice_filename, revision=args.revision, cache_dir=cache_str)
        )
        verify_sha256(voice_path, expected_voice_sha)
        tok_path = Path(
            hf_hub_download(args.repo_id, args.tokenizer_filename, revision=args.revision, cache_dir=cache_str)
        )
        verify_sha256(tok_path, expected_tok_sha)

    m_full = onnx.load(str(model_path))
    init_map = {t.name: t for t in m_full.graph.initializer}
    prod_map = {o: n for n in m_full.graph.node for o in n.output}

    args.out_dir.mkdir(parents=True, exist_ok=True)
    export_summary = []
    total_params = 0
    for cn in selected:
        model_fp16, n_params = extract_chain_fp16(m_full, init_map, prod_map, cn, specs[cn])
        total_params += n_params
        out_onnx = args.out_dir / f"{cn}.onnx"
        onnx.save(model_fp16, str(out_onnx))
        info = {
            "name": cn,
            "onnx": str(out_onnx),
            "nodes": len(model_fp16.graph.node),
            "initializers": len(model_fp16.graph.initializer),
            "params": n_params,
            "onnx_bytes": out_onnx.stat().st_size,
        }
        export_summary.append(info)
        print(
            f"[export] {cn:18s}: nodes={info['nodes']:4d} inits={info['initializers']:3d} "
            f"params={n_params/1e6:5.2f}M size={info['onnx_bytes']/1e6:5.2f} MB"
        )

    print(
        f"[export] total: {len(selected)} chains, {total_params/1e6:.2f}M params "
        f"(T_tok={args.t_tok}, T_aln={args.t_aln} -> {args.t_aln * SAMPLES_PER_ALN_FRAME / SAMPLE_RATE:.2f}s audio)"
    )

    if args.dump_inputs_dir is not None:
        assert voice_path is not None and tok_path is not None
        meta = dump_real_speech_inputs(
            m_full,
            voice_path,
            tok_path,
            specs,
            selected,
            args.out_dir,
            args.dump_inputs_dir,
            phonemes=args.phonemes,
            speed=args.speed,
            t_tok=args.t_tok,
            t_aln=args.t_aln,
        )
        print(
            f"[inputs] phonemes={args.phonemes!r} (tokens={meta['token_count']}, "
            f"actual_T_aln={meta['actual_t_aln']}, bucket_T_aln={args.t_aln}, "
            f"exact_match={meta['exact_duration_match']}, dur={meta['duration_s']:.2f}s)"
        )
        if meta["istft_reconstruction_check"] is not None:
            ic = meta["istft_reconstruction_check"]
            print(
                f"[istft]  numpy vs ONNX FP32 waveform: cos={ic['cos']:.8f} "
                f"rmse={ic['rmse']:.3e} max_abs={ic['max_abs']:.3e} snr={ic['snr_db']:.2f} dB"
            )

    if args.compile_target is not None:
        hwx_root = args.hwx_dir if args.hwx_dir is not None else (args.out_dir / args.compile_target)
        hwx_root.mkdir(parents=True, exist_ok=True)
        vane_bin = str(args.vane)

        def _compile_chain(cn: str) -> dict:
            t0 = time.time()
            c_out = hwx_root / cn
            res = subprocess.run(
                [
                    vane_bin,
                    "compile-onnx",
                    "--target",
                    args.compile_target,
                    "--partition",
                    "auto",
                    "--model",
                    str(args.out_dir / f"{cn}.onnx"),
                    "--out-dir",
                    str(c_out),
                ],
                capture_output=True,
                text=True,
            )
            dt = time.time() - t0
            if res.returncode != 0:
                raise RuntimeError(f"compile-onnx failed for {cn} ({dt:.2f}s):\n{res.stderr}\n{res.stdout}")
            hwx_files = sorted(c_out.rglob("*.hwx"))
            for hf in hwx_files:
                vres = subprocess.run(
                    [vane_bin, "validate", "--check-tasks", "--hwx", str(hf)],
                    capture_output=True,
                    text=True,
                )
                if vres.returncode != 0:
                    raise RuntimeError(f"vane validate failed for {hf}:\n{vres.stderr}\n{vres.stdout}")
            total_hwx = sum(f.stat().st_size for f in hwx_files)
            return {
                "name": cn,
                "compile_s": round(dt, 2),
                "stages": len(hwx_files),
                "total_hwx_bytes": total_hwx,
                "summary": res.stdout.strip().splitlines()[-1] if res.stdout.strip() else "",
            }

        t_all = time.time()
        with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
            comp_results = list(ex.map(_compile_chain, selected))
        wall_s = time.time() - t_all
        for cr in comp_results:
            print(
                f"[compile:{args.compile_target}] {cr['name']:18s}: stages={cr['stages']:2d} "
                f"hwx={cr['total_hwx_bytes']/1e6:6.2f} MB ({cr['compile_s']:5.2f}s) | {cr['summary']}"
            )
        print(
            f"[compile:{args.compile_target}] ALL {len(comp_results)}/{len(selected)} chains compiled & "
            f"validated in {wall_s:.2f}s wall (total_hwx={sum(c['total_hwx_bytes'] for c in comp_results)/1e6:.2f} MB)"
        )

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
