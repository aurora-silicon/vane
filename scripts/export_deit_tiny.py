#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Export pretrained single-input DeiT-Tiny (or ViT-Tiny) to self-contained FP16/quantized ONNX.

Maps pretrained `timm` `deit_tiny_patch16_224` weights 1:1 into a channels-first
`[1, D, 1, S]` (`D=192, H=3, d_h=64, MLP=768, S=197`) ONNX graph with a single
standard `[1, 3, 224, 224]` NCHW input and `[1, 1000]` logits output, using only
E2E-verified ONNX operators:
  - Exact 16x16 stride-16 patchify via 3x exact one-hot {0.0, 1.0} Conv(k=2, s=2)
    (3 -> 12 -> 48 -> 192) + 1x Conv(192 -> 192, k=2, s=2) carrying the exact permuted
    pretrained `patch_embed.proj` weight + bias -> `[1, 192, 14, 14]` (always kept FP16).
  - 14x `Slice` along H (`[1, 192, 1, 14]`) + `Concat(axis=3)` with `cls_token`
    `[1, 192, 1, 1]` -> `[1, 192, 1, 197]`, then `Add(pos_embed [1, 192, 1, 197])`.
  - 12 Transformer blocks (`D=192, H=3, d_h=64, MLP=768, S=197, eps=1e-6`):
      * Channels-first LN1 (`ReduceMean(axes=[1], keepdims=1)` -> `Sub` -> `Mul` ->
        `ReduceMean` -> `Add(eps)` -> `Sqrt` -> `Reciprocal` -> `Mul` -> `Mul(gamma)`
        -> `Add(beta)`).
      * `Conv 1x1` Q/K/V (`192 -> 192` + bias) -> `Reshape [1, 3, 64, 197]`.
      * `Transpose(Q, [0,1,3,2])` -> `MatMul(Q_T, K)` -> `Mul(0.125)` -> `Softmax(axis=-1)`
        -> `MatMul(attn, Transpose(V, [0,1,3,2]))` -> `Transpose([0,1,3,2])`
        -> `Reshape [1, 192, 1, 197]` -> `Conv 1x1` out-proj -> Residual `Add`.
      * Channels-first LN2 -> `Conv 1x1 (192 -> 768)` -> `Gelu(approximate="none")`
        -> `Conv 1x1 (768 -> 192)` -> Residual `Add`.
  - Final channels-first LN -> `Slice` token 0 `[1, 192, 1, 1]` -> `Reshape [1, 192]`
    -> `Gemm(transB=1, 192 -> 1000 + bias)` -> `[1, 1000]`.

Optional `--quant {none,int8,int4,pal4,pal8}` (default `none`, preserving opset-20 FP16
identically) quantizes or palettizes all 48 Transformer linear modules (`qkv`/`proj`/`fc1`/
`fc2` x 12 blocks -> 72 `1x1 Conv` ops) plus the classifier `head` `Gemm` (~96.2% of the
5.7M parameters) in opset 21, keeping `patch_embed` in FP16:
  - `int8`: per-output-channel symmetric INT8 (`DequantizeLinear(axis=0)`, no ZP).
  - `int4`: per-output-channel symmetric INT4 (`[-7, 7]`, LSB-first packed `raw_data`,
    `DequantizeLinear(axis=0)`, no ZP).
  - `pal4`: per-layer deterministic 16-entry FP16 codebook (quantile init + 1D Lloyd-Max),
    `UINT4` LSB-first packed `raw_data` -> `Cast(to=INT64)` -> `Gather(axis=0)`.
  - `pal8`: per-layer deterministic 256-entry FP16 codebook (quantile init + 1D Lloyd-Max),
    `UINT8` `raw_data` -> `Cast(to=INT64)` -> `Gather(axis=0)`.

All FP16 initializers canonicalize `-0.0 -> +0.0` (`neNorm` fixed points, verified finite).

Optional `--layout {channels-first,raw-tokens-first}` (default `channels-first` for M7/M8
backward compatibility):
  - `channels-first`: maps weights 1:1 into `[1, D, 1, S]` 1x1-Conv layout (supports `--quant`).
  - `raw-tokens-first`: emits a genuine unmodified PyTorch/timm-style raw tokens-first
    `[1, 197, 192]` opset-20 FP16 ONNX graph with ZERO channels-first graph rewriting
    (raw `Conv 16x16 s=16`, `Shape`-driven flatten + `Transpose`, `Shape`+`Gather`+`Concat`+
    `Expand` CLS token, 12 raw `LayerNormalization(axis=-1)` + `MatMul` + 5D QKV unpack +
    scaled dot-product attention + `Erf`-GELU MLP blocks, final `LayerNormalization`,
    activation `Gather(axis=1, idx=0)`, and `Gemm` classifier head) for direct compilation
    via Vane's proved M17B raw ONNX lifting & selective channels-first lowering pass.

Example:
  python3 scripts/export_deit_tiny.py --out deit_tiny_fp16.onnx \\
    --image imagenet_tabby.jpg --dump-inputs-dir out_ref/
  python3 scripts/export_deit_tiny.py --layout raw-tokens-first --out deit_tiny_raw_tf.onnx \\
    --image imagenet_dog.jpg --image imagenet_tabby.jpg --dump-inputs-dir out_ref/
  python3 scripts/export_deit_tiny.py --quant int4 --out deit_tiny_int4.onnx \\
    --image imagenet_dog.jpg --image imagenet_tabby.jpg
  vane compile-onnx --target h17 --partition auto --model deit_tiny_raw_tf.onnx --out-dir out_h17/
"""

from __future__ import annotations

import argparse
import copy
from pathlib import Path
from typing import TYPE_CHECKING, List, Sequence, Tuple

if TYPE_CHECKING:
    import numpy as np
    import onnx
    from onnx import TensorProto
    import torch

DMA_LINE_BYTES = 64


def canonicalize_fp16(arr: "np.ndarray", name: str) -> "np.ndarray":
    """Convert array to little-endian FP16 with -0.0 -> +0.0 and verify finite."""
    import numpy as np

    arr16 = np.ascontiguousarray(arr, dtype="<f2")
    if not np.all(np.isfinite(arr16)):
        raise ValueError(f"Initializer '{name}' contains non-finite values after FP16 cast")
    u = arr16.view(np.uint16).copy()
    u[u == 0x8000] = 0x0000
    return u.view("<f2").reshape(arr16.shape)


def make_fp16_init(name: str, arr: "np.ndarray") -> "TensorProto":
    from onnx import TensorProto, helper

    arr16 = canonicalize_fp16(arr, name)
    return helper.make_tensor(
        name=name,
        data_type=TensorProto.FLOAT16,
        dims=list(arr16.shape),
        vals=arr16.tobytes(order="C"),
        raw=True,
    )


def make_i64_init(name: str, vals: Sequence[int]) -> "TensorProto":
    import numpy as np
    from onnx import TensorProto, helper

    arr = np.asarray(vals, dtype="<i8")
    return helper.make_tensor(
        name=name,
        data_type=TensorProto.INT64,
        dims=list(arr.shape),
        vals=arr.tobytes(order="C"),
        raw=True,
    )


def pack_4bit_nibbles_lsb(nibbles: "np.ndarray") -> bytes:
    """Pack 4-bit nibbles (0..15) LSB-first, 2 elements per byte (ONNX INT4/UINT4)."""
    import numpy as np

    flat = np.asarray(nibbles, dtype=np.uint8).ravel() & 0x0F
    if flat.size % 2 == 1:
        flat = np.concatenate([flat, np.zeros(1, dtype=np.uint8)])
    return (flat[0::2] | (flat[1::2] << 4)).astype(np.uint8).tobytes()


def lloyd_max_1d(arr: "np.ndarray", k: int, iters: int = 16) -> Tuple["np.ndarray", "np.ndarray"]:
    """Deterministic 1D Lloyd-Max k-means palettization with quantile midpoint initialization."""
    import numpy as np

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
    cb_f16 = canonicalize_fp16(centers, f"palette_{k}")
    cb_f32 = cb_f16.astype(np.float32)
    order = np.argsort(cb_f32, kind="stable")
    cb_f16 = cb_f16[order]
    cb_f32 = cb_f32[order]
    midpoints = 0.5 * (cb_f32[:-1] + cb_f32[1:])
    idx = np.searchsorted(midpoints, flat).astype(np.uint8)
    return cb_f16, idx.reshape(arr.shape)


def emit_linear_weight(
    name: str,
    arr: "np.ndarray",
    quant: str,
    inits: List["TensorProto"],
    nodes: List["onnx.NodeProto"],
) -> str:
    """Emit weight initializer(s) and optional DequantizeLinear / Cast+Gather nodes.

    Returns the SSA tensor name to pass as the weight input to Conv / Gemm.
    """
    import numpy as np
    from onnx import TensorProto, helper

    if quant == "none":
        inits.append(make_fp16_init(name, arr))
        return name

    w_f32 = np.ascontiguousarray(arr, dtype=np.float32)
    dims = list(w_f32.shape)
    cout = dims[0]

    if quant in ("int8", "int4"):
        qmax = 127 if quant == "int8" else 7
        flat = w_f32.reshape(cout, -1)
        absmax = np.max(np.abs(flat), axis=1)
        min_scale = float(np.float16(2.0 ** -14))  # smallest positive normal FP16 (0x0400)
        scales_f16 = canonicalize_fp16(np.maximum(absmax / float(qmax), min_scale), f"{name}_scale")
        q_int = np.clip(
            np.round(flat / scales_f16.astype(np.float32)[:, None]), -qmax, qmax
        ).astype(np.int16)

        q_name = f"{name}_q"
        s_name = f"{name}_scale"
        if quant == "int8":
            raw = q_int.astype(np.int8).tobytes(order="C")
            dt = TensorProto.INT8
        else:
            nibbles = np.where(q_int < 0, q_int + 16, q_int).astype(np.uint8) & 0x0F
            raw = pack_4bit_nibbles_lsb(nibbles)
            dt = TensorProto.INT4

        inits.append(helper.make_tensor(name=q_name, data_type=dt, dims=dims, vals=raw, raw=True))
        inits.append(make_fp16_init(s_name, scales_f16))
        nodes.append(helper.make_node(
            "DequantizeLinear", [q_name, s_name], [name], name=f"deq_{name}", axis=0,
        ))
        return name

    if quant in ("pal4", "pal8"):
        k = 16 if quant == "pal4" else 256
        cb_f16, idx_u8 = lloyd_max_1d(w_f32, k)
        cb_name = f"{name}_cb"
        idx_q_name = f"{name}_idx_q"
        idx_i64_name = f"{name}_idx_i64"
        inits.append(make_fp16_init(cb_name, cb_f16))
        if quant == "pal4":
            inits.append(helper.make_tensor(
                name=idx_q_name,
                data_type=TensorProto.UINT4,
                dims=dims,
                vals=pack_4bit_nibbles_lsb(idx_u8),
                raw=True,
            ))
        else:
            inits.append(helper.make_tensor(
                name=idx_q_name,
                data_type=TensorProto.UINT8,
                dims=dims,
                vals=idx_u8.tobytes(order="C"),
                raw=True,
            ))
        nodes.append(helper.make_node(
            "Cast", [idx_q_name], [idx_i64_name], name=f"cast_{name}", to=TensorProto.INT64,
        ))
        nodes.append(helper.make_node(
            "Gather", [cb_name, idx_i64_name], [name], name=f"gather_{name}", axis=0,
        ))
        return name

    raise ValueError(f"unsupported quant mode: {quant}")


def build_patchify_weights(
    proj_weight: "np.ndarray",
) -> Tuple["np.ndarray", "np.ndarray", "np.ndarray", "np.ndarray"]:
    """Factorize Conv2d(3 -> 192, k=16, s=16) into 3x exact one-hot Conv(k=2, s=2)
    (3 -> 12 -> 48 -> 192) + 1x Conv(192 -> 192, k=2, s=2) with exact weight permutation.
    """
    import numpy as np

    assert proj_weight.shape == (192, 3, 16, 16), f"unexpected patch_embed shape {proj_weight.shape}"

    def one_hot_2x2(cin: int) -> "np.ndarray":
        w = np.zeros((cin * 4, cin, 2, 2), dtype=np.float32)
        for c in range(cin):
            for dy in range(2):
                for dx in range(2):
                    w[c * 4 + dy * 2 + dx, c, dy, dx] = 1.0
        return w

    w1 = one_hot_2x2(3)   # (12, 3, 2, 2)
    w2 = one_hot_2x2(12)  # (48, 12, 2, 2)
    w3 = one_hot_2x2(48)  # (192, 48, 2, 2)

    # Channel index c3 encodes ((c * 4 + y0*2 + x0) * 4 + y1*2 + x1) * 4 + y2*2 + x2
    # Pixel offset inside 16x16 patch is ky = 8*y3 + 4*y2 + 2*y1 + y0, kx = 8*x3 + 4*x2 + 2*x1 + x0
    w4 = np.zeros((192, 192, 2, 2), dtype=np.float32)
    for c3 in range(192):
        c2, r2 = divmod(c3, 4)
        y2, x2 = divmod(r2, 2)
        c1, r1 = divmod(c2, 4)
        y1, x1 = divmod(r1, 2)
        c0, r0 = divmod(c1, 4)
        y0, x0 = divmod(r0, 2)
        for y3 in range(2):
            for x3 in range(2):
                ky = 8 * y3 + 4 * y2 + 2 * y1 + y0
                kx = 8 * x3 + 4 * x2 + 2 * x1 + x0
                w4[:, c3, y3, x3] = proj_weight[:, c0, ky, kx]
    return w1, w2, w3, w4


def verify_patchify_equivalence(model: "torch.nn.Module") -> float:
    """Verify 4-stage Conv(2x2, s=2) patchify matches patch_embed.proj in FP32."""
    import numpy as np
    import torch
    import torch.nn.functional as F

    w = model.patch_embed.proj.weight.detach().cpu().numpy()
    b = model.patch_embed.proj.bias.detach().cpu().numpy()
    w1, w2, w3, w4 = build_patchify_weights(w)

    rng = np.random.default_rng(42)
    x = torch.from_numpy(rng.standard_normal((1, 3, 224, 224)).astype(np.float32))
    with torch.no_grad():
        ref = model.patch_embed.proj(x)
        z = F.conv2d(x, torch.from_numpy(w1), stride=2)
        z = F.conv2d(z, torch.from_numpy(w2), stride=2)
        z = F.conv2d(z, torch.from_numpy(w3), stride=2)
        z = F.conv2d(z, torch.from_numpy(w4), torch.from_numpy(b), stride=2)
    max_diff = float((ref - z).abs().max().item())
    # Exact algebraic equality up to FP32 summation reordering (768 terms)
    if max_diff > 1e-5:
        raise RuntimeError(f"patchify FP32 mismatch: max_abs={max_diff}")
    return max_diff


def emit_channels_first_ln(
    pfx: str,
    in_name: str,
    out_name: str,
    axes_name: str,
    eps_name: str,
    weight: "np.ndarray",
    bias: "np.ndarray",
    inits: List["TensorProto"],
    nodes: List["onnx.NodeProto"],
) -> None:
    """Emit channels-first LayerNorm on [1, D, 1, S]:
    ReduceMean(axis=1) -> Sub -> Mul(d, d) -> ReduceMean(axis=1) -> Add(eps) ->
    Sqrt -> Reciprocal -> Mul -> Mul(gamma) -> Add(beta).
    """
    from onnx import helper

    dim = int(weight.shape[0])
    g_name = f"{pfx}_gamma"
    b_name = f"{pfx}_beta"
    inits.append(make_fp16_init(g_name, weight.reshape(1, dim, 1, 1)))
    inits.append(make_fp16_init(b_name, bias.reshape(1, dim, 1, 1)))

    mean_n = f"{pfx}_mean"
    diff_n = f"{pfx}_diff"
    sq_n = f"{pfx}_sq"
    var_n = f"{pfx}_var"
    vareps_n = f"{pfx}_vareps"
    std_n = f"{pfx}_std"
    invstd_n = f"{pfx}_invstd"
    norm_n = f"{pfx}_norm"
    scaled_n = f"{pfx}_scaled"

    nodes.extend([
        helper.make_node("ReduceMean", [in_name, axes_name], [mean_n], name=f"{pfx}_rm1", keepdims=1),
        helper.make_node("Sub", [in_name, mean_n], [diff_n], name=f"{pfx}_sub"),
        helper.make_node("Mul", [diff_n, diff_n], [sq_n], name=f"{pfx}_sq"),
        helper.make_node("ReduceMean", [sq_n, axes_name], [var_n], name=f"{pfx}_rm2", keepdims=1),
        helper.make_node("Add", [var_n, eps_name], [vareps_n], name=f"{pfx}_add_eps"),
        helper.make_node("Sqrt", [vareps_n], [std_n], name=f"{pfx}_sqrt"),
        helper.make_node("Reciprocal", [std_n], [invstd_n], name=f"{pfx}_rcp"),
        helper.make_node("Mul", [diff_n, invstd_n], [norm_n], name=f"{pfx}_norm"),
        helper.make_node("Mul", [norm_n, g_name], [scaled_n], name=f"{pfx}_scale"),
        helper.make_node("Add", [scaled_n, b_name], [out_name], name=f"{pfx}_bias"),
    ])


def export_deit_tiny_onnx(
    model: "torch.nn.Module",
    out_path: Path,
    quant: str = "none",
) -> "onnx.ModelProto":
    import numpy as np
    import onnx
    from onnx import TensorProto, helper

    sd = {k: v.detach().cpu().numpy() for k, v in model.state_dict().items()}
    dim = int(model.embed_dim)
    num_heads = int(model.blocks[0].attn.num_heads)
    head_dim = dim // num_heads
    num_blocks = len(model.blocks)
    num_tokens = int(sd["pos_embed"].shape[1])
    num_classes = int(sd["head.weight"].shape[0])

    assert dim == 192 and num_heads == 3 and head_dim == 64 and num_tokens == 197, (
        f"unexpected ViT dims: D={dim}, H={num_heads}, d_h={head_dim}, S={num_tokens}"
    )

    inits: List[TensorProto] = []
    nodes: List[onnx.NodeProto] = []
    eps_inits: dict[int, str] = {}

    def get_eps_init(eps_val: float, hint: str) -> str:
        arr16 = canonicalize_fp16(np.array([eps_val], dtype=np.float32), f"{hint}_eps")
        bits = int(arr16.view(np.uint16).item())
        if bits not in eps_inits:
            name = "ln_eps" if not eps_inits else f"{hint}_eps"
            inits.append(make_fp16_init(name, arr16))
            eps_inits[bits] = name
        return eps_inits[bits]

    # Shared INT64 & scalar FP16 initializers
    inits.append(make_i64_init("axes_ch1", [1]))
    inits.append(make_fp16_init("qk_scale", np.array([head_dim ** -0.5], dtype=np.float32)))
    inits.append(make_i64_init("sh_heads", [1, num_heads, head_dim, num_tokens]))
    inits.append(make_i64_init("sh_flat", [1, dim, 1, num_tokens]))
    inits.append(make_i64_init("sh_cls_2d", [1, dim]))
    inits.append(make_i64_init("slice_ax_h", [2]))
    inits.append(make_i64_init("slice_ax_w", [3]))
    inits.append(make_i64_init("slice_step1", [1]))
    for r in range(15):
        inits.append(make_i64_init(f"idx_{r}", [r]))

    # 1. Exact 16x16 stride-16 patchify: 3x one-hot Conv(2x2, s=2) + 1x Conv(2x2, s=2) with bias
    w1, w2, w3, w4 = build_patchify_weights(sd["patch_embed.proj.weight"])
    inits.append(make_fp16_init("patch_w1", w1))
    inits.append(make_fp16_init("patch_w2", w2))
    inits.append(make_fp16_init("patch_w3", w3))
    inits.append(make_fp16_init("patch_w4", w4))
    inits.append(make_fp16_init("patch_b4", sd["patch_embed.proj.bias"]))

    conv2x2_kw = dict(kernel_shape=[2, 2], strides=[2, 2], pads=[0, 0, 0, 0])
    nodes.append(helper.make_node("Conv", ["input", "patch_w1"], ["patch_s1"], name="patch_conv1", **conv2x2_kw))
    nodes.append(helper.make_node("Conv", ["patch_s1", "patch_w2"], ["patch_s2"], name="patch_conv2", **conv2x2_kw))
    nodes.append(helper.make_node("Conv", ["patch_s2", "patch_w3"], ["patch_s3"], name="patch_conv3", **conv2x2_kw))
    nodes.append(helper.make_node("Conv", ["patch_s3", "patch_w4", "patch_b4"], ["patch_grid"], name="patch_conv4", **conv2x2_kw))

    # 2. 14x Slice along H ([1, 192, 1, 14]) + Concat(axis=3) with cls_token [1, 192, 1, 1] -> [1, 192, 1, 197]
    row_names: List[str] = []
    for r in range(14):
        rn = f"patch_row_{r}"
        nodes.append(helper.make_node(
            "Slice",
            ["patch_grid", f"idx_{r}", f"idx_{r + 1}", "slice_ax_h", "slice_step1"],
            [rn],
            name=f"patch_slice_h_{r}",
        ))
        row_names.append(rn)

    cls_cf = sd["cls_token"].transpose(0, 2, 1).reshape(1, dim, 1, 1)
    pos_cf = sd["pos_embed"].transpose(0, 2, 1).reshape(1, dim, 1, num_tokens)
    inits.append(make_fp16_init("cls_token", cls_cf))
    inits.append(make_fp16_init("pos_embed", pos_cf))

    nodes.append(helper.make_node("Concat", ["cls_token"] + row_names, ["tokens_raw"], name="concat_cls_patches", axis=3))
    nodes.append(helper.make_node("Add", ["tokens_raw", "pos_embed"], ["x_0"], name="add_pos_embed"))

    # 3. 12 Transformer blocks
    conv1x1_kw = dict(kernel_shape=[1, 1], strides=[1, 1], pads=[0, 0, 0, 0])
    cur = "x_0"
    for blk in range(num_blocks):
        bp = f"b{blk}"
        # LN1
        ln1_out = f"{bp}_ln1_out"
        emit_channels_first_ln(
            f"{bp}_ln1", cur, ln1_out, "axes_ch1",
            get_eps_init(float(model.blocks[blk].norm1.eps), f"{bp}_ln1"),
            sd[f"blocks.{blk}.norm1.weight"], sd[f"blocks.{blk}.norm1.bias"],
            inits, nodes,
        )

        # Q, K, V Conv 1x1 -> Reshape [1, 3, 64, 197]
        qkv_w = sd[f"blocks.{blk}.attn.qkv.weight"]  # (576, 192)
        qkv_b = sd[f"blocks.{blk}.attn.qkv.bias"]    # (576,)
        for idx, tag in enumerate(("q", "k", "v")):
            w_sub = qkv_w[idx * dim : (idx + 1) * dim, :].reshape(dim, dim, 1, 1)
            b_sub = qkv_b[idx * dim : (idx + 1) * dim]
            w_name = emit_linear_weight(f"{bp}_w_{tag}", w_sub, quant, inits, nodes)
            inits.append(make_fp16_init(f"{bp}_b_{tag}", b_sub))
            nodes.append(helper.make_node(
                "Conv", [ln1_out, w_name, f"{bp}_b_{tag}"], [f"{bp}_{tag}_proj"],
                name=f"{bp}_conv_{tag}", **conv1x1_kw,
            ))
            nodes.append(helper.make_node(
                "Reshape", [f"{bp}_{tag}_proj", "sh_heads"], [f"{bp}_{tag}_h"],
                name=f"{bp}_rsh_{tag}",
            ))

        # Transpose(Q) -> MatMul(Q_T, K) -> Mul(0.125) -> Softmax(axis=-1)
        nodes.append(helper.make_node("Transpose", [f"{bp}_q_h"], [f"{bp}_q_t"], name=f"{bp}_tr_q", perm=[0, 1, 3, 2]))
        nodes.append(helper.make_node("MatMul", [f"{bp}_q_t", f"{bp}_k_h"], [f"{bp}_qk_raw"], name=f"{bp}_mm_qk"))
        nodes.append(helper.make_node("Mul", [f"{bp}_qk_raw", "qk_scale"], [f"{bp}_qk_scaled"], name=f"{bp}_scale_qk"))
        nodes.append(helper.make_node("Softmax", [f"{bp}_qk_scaled"], [f"{bp}_attn"], name=f"{bp}_softmax", axis=-1))

        # Transpose(V) -> MatMul(attn, V_T) -> Transpose([0,1,3,2]) -> Reshape -> Conv 1x1 out-proj -> Residual Add
        nodes.append(helper.make_node("Transpose", [f"{bp}_v_h"], [f"{bp}_v_t"], name=f"{bp}_tr_v", perm=[0, 1, 3, 2]))
        nodes.append(helper.make_node("MatMul", [f"{bp}_attn", f"{bp}_v_t"], [f"{bp}_av_t"], name=f"{bp}_mm_av"))
        nodes.append(helper.make_node("Transpose", [f"{bp}_av_t"], [f"{bp}_av_h"], name=f"{bp}_tr_av", perm=[0, 1, 3, 2]))
        nodes.append(helper.make_node("Reshape", [f"{bp}_av_h", "sh_flat"], [f"{bp}_av_flat"], name=f"{bp}_rsh_av"))

        w_proj_name = emit_linear_weight(
            f"{bp}_w_proj", sd[f"blocks.{blk}.attn.proj.weight"].reshape(dim, dim, 1, 1), quant, inits, nodes
        )
        inits.append(make_fp16_init(f"{bp}_b_proj", sd[f"blocks.{blk}.attn.proj.bias"]))
        nodes.append(helper.make_node(
            "Conv", [f"{bp}_av_flat", w_proj_name, f"{bp}_b_proj"], [f"{bp}_attn_out"],
            name=f"{bp}_conv_proj", **conv1x1_kw,
        ))
        x_mid = f"{bp}_x_mid"
        nodes.append(helper.make_node("Add", [cur, f"{bp}_attn_out"], [x_mid], name=f"{bp}_res1"))

        # LN2 -> MLP (Conv 1x1 192->768 -> Gelu -> Conv 1x1 768->192) -> Residual Add
        ln2_out = f"{bp}_ln2_out"
        emit_channels_first_ln(
            f"{bp}_ln2", x_mid, ln2_out, "axes_ch1",
            get_eps_init(float(model.blocks[blk].norm2.eps), f"{bp}_ln2"),
            sd[f"blocks.{blk}.norm2.weight"], sd[f"blocks.{blk}.norm2.bias"],
            inits, nodes,
        )
        fc1_w = sd[f"blocks.{blk}.mlp.fc1.weight"]
        fc1_b = sd[f"blocks.{blk}.mlp.fc1.bias"]
        fc2_w = sd[f"blocks.{blk}.mlp.fc2.weight"]
        fc2_b = sd[f"blocks.{blk}.mlp.fc2.bias"]
        mlp_dim = int(fc1_w.shape[0])
        w_fc1_name = emit_linear_weight(f"{bp}_w_fc1", fc1_w.reshape(mlp_dim, dim, 1, 1), quant, inits, nodes)
        inits.append(make_fp16_init(f"{bp}_b_fc1", fc1_b))
        w_fc2_name = emit_linear_weight(f"{bp}_w_fc2", fc2_w.reshape(dim, mlp_dim, 1, 1), quant, inits, nodes)
        inits.append(make_fp16_init(f"{bp}_b_fc2", fc2_b))

        nodes.append(helper.make_node(
            "Conv", [ln2_out, w_fc1_name, f"{bp}_b_fc1"], [f"{bp}_mlp_h1"],
            name=f"{bp}_mlp_fc1", **conv1x1_kw,
        ))
        nodes.append(helper.make_node("Gelu", [f"{bp}_mlp_h1"], [f"{bp}_mlp_act"], name=f"{bp}_mlp_gelu"))
        nodes.append(helper.make_node(
            "Conv", [f"{bp}_mlp_act", w_fc2_name, f"{bp}_b_fc2"], [f"{bp}_mlp_out"],
            name=f"{bp}_mlp_fc2", **conv1x1_kw,
        ))
        x_next = f"x_{blk + 1}"
        nodes.append(helper.make_node("Add", [x_mid, f"{bp}_mlp_out"], [x_next], name=f"{bp}_res2"))
        cur = x_next

    # 4. Final LN -> Slice token 0 -> Reshape [1, 192] -> Gemm(transB=1) [1, 1000]
    emit_channels_first_ln(
        "ln_final", cur, "ln_final_out", "axes_ch1",
        get_eps_init(float(model.norm.eps), "ln_final"),
        sd["norm.weight"], sd["norm.bias"],
        inits, nodes,
    )
    nodes.append(helper.make_node(
        "Slice", ["ln_final_out", "idx_0", "idx_1", "slice_ax_w", "slice_step1"], ["cls_4d"],
        name="slice_cls_token",
    ))
    nodes.append(helper.make_node("Reshape", ["cls_4d", "sh_cls_2d"], ["cls_2d"], name="rsh_cls_2d"))
    head_w_name = emit_linear_weight("head_weight", sd["head.weight"], quant, inits, nodes)
    inits.append(make_fp16_init("head_bias", sd["head.bias"]))
    nodes.append(helper.make_node(
        "Gemm", ["cls_2d", head_w_name, "head_bias"], ["logits"],
        name="cls_head", transB=1,
    ))

    graph_name = "deit_tiny_patch16_224_cf_fp16" if quant == "none" else f"deit_tiny_patch16_224_cf_{quant}"
    opset_ver = 20 if quant == "none" else 21
    graph = helper.make_graph(
        nodes=nodes,
        name=graph_name,
        inputs=[helper.make_tensor_value_info("input", TensorProto.FLOAT16, [1, 3, 224, 224])],
        outputs=[helper.make_tensor_value_info("logits", TensorProto.FLOAT16, [1, num_classes])],
        initializer=inits,
    )
    onnx_model = helper.make_model(
        graph,
        ir_version=9,
        opset_imports=[helper.make_opsetid("", opset_ver)],
    )
    onnx.checker.check_model(onnx_model)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    onnx.save(onnx_model, str(out_path))
    return onnx_model


def make_i64_scalar_init(name: str, val: int) -> "TensorProto":
    import numpy as np
    from onnx import TensorProto, helper

    arr = np.asarray(val, dtype="<i8")
    return helper.make_tensor(
        name=name,
        data_type=TensorProto.INT64,
        dims=[],
        vals=arr.tobytes(order="C"),
        raw=True,
    )


def export_deit_tiny_raw_tokens_first_onnx(
    model: "torch.nn.Module",
    out_path: Path,
) -> "onnx.ModelProto":
    """Export pretrained DeiT-Tiny as a genuine raw tokens-first [1, 197, 192] opset-20 ONNX graph.

    Emits standard unmodified PyTorch/timm-style ViT ops with ZERO channels-first graph rewriting:
      - Raw Conv 16x16 s=16 ([1, 3, 224, 224] -> [1, 192, 14, 14])
      - Shape-driven flatten Reshape([1, 192, 196]) + Transpose([0, 2, 1]) -> [1, 196, 192]
      - Shape + Gather + Concat + Expand for cls_token ([1, 1, 192]) + Concat(axis=1) + Add(pos_embed)
      - 12 Transformer blocks: LayerNormalization(axis=-1, eps=1e-6), MatMul([1, 197, 192], [192, 576]) + Add,
        5D QKV unpack (Reshape [1, 197, 3, 3, 64] -> Transpose [2, 0, 3, 1, 4] -> Gather(0/1/2)),
        scaled dot-product attention (MatMul + Mul(1/sqrt(64)) + Softmax(axis=-1) + MatMul ->
        Transpose [0, 2, 1, 3] -> Reshape [1, 197, 192]), Proj MatMul + Add + residual Add,
        LN2 + MLP (FC1 MatMul + Add -> Erf-GELU 0.5*x*(1+Erf(x/sqrt(2))) -> FC2 MatMul + Add) + residual Add
      - Final LayerNormalization(axis=-1), activation Gather(axis=1, idx=0) -> [1, 192], Gemm(transB=1) -> [1, 1000]
    """
    import numpy as np
    import onnx
    from onnx import TensorProto, helper

    sd = {k: v.detach().cpu().numpy() for k, v in model.state_dict().items()}
    dim = int(model.embed_dim)
    num_heads = int(model.blocks[0].attn.num_heads)
    head_dim = dim // num_heads
    num_blocks = len(model.blocks)
    num_tokens = int(sd["pos_embed"].shape[1])
    num_classes = int(sd["head.weight"].shape[0])

    assert dim == 192 and num_heads == 3 and head_dim == 64 and num_tokens == 197, (
        f"unexpected ViT dims: D={dim}, H={num_heads}, d_h={head_dim}, S={num_tokens}"
    )

    inits: List[TensorProto] = []
    nodes: List[onnx.NodeProto] = []

    # Shared INT64 shape/index initializers
    inits.extend([
        make_i64_scalar_init("idx_0", 0),
        make_i64_scalar_init("idx_1", 1),
        make_i64_scalar_init("idx_2", 2),
        make_i64_init("ax_0", [0]),
        make_i64_init("c_one_1d", [1]),
        make_i64_init("c_dim_1d", [dim]),
        make_i64_init("sh_qkv5", [1, num_tokens, 3, num_heads, head_dim]),
        make_i64_init("sh_merge", [1, num_tokens, dim]),
    ])

    # Shared compile-time folded FP16 scalar constants (attention scale 1/sqrt(64) & Erf-GELU)
    nodes.extend([
        helper.make_node("Constant", [], ["f16_dh"], name="const_dh", value=make_fp16_init("", np.array([[float(head_dim)]], dtype=np.float32))),
        helper.make_node("Constant", [], ["f16_one"], name="const_one", value=make_fp16_init("", np.array([[1.0]], dtype=np.float32))),
        helper.make_node("Constant", [], ["f16_two"], name="const_two", value=make_fp16_init("", np.array([[2.0]], dtype=np.float32))),
        helper.make_node("Constant", [], ["f16_half"], name="const_half", value=make_fp16_init("", np.array([[0.5]], dtype=np.float32))),
        helper.make_node("Sqrt", ["f16_dh"], ["sqrt_dh"], name="fold_sqrt_dh"),
        helper.make_node("Div", ["f16_one", "sqrt_dh"], ["attn_scale"], name="fold_attn_scale"),
        helper.make_node("Sqrt", ["f16_two"], ["sqrt_two"], name="fold_sqrt_two"),
    ])

    # 1. Raw Conv 16x16 s=16 patchify: [1, 3, 224, 224] -> [1, 192, 14, 14]
    inits.append(make_fp16_init("patch_proj_w", sd["patch_embed.proj.weight"]))
    inits.append(make_fp16_init("patch_proj_b", sd["patch_embed.proj.bias"]))
    nodes.append(helper.make_node(
        "Conv",
        ["input", "patch_proj_w", "patch_proj_b"],
        ["patch_grid"],
        name="patch_embed_conv",
        kernel_shape=[16, 16],
        strides=[16, 16],
        pads=[0, 0, 0, 0],
    ))

    # 2. Shape-driven flatten [1, 192, 14, 14] -> Reshape([1, 192, 196]) -> Transpose([0, 2, 1]) -> [1, 196, 192]
    nodes.extend([
        helper.make_node("Shape", ["patch_grid"], ["p_sh_bc"], name="patch_sh_bc", start=0, end=2),
        helper.make_node("Shape", ["patch_grid"], ["p_sh_hw"], name="patch_sh_hw", start=2, end=4),
        helper.make_node("Gather", ["p_sh_hw", "idx_0"], ["p_dim_h"], name="patch_dim_h", axis=0),
        helper.make_node("Gather", ["p_sh_hw", "idx_1"], ["p_dim_w"], name="patch_dim_w", axis=0),
        helper.make_node("Mul", ["p_dim_h", "p_dim_w"], ["p_dim_hw"], name="patch_dim_hw"),
        helper.make_node("Unsqueeze", ["p_dim_hw", "ax_0"], ["p_hw_1d"], name="patch_hw_1d"),
        helper.make_node("Concat", ["p_sh_bc", "p_hw_1d"], ["p_flat_sh"], name="patch_flat_sh", axis=0),
        helper.make_node("Reshape", ["patch_grid", "p_flat_sh"], ["patch_flat"], name="patch_flatten"),
        helper.make_node("Transpose", ["patch_flat"], ["patch_tokens"], name="patch_transpose", perm=[0, 2, 1]),
    ])

    # 3. Shape + Gather + Concat + Expand for cls_token ([1, 1, 192]) + Concat(axis=1) + Add(pos_embed)
    inits.append(make_fp16_init("cls_token", sd["cls_token"]))
    inits.append(make_fp16_init("pos_embed", sd["pos_embed"]))
    nodes.extend([
        helper.make_node("Shape", ["patch_tokens"], ["tok_sh"], name="tok_shape"),
        helper.make_node("Gather", ["tok_sh", "idx_0"], ["batch_dim"], name="tok_batch_dim", axis=0),
        helper.make_node("Unsqueeze", ["batch_dim", "ax_0"], ["batch_1d"], name="tok_batch_1d"),
        helper.make_node("Concat", ["batch_1d", "c_one_1d", "c_dim_1d"], ["cls_exp_sh"], name="cls_exp_shape", axis=0),
        helper.make_node("Expand", ["cls_token", "cls_exp_sh"], ["cls_exp"], name="cls_expand"),
        helper.make_node("Concat", ["cls_exp", "patch_tokens"], ["tokens_cls"], name="concat_cls_tokens", axis=1),
        helper.make_node("Add", ["tokens_cls", "pos_embed"], ["x_0"], name="add_pos_embed"),
    ])

    # 4. 12 Raw Tokens-First Transformer Blocks ([1, 197, 192])
    cur = "x_0"
    for blk in range(num_blocks):
        bp = f"b{blk}"
        # LN1 (raw opset-17+ LayerNormalization axis=-1)
        inits.append(make_fp16_init(f"{bp}_ln1_w", sd[f"blocks.{blk}.norm1.weight"]))
        inits.append(make_fp16_init(f"{bp}_ln1_b", sd[f"blocks.{blk}.norm1.bias"]))
        nodes.append(helper.make_node(
            "LayerNormalization",
            [cur, f"{bp}_ln1_w", f"{bp}_ln1_b"],
            [f"{bp}_ln1"],
            name=f"{bp}_ln1_op",
            axis=-1,
            epsilon=float(model.blocks[blk].norm1.eps),
        ))

        # Raw QKV MatMul([1, 197, 192], [192, 576]) + Add
        inits.append(make_fp16_init(f"{bp}_w_qkv", sd[f"blocks.{blk}.attn.qkv.weight"].T))
        inits.append(make_fp16_init(f"{bp}_b_qkv", sd[f"blocks.{blk}.attn.qkv.bias"]))
        nodes.extend([
            helper.make_node("MatMul", [f"{bp}_ln1", f"{bp}_w_qkv"], [f"{bp}_qkv_mm"], name=f"{bp}_mm_qkv"),
            helper.make_node("Add", [f"{bp}_qkv_mm", f"{bp}_b_qkv"], [f"{bp}_qkv"], name=f"{bp}_add_qkv"),
            # Raw 5D QKV unpack: [1, 197, 576] -> [1, 197, 3, 3, 64] -> [3, 1, 3, 197, 64] -> 3x Gather(0/1/2)
            helper.make_node("Reshape", [f"{bp}_qkv", "sh_qkv5"], [f"{bp}_qkv5"], name=f"{bp}_qkv_r5"),
            helper.make_node("Transpose", [f"{bp}_qkv5"], [f"{bp}_qkv5p"], name=f"{bp}_qkv_t5", perm=[2, 0, 3, 1, 4]),
            helper.make_node("Gather", [f"{bp}_qkv5p", "idx_0"], [f"{bp}_q"], name=f"{bp}_gather_q", axis=0),
            helper.make_node("Gather", [f"{bp}_qkv5p", "idx_1"], [f"{bp}_k"], name=f"{bp}_gather_k", axis=0),
            helper.make_node("Gather", [f"{bp}_qkv5p", "idx_2"], [f"{bp}_v"], name=f"{bp}_gather_v", axis=0),
            # Raw scaled dot-product attention
            helper.make_node("Transpose", [f"{bp}_k"], [f"{bp}_kt"], name=f"{bp}_tr_k", perm=[0, 1, 3, 2]),
            helper.make_node("MatMul", [f"{bp}_q", f"{bp}_kt"], [f"{bp}_qk_raw"], name=f"{bp}_mm_qk"),
            helper.make_node("Mul", [f"{bp}_qk_raw", "attn_scale"], [f"{bp}_qk_scaled"], name=f"{bp}_scale_qk"),
            helper.make_node("Softmax", [f"{bp}_qk_scaled"], [f"{bp}_attn"], name=f"{bp}_softmax", axis=-1),
            helper.make_node("MatMul", [f"{bp}_attn", f"{bp}_v"], [f"{bp}_ctx4d"], name=f"{bp}_mm_av"),
            helper.make_node("Transpose", [f"{bp}_ctx4d"], [f"{bp}_ctx_t"], name=f"{bp}_tr_ctx", perm=[0, 2, 1, 3]),
            helper.make_node("Reshape", [f"{bp}_ctx_t", "sh_merge"], [f"{bp}_ctx"], name=f"{bp}_rsh_ctx"),
        ])

        # Raw Proj MatMul + Add + residual Add
        inits.append(make_fp16_init(f"{bp}_w_proj", sd[f"blocks.{blk}.attn.proj.weight"].T))
        inits.append(make_fp16_init(f"{bp}_b_proj", sd[f"blocks.{blk}.attn.proj.bias"]))
        x_mid = f"{bp}_x_mid"
        nodes.extend([
            helper.make_node("MatMul", [f"{bp}_ctx", f"{bp}_w_proj"], [f"{bp}_proj_mm"], name=f"{bp}_mm_proj"),
            helper.make_node("Add", [f"{bp}_proj_mm", f"{bp}_b_proj"], [f"{bp}_proj"], name=f"{bp}_add_proj"),
            helper.make_node("Add", [cur, f"{bp}_proj"], [x_mid], name=f"{bp}_res1"),
        ])

        # Raw LN2 + MLP (FC1 MatMul + Add -> Erf-GELU -> FC2 MatMul + Add) + residual Add
        inits.append(make_fp16_init(f"{bp}_ln2_w", sd[f"blocks.{blk}.norm2.weight"]))
        inits.append(make_fp16_init(f"{bp}_ln2_b", sd[f"blocks.{blk}.norm2.bias"]))
        inits.append(make_fp16_init(f"{bp}_w_fc1", sd[f"blocks.{blk}.mlp.fc1.weight"].T))
        inits.append(make_fp16_init(f"{bp}_b_fc1", sd[f"blocks.{blk}.mlp.fc1.bias"]))
        inits.append(make_fp16_init(f"{bp}_w_fc2", sd[f"blocks.{blk}.mlp.fc2.weight"].T))
        inits.append(make_fp16_init(f"{bp}_b_fc2", sd[f"blocks.{blk}.mlp.fc2.bias"]))
        x_next = f"x_{blk + 1}"
        nodes.extend([
            helper.make_node(
                "LayerNormalization",
                [x_mid, f"{bp}_ln2_w", f"{bp}_ln2_b"],
                [f"{bp}_ln2"],
                name=f"{bp}_ln2_op",
                axis=-1,
                epsilon=float(model.blocks[blk].norm2.eps),
            ),
            helper.make_node("MatMul", [f"{bp}_ln2", f"{bp}_w_fc1"], [f"{bp}_fc1_mm"], name=f"{bp}_mm_fc1"),
            helper.make_node("Add", [f"{bp}_fc1_mm", f"{bp}_b_fc1"], [f"{bp}_fc1"], name=f"{bp}_add_fc1"),
            helper.make_node("Div", [f"{bp}_fc1", "sqrt_two"], [f"{bp}_g_in"], name=f"{bp}_gelu_div"),
            helper.make_node("Erf", [f"{bp}_g_in"], [f"{bp}_g_erf"], name=f"{bp}_gelu_erf"),
            helper.make_node("Add", [f"{bp}_g_erf", "f16_one"], [f"{bp}_g_p1"], name=f"{bp}_gelu_add1"),
            helper.make_node("Mul", [f"{bp}_fc1", f"{bp}_g_p1"], [f"{bp}_g_xp1"], name=f"{bp}_gelu_mul1"),
            helper.make_node("Mul", [f"{bp}_g_xp1", "f16_half"], [f"{bp}_mlp_act"], name=f"{bp}_gelu_mul2"),
            helper.make_node("MatMul", [f"{bp}_mlp_act", f"{bp}_w_fc2"], [f"{bp}_fc2_mm"], name=f"{bp}_mm_fc2"),
            helper.make_node("Add", [f"{bp}_fc2_mm", f"{bp}_b_fc2"], [f"{bp}_mlp_out"], name=f"{bp}_add_fc2"),
            helper.make_node("Add", [x_mid, f"{bp}_mlp_out"], [x_next], name=f"{bp}_res2"),
        ])
        cur = x_next

    # 5. Final LayerNorm -> activation Gather(axis=1, idx=0) -> [1, 192] -> Gemm(transB=1) -> [1, 1000]
    inits.append(make_fp16_init("ln_final_w", sd["norm.weight"]))
    inits.append(make_fp16_init("ln_final_b", sd["norm.bias"]))
    inits.append(make_fp16_init("head_weight", sd["head.weight"]))
    inits.append(make_fp16_init("head_bias", sd["head.bias"]))
    nodes.extend([
        helper.make_node(
            "LayerNormalization",
            [cur, "ln_final_w", "ln_final_b"],
            ["ln_final_out"],
            name="ln_final_op",
            axis=-1,
            epsilon=float(model.norm.eps),
        ),
        helper.make_node("Gather", ["ln_final_out", "idx_0"], ["cls_vec"], name="gather_cls_token", axis=1),
        helper.make_node("Gemm", ["cls_vec", "head_weight", "head_bias"], ["logits"], name="cls_head", transB=1),
    ])

    graph = helper.make_graph(
        nodes=nodes,
        name="deit_tiny_patch16_224_raw_tf_fp16",
        inputs=[helper.make_tensor_value_info("input", TensorProto.FLOAT16, [1, 3, 224, 224])],
        outputs=[helper.make_tensor_value_info("logits", TensorProto.FLOAT16, [1, num_classes])],
        initializer=inits,
    )
    onnx_model = helper.make_model(
        graph,
        ir_version=9,
        opset_imports=[helper.make_opsetid("", 20)],
    )
    onnx.checker.check_model(onnx_model)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    onnx.save(onnx_model, str(out_path))
    return onnx_model


def preprocess_image(img_path: Path, model: "torch.nn.Module") -> Tuple["torch.Tensor", "np.ndarray"]:
    from PIL import Image
    import timm

    data_cfg = timm.data.resolve_model_data_config(model)
    transform = timm.data.create_transform(**data_cfg, is_training=False)
    img = Image.open(img_path).convert("RGB")
    x_fp32 = transform(img).unsqueeze(0)  # [1, 3, 224, 224] float32
    x_fp16 = canonicalize_fp16(x_fp32.numpy(), f"input:{img_path.name}")
    return x_fp32, x_fp16


def pack_surface_4d(arr16: "np.ndarray") -> bytes:
    """Pack [1, C, H, W] FP16 tensor into canonical 64B-row-aligned ANE surface bytes."""
    import numpy as np

    assert arr16.dtype == np.dtype("<f2") and arr16.ndim == 4 and arr16.shape[0] == 1
    _, c, h, w = arr16.shape
    row_stride = ((2 * w + DMA_LINE_BYTES - 1) // DMA_LINE_BYTES) * DMA_LINE_BYTES
    plane_stride = h * row_stride
    buf = bytearray(c * plane_stride)
    flat = arr16[0]
    for ch in range(c):
        for r in range(h):
            off = ch * plane_stride + r * row_stride
            buf[off : off + 2 * w] = flat[ch, r].tobytes()
    return bytes(buf)


def cosine_sim(a: "np.ndarray", b: "np.ndarray") -> float:
    import numpy as np

    af = a.astype(np.float64).ravel()
    bf = b.astype(np.float64).ravel()
    return float(np.dot(af, bf) / (np.linalg.norm(af) * np.linalg.norm(bf)))


def topk_indices(logits: "np.ndarray", k: int = 5) -> List[int]:
    import numpy as np

    flat = logits.ravel()
    return [int(i) for i in np.argsort(-flat)[:k]]


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Export pretrained DeiT-Tiny (or ViT-Tiny) to channels-first or raw tokens-first FP16/quantized ONNX (opset 20/21)."
    )
    ap.add_argument(
        "--model",
        default="deit_tiny_patch16_224",
        help="timm model name (default: deit_tiny_patch16_224)",
    )
    ap.add_argument("--out", required=True, type=Path, help="Output .onnx path")
    ap.add_argument(
        "--layout",
        choices=("channels-first", "raw-tokens-first"),
        default="channels-first",
        help="Export graph layout: channels-first (default, M7/M8) or raw-tokens-first (unmodified [1,197,192] opset-20 ViT)",
    )
    ap.add_argument(
        "--quant",
        choices=("none", "int8", "int4", "pal4", "pal8"),
        default="none",
        help="Weight quantization/palettization for Transformer linear layers + head (default: none)",
    )
    ap.add_argument(
        "--image",
        action="append",
        type=Path,
        default=[],
        help="Optional ImageNet image(s) for PyTorch vs ORT parity check",
    )
    ap.add_argument("--labels", type=Path, default=None, help="Optional imagenet_classes.txt path")
    ap.add_argument(
        "--dump-inputs-dir",
        type=Path,
        default=None,
        help="Optional dir to save FP16 ANE surface .bin and reference .npy files",
    )
    args = ap.parse_args()

    if args.layout == "raw-tokens-first" and args.quant != "none":
        ap.error("--layout raw-tokens-first currently supports --quant none (FP16) only")

    import numpy as np
    import onnxruntime as ort
    import timm
    import torch

    print(f"Loading pretrained timm model '{args.model}' (layout={args.layout}, quant={args.quant})...")
    model = timm.create_model(args.model, pretrained=True).eval()
    if args.layout == "channels-first":
        patch_diff = verify_patchify_equivalence(model)
        print(f"[OK] 4-stage Conv(2x2, s=2) patchify FP32 max_abs_diff vs patch_embed.proj = {patch_diff:.3e}")
        onnx_model = export_deit_tiny_onnx(model, args.out, quant=args.quant)
    else:
        onnx_model = export_deit_tiny_raw_tokens_first_onnx(model, args.out)
    op_counts: dict[str, int] = {}
    for nd in onnx_model.graph.node:
        op_counts[nd.op_type] = op_counts.get(nd.op_type, 0) + 1
    size_mb = args.out.stat().st_size / (1024 * 1024)
    print(f"[OK] Exported {args.out} ({size_mb:.2f} MiB, {len(onnx_model.graph.node)} nodes, {len(onnx_model.graph.initializer)} initializers)")
    print(f"     Op counts: {dict(sorted(op_counts.items()))}")

    labels = None
    if args.labels is not None and args.labels.exists():
        labels = [line.strip() for line in args.labels.read_text().splitlines()]

    def fmt_label(idx: int) -> str:
        return f"{idx} ({labels[idx]})" if labels and idx < len(labels) else str(idx)

    if args.image:
        opts = ort.SessionOptions()
        opts.log_severity_level = 3
        sess = ort.InferenceSession(str(args.out), sess_options=opts, providers=["CPUExecutionProvider"])
        model_fp16 = copy.deepcopy(model).half()

        if args.dump_inputs_dir is not None:
            args.dump_inputs_dir.mkdir(parents=True, exist_ok=True)

        for img_path in args.image:
            x_fp32, x_fp16 = preprocess_image(img_path, model)
            with torch.no_grad():
                pt32 = model(x_fp32).numpy().astype(np.float32)
                pt32_from_f16 = model(torch.from_numpy(x_fp16.astype(np.float32))).numpy().astype(np.float32)
                pt16 = model_fp16(torch.from_numpy(x_fp16)).numpy().astype(np.float32)
            ort16 = np.asarray(sess.run(None, {"input": x_fp16})[0], dtype="<f2")
            ort16_f32 = ort16.astype(np.float32)

            top5_pt32 = topk_indices(pt32, 5)
            top5_pt16 = topk_indices(pt16, 5)
            top5_ort16 = topk_indices(ort16_f32, 5)

            print(f"\n=== Image: {img_path.name} ===")
            print(f"  PyTorch FP32 (fp32 in): Top-1={fmt_label(top5_pt32[0])} logit={pt32[0, top5_pt32[0]]:.4f}, Top-5={top5_pt32}")
            print(f"  PyTorch FP16 (fp16 in): Top-1={fmt_label(top5_pt16[0])} logit={pt16[0, top5_pt16[0]]:.4f}, Top-5={top5_pt16}")
            print(f"  ORT     FP16 (fp16 in): Top-1={fmt_label(top5_ort16[0])} logit={ort16_f32[0, top5_ort16[0]]:.4f}, Top-5={top5_ort16}")
            print(f"  ORT FP16 vs PT FP32: max_abs={np.max(np.abs(ort16_f32 - pt32)):.5f}, rmse={np.sqrt(np.mean((ort16_f32 - pt32)**2)):.5f}, cos={cosine_sim(ort16_f32, pt32):.6f}")
            print(f"  ORT FP16 vs PT FP32 (same fp16 in): max_abs={np.max(np.abs(ort16_f32 - pt32_from_f16)):.5f}, cos={cosine_sim(ort16_f32, pt32_from_f16):.6f}")
            print(f"  ORT FP16 vs PT FP16: max_abs={np.max(np.abs(ort16_f32 - pt16)):.5f}, rmse={np.sqrt(np.mean((ort16_f32 - pt16)**2)):.5f}, cos={cosine_sim(ort16_f32, pt16):.6f}")

            if args.dump_inputs_dir is not None:
                stem = img_path.stem
                (args.dump_inputs_dir / f"{stem}_input.bin").write_bytes(pack_surface_4d(x_fp16))
                np.save(args.dump_inputs_dir / f"{stem}_input_fp16.npy", x_fp16)
                np.save(args.dump_inputs_dir / f"{stem}_pt32.npy", pt32)
                np.save(args.dump_inputs_dir / f"{stem}_pt16.npy", pt16)
                np.save(args.dump_inputs_dir / f"{stem}_ort16.npy", ort16)


if __name__ == "__main__":
    main()
