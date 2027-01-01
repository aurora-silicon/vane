#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Export pretrained MediaPipe Selfie Segmentation (256x256 UNet) to opset-20 FP16 ONNX.

Downloads the official open-license pretrained MediaPipe Selfie Segmentation model
(`onnx-community/mediapipe_selfie_segmentation`, Apache-2.0) from HuggingFace Hub,
fixes static N=1 input/output shapes `[1, 3, 256, 256] -> [1, 1, 256, 256]`, upgrades
opset-11 `ReduceMean` `axes` attributes to opset-20 INT64 `axes` inputs, and converts
FLOAT32 weights/I/O to canonical FP16 (`-0.0 -> +0.0`, keeping `Resize` FLOAT32 `scales`
intact) with ZERO architectural or graph-topology rewrites.

Native M18 dense-prediction operators exercised in the compiled graph:
  - 3x `Resize` (bilinear 2x, `half_pixel`, PyTorch `cubic_coeff_a=-0.75`)
  - 1x `ConvTranspose` (2x2 stride-2 decoder upsampling)
  - 3x skip `Concat` + 54x `Conv` + 14x `Add` + 11x `HardSwish` + 10x `ReduceMean`
    + 11x `Sigmoid` + 22x `Relu` + 10x `Mul` + 3x `Shape` + 3x `Slice` (145 ONNX nodes)

Example:
  python3 scripts/export_selfie_segmentation.py \\
    --out /tmp/m18_selfie/selfie_seg_fp16.onnx \\
    --image portrait.jpg --image business_person.png \\
    --dump-inputs-dir /tmp/m18_selfie/inputs/
  vane compile-onnx --target h17 --partition auto \\
    --model /tmp/m18_selfie/selfie_seg_fp16.onnx \\
    --out-dir /tmp/m18_selfie/h17/
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import TYPE_CHECKING, List, Optional, Sequence, Tuple

if TYPE_CHECKING:
    import numpy as np

DEFAULT_REPO_ID = "onnx-community/mediapipe_selfie_segmentation"
DEFAULT_FILENAME = "onnx/model.onnx"
DEFAULT_REVISION = "be49485c8e02"
EXPECTED_MODEL_SHA256 = "3241ac4ad8aa35bdaf33946776db29f7c283a413aa0b0dacb9483594b4531aad"
DMA_LINE_BYTES = 64


def verify_model_sha256(path: Path, expected_sha256: Optional[str]) -> str:
    """Compute file SHA-256 and fail closed if `expected_sha256` does not match."""
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if expected_sha256 is not None and actual != expected_sha256.lower():
        raise ValueError(
            f"Downloaded model {path} SHA-256 mismatch: got {actual}, expected {expected_sha256.lower()}"
        )
    return actual


def unique_sample_stems(raw_stems: Sequence[str]) -> List[str]:
    """Return collision-free output stems, appending `_{idx}` when duplicate stems occur."""
    counts: dict[str, int] = {}
    for s in raw_stems:
        counts[s] = counts.get(s, 0) + 1
    used: set[str] = set()
    out: List[str] = []
    for idx, s in enumerate(raw_stems):
        cand = s if counts[s] == 1 and s not in used else f"{s}_{idx}"
        suffix = idx
        while cand in used:
            suffix += 1
            cand = f"{s}_{suffix}"
        used.add(cand)
        out.append(cand)
    return out


def _align_up(n: int, align: int = DMA_LINE_BYTES) -> int:
    return ((n + align - 1) // align) * align


INPUT_SHAPES = [[1, 3, 256, 256]]
OUTPUT_SHAPES = [[1, 1, 256, 256]]


def canonicalize_fp16(arr: np.ndarray, name: str) -> np.ndarray:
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


def pack_surface_4d(arr: np.ndarray) -> bytes:
    """Pack a [1, C, H, W] FP16 tensor into canonical 64B row-aligned ANE surface bytes."""
    arr16 = canonicalize_fp16(arr, "input")
    if arr16.ndim != 4 or arr16.shape[0] != 1:
        raise ValueError(f"Expected [1, C, H, W] input, got {arr16.shape}")
    _, c, h, w = arr16.shape
    row_stride = _align_up(2 * w)
    plane_stride = h * row_stride
    buf = bytearray(c * plane_stride)
    for ch in range(c):
        for r in range(h):
            off = ch * plane_stride + r * row_stride
            buf[off : off + 2 * w] = arr16[0, ch, r].tobytes()
    return bytes(buf)


def convert_to_opset20_fp16(src_path: Path) -> "onnx.ModelProto":
    """Convert pretrained Selfie Segmentation FP32 ONNX to static N=1 opset-20 FP16."""
    import numpy as np
    import onnx
    from onnx import TensorProto, numpy_helper

    m = onnx.load(str(src_path))

    # Preserve FLOAT32 Resize roi/scales inputs per ONNX spec.
    keep_f32 = set()
    for n in m.graph.node:
        if n.op_type == "Resize":
            if len(n.input) >= 2 and n.input[1]:
                keep_f32.add(n.input[1])
            if len(n.input) >= 3 and n.input[2]:
                keep_f32.add(n.input[2])

    def _cast_tensor(t: TensorProto) -> None:
        if t.data_type == TensorProto.FLOAT and t.name not in keep_f32:
            arr = numpy_helper.to_array(t)
            arr16 = canonicalize_fp16(arr, t.name or "<const>")
            t.CopyFrom(numpy_helper.from_array(arr16, name=t.name))

    for init in m.graph.initializer:
        _cast_tensor(init)

    for i, n in enumerate(m.graph.node):
        if n.op_type == "Constant" and n.output[0] not in keep_f32:
            for a in n.attribute:
                if a.name == "value" and a.t.data_type == TensorProto.FLOAT:
                    _cast_tensor(a.t)
        elif n.op_type == "Cast":
            for a in n.attribute:
                if a.name == "to" and a.i == TensorProto.FLOAT:
                    a.i = TensorProto.FLOAT16
        elif n.op_type in ("ReduceMean", "Unsqueeze", "Squeeze"):
            axes = None
            keep_attrs = []
            for a in n.attribute:
                if a.name == "axes":
                    axes = list(a.ints)
                else:
                    keep_attrs.append(a)
            if axes is not None and len(n.input) == 1:
                axes_name = f"__opset20_axes_{i}"
                m.graph.initializer.append(
                    numpy_helper.from_array(np.array(axes, dtype=np.int64), name=axes_name)
                )
                n.input.append(axes_name)
                n.ClearField("attribute")
                n.attribute.extend(keep_attrs)

    for vi in list(m.graph.input) + list(m.graph.output) + list(m.graph.value_info):
        if vi.type.tensor_type.elem_type == TensorProto.FLOAT:
            vi.type.tensor_type.elem_type = TensorProto.FLOAT16

    if len(m.graph.input) != len(INPUT_SHAPES):
        raise ValueError(
            f"Expected {len(INPUT_SHAPES)} graph input(s), got {len(m.graph.input)}"
        )
    if len(m.graph.output) != len(OUTPUT_SHAPES):
        raise ValueError(
            f"Expected {len(OUTPUT_SHAPES)} graph output(s), got {len(m.graph.output)}"
        )

    for vi, shape in zip(m.graph.input, INPUT_SHAPES):
        vi.type.tensor_type.shape.ClearField("dim")
        for d in shape:
            vi.type.tensor_type.shape.dim.add().dim_value = d

    for vi, shape in zip(m.graph.output, OUTPUT_SHAPES):
        vi.type.tensor_type.shape.ClearField("dim")
        for d in shape:
            vi.type.tensor_type.shape.dim.add().dim_value = d

    m.ClearField("opset_import")
    op = m.opset_import.add()
    op.domain = ""
    op.version = 20
    m.ir_version = 9
    return m


def load_portrait_nchw(image_path: Optional[Path]) -> Tuple[np.ndarray, str]:
    """Load and center-crop/resize an RGB image to [1, 3, 256, 256] float32 in [0, 1]."""
    import numpy as np

    if image_path is None:
        yy, xx = np.mgrid[0:256, 0:256].astype(np.float32) / 255.0
        img = np.stack(
            [
                0.25 + 0.5 * np.exp(-((xx - 0.5) ** 2 + (yy - 0.4) ** 2) / 0.08),
                0.20 + 0.4 * np.exp(-((xx - 0.5) ** 2 + (yy - 0.5) ** 2) / 0.12),
                0.30 + 0.3 * np.sin(np.pi * xx) * np.cos(np.pi * yy),
            ],
            axis=0,
        )
        return np.clip(img, 0.0, 1.0).astype(np.float32)[None], "synthetic_portrait"

    from PIL import Image

    raw_bytes = image_path.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    im = Image.open(image_path).convert("RGB")
    w, h = im.size
    side = min(w, h)
    left = (w - side) // 2
    top = max(0, (h - side) // 4)
    crop = im.crop((left, top, left + side, top + side)).resize((256, 256), Image.Resampling.BILINEAR)
    arr_hwc = np.asarray(crop, dtype=np.float32) / 255.0
    arr_nchw = np.transpose(arr_hwc, (2, 0, 1))[None].astype(np.float32)
    return arr_nchw, f"{image_path.stem} (sha256={sha[:16]})"


def mask_metrics(a: np.ndarray, b: np.ndarray) -> dict:
    import numpy as np

    af = a.astype(np.float32).ravel()
    bf = b.astype(np.float32).ravel()
    diff = np.abs(af - bf)
    cos = float(np.dot(af, bf) / (np.linalg.norm(af) * np.linalg.norm(bf) + 1e-12))
    ma = af > 0.5
    mb = bf > 0.5
    inter = int(np.sum(ma & mb))
    union = int(np.sum(ma | mb))
    iou = float(inter / union) if union > 0 else 1.0
    dice = float(2 * inter / (int(np.sum(ma)) + int(np.sum(mb)))) if (int(np.sum(ma)) + int(np.sum(mb))) > 0 else 1.0
    return {
        "cos": cos,
        "max_abs": float(np.max(diff)),
        "rmse": float(np.sqrt(np.mean(diff * diff))),
        "iou": iou,
        "dice": dice,
        "fg_frac_a": float(np.mean(ma)),
        "fg_frac_b": float(np.mean(mb)),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Export pretrained MediaPipe Selfie Segmentation (256x256 UNet) to opset-20 FP16 ONNX."
    )
    ap.add_argument("--out", type=Path, required=True, help="Output FP16 ONNX path")
    ap.add_argument("--repo-id", default=DEFAULT_REPO_ID, help=f"HuggingFace repo id (default: {DEFAULT_REPO_ID})")
    ap.add_argument("--filename", default=DEFAULT_FILENAME, help=f"ONNX path inside repo (default: {DEFAULT_FILENAME})")
    ap.add_argument("--revision", default=DEFAULT_REVISION, help=f"Pinned HF git revision (default: {DEFAULT_REVISION})")
    ap.add_argument(
        "--expected-sha256",
        default=None,
        help="Expected SHA-256 of downloaded ONNX (defaults to pinned digest for default repo/revision)",
    )
    ap.add_argument("--cache-dir", type=Path, default=None, help="Optional HuggingFace download cache directory")
    ap.add_argument("--image", type=Path, action="append", default=[], help="Portrait image(s) for verification/dumping")
    ap.add_argument("--dump-inputs-dir", type=Path, default=None, help="Directory for canonical ANE .bin inputs & refs")
    ap.add_argument("--skip-verify", action="store_true", help="Skip ORT FP32 vs ORT FP16 verification")
    args = ap.parse_args(argv)

    import onnx
    from huggingface_hub import hf_hub_download

    src_path = Path(
        hf_hub_download(
            repo_id=args.repo_id,
            filename=args.filename,
            revision=args.revision,
            cache_dir=str(args.cache_dir) if args.cache_dir else None,
        )
    )
    expected_sha256 = args.expected_sha256
    if (
        expected_sha256 is None
        and args.repo_id == DEFAULT_REPO_ID
        and args.filename == DEFAULT_FILENAME
        and args.revision == DEFAULT_REVISION
    ):
        expected_sha256 = EXPECTED_MODEL_SHA256
    verify_model_sha256(src_path, expected_sha256)
    model_fp16 = convert_to_opset20_fp16(src_path)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    onnx.save(model_fp16, str(args.out))

    op_counts = {}
    for n in model_fp16.graph.node:
        op_counts[n.op_type] = op_counts.get(n.op_type, 0) + 1
    out_sha = hashlib.sha256(args.out.read_bytes()).hexdigest()
    print(
        f"Exported {args.out} ({args.out.stat().st_size} B, sha256={out_sha[:16]}, "
        f"nodes={len(model_fp16.graph.node)}, inits={len(model_fp16.graph.initializer)})"
    )
    print(f"  ops: {dict(sorted(op_counts.items()))}")

    if not args.skip_verify or args.dump_inputs_dir is not None:
        import numpy as np
        import onnxruntime as ort

        s32 = ort.InferenceSession(str(src_path), providers=["CPUExecutionProvider"])
        s16 = ort.InferenceSession(str(args.out), providers=["CPUExecutionProvider"])
        in_name = s16.get_inputs()[0].name

        img_list: List[Optional[Path]] = list(args.image) if args.image else [None]
        stems = unique_sample_stems(
            [imp.stem if imp is not None else "synthetic_portrait" for imp in img_list]
        )
        if args.dump_inputs_dir is not None:
            args.dump_inputs_dir.mkdir(parents=True, exist_ok=True)

        summary = []
        for idx, (imp, stem) in enumerate(zip(img_list, stems)):
            x32, label = load_portrait_nchw(imp)
            x16 = canonicalize_fp16(x32, f"input_{idx}")
            y32 = s32.run(None, {in_name: x32})[0]
            y16 = s16.run(None, {in_name: x16})[0]
            m = mask_metrics(y16, y32)
            print(
                f"  [{idx}] {label}: ORT FP16 vs FP32 cos={m['cos']:.6f}, rmse={m['rmse']:.6g}, "
                f"max_abs={m['max_abs']:.6g}, IoU={m['iou']:.6f}, Dice={m['dice']:.6f}, "
                f"fg={m['fg_frac_b']:.3f}"
            )
            if args.dump_inputs_dir is not None:
                (args.dump_inputs_dir / f"{stem}_in.bin").write_bytes(pack_surface_4d(x16))
                np.save(args.dump_inputs_dir / f"{stem}_ort_fp32.npy", y32.astype(np.float32))
                np.save(args.dump_inputs_dir / f"{stem}_ort_fp16.npy", y16.astype(np.float32))
            summary.append({"name": stem, "label": label, "ort_fp16_vs_fp32": m})

        if args.dump_inputs_dir is not None:
            (args.dump_inputs_dir / "export_summary.json").write_text(
                json.dumps(
                    {
                        "repo_id": args.repo_id,
                        "revision": args.revision,
                        "filename": args.filename,
                        "onnx_bytes": args.out.stat().st_size,
                        "onnx_sha256": out_sha,
                        "nodes": len(model_fp16.graph.node),
                        "initializers": len(model_fp16.graph.initializer),
                        "op_counts": dict(sorted(op_counts.items())),
                        "samples": summary,
                    },
                    indent=2,
                )
            )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
