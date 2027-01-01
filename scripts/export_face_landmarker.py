#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Export pretrained MediaPipe 478-Point 3D Face Landmarker to opset-20 FP16 ONNX.

Downloads the open-license pretrained MediaPipe 478-point 3D Face Landmarker
(`t9749/mediapipe-face-landmarker-onnx`, `face_landmarks_detector.onnx`, Apache-2.0)
from HuggingFace Hub, fixes static N=1 input/output shapes:
  - Input:  `input_12` `[1, 256, 256, 3]` (NHWC RGB in `[0, 1]`)
  - Output: `Identity`   `[1, 1, 1, 1434]` (478 3D facial landmarks `(x, y, z)` in `[0, 256]`)
  - Output: `Identity_1` `[1, 1, 1, 1]`    (face presence logit)
  - Output: `Identity_2` `[1, 1]`          (refined landmark confidence score)
and converts FLOAT32 weights/I/O to canonical FP16 (`-0.0 -> +0.0`) at opset 20 with
ZERO architectural or graph-topology rewrites.

Native M18 face/landmark operators exercised in the compiled graph:
  - 69x `PRelu` (BlazeBlock parametric ReLU activations across all encoder/refinement stages)
  - 106x `Conv` + 34x `Add` + 6x `MaxPool` + 3x `Pad` + 3x `Reshape` + 1x `Sigmoid`
    + 1x `Transpose` (223 ONNX nodes)

Example:
  python3 scripts/export_face_landmarker.py \\
    --out /tmp/m18_facelm/face_landmarker_fp16.onnx \\
    --image portrait.jpg:0.25,0.05,0.75,0.45 \\
    --image business_person.png:0.30,0.05,0.70,0.38 \\
    --dump-inputs-dir /tmp/m18_facelm/inputs/
  vane compile-onnx --target h17 --partition auto \\
    --model /tmp/m18_facelm/face_landmarker_fp16.onnx \\
    --out-dir /tmp/m18_facelm/h17/
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
from typing import TYPE_CHECKING, List, Optional, Sequence, Tuple

if TYPE_CHECKING:
    import numpy as np

DEFAULT_REPO_ID = "t9749/mediapipe-face-landmarker-onnx"
DEFAULT_FILENAME = "face_landmarks_detector.onnx"
DEFAULT_REVISION = "5c3cc92b90fe"
EXPECTED_MODEL_SHA256 = "3cdfb2d9d9b3cfea1420e399e4a580b020083f91440ca68d3682bd0f2626a2e3"
DMA_LINE_BYTES = 64
# MediaPipe FaceMesh outer eye corner landmark indices for Inter-Ocular Distance (IOD) NME.
LEFT_EYE_OUTER_IDX = 33
RIGHT_EYE_OUTER_IDX = 263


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


INPUT_SHAPES = [[1, 256, 256, 3]]
OUTPUT_SHAPES = [[1, 1, 1, 1434], [1, 1, 1, 1], [1, 1]]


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
    """Pack a [1, D1, D2, D3] FP16 tensor into canonical 64B row-aligned ANE surface bytes."""
    arr16 = canonicalize_fp16(arr, "input")
    if arr16.ndim != 4 or arr16.shape[0] != 1:
        raise ValueError(f"Expected 4D [1, D1, D2, D3] input, got {arr16.shape}")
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
    """Convert pretrained MediaPipe Face Landmarker FP32 ONNX to static N=1 opset-20 FP16."""
    import onnx
    from onnx import TensorProto, numpy_helper

    m = onnx.load(str(src_path))

    def _cast_tensor(t: TensorProto) -> None:
        if t.data_type == TensorProto.FLOAT:
            arr = numpy_helper.to_array(t)
            arr16 = canonicalize_fp16(arr, t.name or "<const>")
            t.CopyFrom(numpy_helper.from_array(arr16, name=t.name))

    for init in m.graph.initializer:
        _cast_tensor(init)

    for n in m.graph.node:
        if n.op_type == "Constant":
            for a in n.attribute:
                if a.name == "value" and a.t.data_type == TensorProto.FLOAT:
                    _cast_tensor(a.t)
        elif n.op_type == "Cast":
            for a in n.attribute:
                if a.name == "to" and a.i == TensorProto.FLOAT:
                    a.i = TensorProto.FLOAT16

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


def parse_image_spec(spec: str) -> Tuple[Path, Optional[Tuple[float, float, float, float]]]:
    """Parse `path[:x0,y0,x1,y1]` CLI image specification."""
    if Path(spec).exists():
        return Path(spec), None
    if ":" in spec:
        p_str, box_str = spec.rsplit(":", 1)
        if not p_str:
            raise argparse.ArgumentTypeError(
                f"Invalid --image spec {spec!r}: missing image path before ':'"
            )
        raw_parts = box_str.split(",")
        if len(raw_parts) != 4:
            raise argparse.ArgumentTypeError(
                f"Invalid --image crop box in {spec!r}: expected 4 comma-separated floats "
                f"'path:x0,y0,x1,y1', got {len(raw_parts)} field(s)"
            )
        try:
            x0, y0, x1, y1 = (float(v) for v in raw_parts)
        except ValueError as exc:
            raise argparse.ArgumentTypeError(
                f"Invalid --image crop box in {spec!r}: non-numeric coordinate ({exc})"
            ) from exc
        if not all(math.isfinite(v) for v in (x0, y0, x1, y1)) or not (
            0.0 <= x0 < x1 <= 1.0 and 0.0 <= y0 < y1 <= 1.0
        ):
            raise argparse.ArgumentTypeError(
                f"Invalid --image crop box in {spec!r}: expected finite floats with "
                "0 <= x0 < x1 <= 1 and 0 <= y0 < y1 <= 1"
            )
        return Path(p_str), (x0, y0, x1, y1)
    return Path(spec), None


def load_face_nhwc(
    image_path: Optional[Path],
    crop_box: Optional[Tuple[float, float, float, float]] = None,
) -> Tuple[np.ndarray, str]:
    """Load and crop/resize a face RGB image to [1, 256, 256, 3] float32 in [0, 1]."""
    import numpy as np

    if image_path is None:
        yy, xx = np.mgrid[0:256, 0:256].astype(np.float32) / 255.0
        oval = ((xx - 0.5) ** 2 / 0.28**2 + (yy - 0.5) ** 2 / 0.36**2) < 1.0
        img = np.full((256, 256, 3), 0.25, dtype=np.float32)
        img[oval] = [0.76, 0.58, 0.48]
        return img[None], "synthetic_face"

    from PIL import Image

    raw_bytes = image_path.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    im = Image.open(image_path).convert("RGB")
    w, h = im.size
    if crop_box is not None:
        x0, y0, x1, y1 = crop_box
        crop = im.crop((int(x0 * w), int(y0 * h), int(x1 * w), int(y1 * h)))
    else:
        side = min(w, h)
        left = (w - side) // 2
        top = (h - side) // 2
        crop = im.crop((left, top, left + side, top + side))
    crop = crop.resize((256, 256), Image.Resampling.BILINEAR)
    arr_nhwc = (np.asarray(crop, dtype=np.float32) / 255.0)[None].astype(np.float32)
    return arr_nhwc, f"{image_path.stem} (sha256={sha[:16]})"


def landmark_metrics(a_outs: Sequence[np.ndarray], b_outs: Sequence[np.ndarray]) -> dict:
    import numpy as np

    lm_a = a_outs[0].astype(np.float32).reshape(478, 3)
    lm_b = b_outs[0].astype(np.float32).reshape(478, 3)
    diff = np.abs(lm_a - lm_b)
    af = lm_a.ravel()
    bf = lm_b.ravel()
    cos = float(np.dot(af, bf) / (np.linalg.norm(af) * np.linalg.norm(bf) + 1e-12))
    err_2d = np.linalg.norm(lm_a[:, :2] - lm_b[:, :2], axis=1)
    iod = float(np.linalg.norm(lm_b[LEFT_EYE_OUTER_IDX, :2] - lm_b[RIGHT_EYE_OUTER_IDX, :2]))
    nme_iod = float(np.mean(err_2d) / max(iod, 1e-6))
    score_a = float(a_outs[1].astype(np.float32).ravel()[0])
    score_b = float(b_outs[1].astype(np.float32).ravel()[0])
    return {
        "cos": cos,
        "max_abs": float(np.max(diff)),
        "rmse": float(np.sqrt(np.mean(diff * diff))),
        "mean_2d_px_err": float(np.mean(err_2d)),
        "max_2d_px_err": float(np.max(err_2d)),
        "iod_px": iod,
        "nme_iod_pct": 100.0 * nme_iod,
        "score_a": score_a,
        "score_b": score_b,
        "score_abs_diff": abs(score_a - score_b),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Export pretrained MediaPipe 478-Point 3D Face Landmarker to opset-20 FP16 ONNX."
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
    ap.add_argument(
        "--image",
        type=parse_image_spec,
        action="append",
        default=[],
        help="Face image spec `path[:x0,y0,x1,y1]` for verification/dumping",
    )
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

        specs: List[Tuple[Optional[Path], Optional[Tuple[float, float, float, float]]]] = (
            list(args.image) if args.image else [(None, None)]
        )
        stems = unique_sample_stems(
            [imp.stem if imp is not None else "synthetic_face" for imp, _ in specs]
        )
        if args.dump_inputs_dir is not None:
            args.dump_inputs_dir.mkdir(parents=True, exist_ok=True)

        summary = []
        for idx, ((imp, crop_box), stem) in enumerate(zip(specs, stems)):
            x32, label = load_face_nhwc(imp, crop_box)
            x16 = canonicalize_fp16(x32, f"input_{idx}")
            y32 = s32.run(None, {in_name: x32})
            y16 = s16.run(None, {in_name: x16})
            m = landmark_metrics(y16, y32)
            print(
                f"  [{idx}] {label}: ORT FP16 vs FP32 cos={m['cos']:.6f}, rmse={m['rmse']:.4f}px, "
                f"mean_2d={m['mean_2d_px_err']:.4f}px (NME_IOD={m['nme_iod_pct']:.4f}%), "
                f"score={m['score_a']:.3f} vs {m['score_b']:.3f}"
            )
            if args.dump_inputs_dir is not None:
                (args.dump_inputs_dir / f"{stem}_in.bin").write_bytes(pack_surface_4d(x16))
                for oi, (o32, o16) in enumerate(zip(y32, y16)):
                    np.save(args.dump_inputs_dir / f"{stem}_ort_fp32_out{oi}.npy", o32.astype(np.float32))
                    np.save(args.dump_inputs_dir / f"{stem}_ort_fp16_out{oi}.npy", o16.astype(np.float32))
            summary.append({"name": stem, "label": label, "crop_box": crop_box, "ort_fp16_vs_fp32": m})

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
