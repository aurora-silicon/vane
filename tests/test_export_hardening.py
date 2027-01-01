#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for export script hardening (FP16 fail-closed, norm eps flooring,
Kokoro Sqrt folding, MediaPipe I/O arity checks, and Parakeet zip/YAML parsing).

Run: python3 -m unittest -v tests/test_export_hardening.py
"""

from __future__ import annotations

import io
import math
import pickle
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
sys.path.insert(0, str(REPO_ROOT / "tests"))

import export_face_landmarker as efl  # noqa: E402
import export_kokoro as ek  # noqa: E402
import export_llm_decoder as eld  # noqa: E402
import export_moonshine as em  # noqa: E402
import export_parakeet as ep  # noqa: E402
import export_selfie_segmentation as ess  # noqa: E402
import export_whisper as ew  # noqa: E402
from _export_common import SafetensorsStore  # noqa: E402

try:
    import onnx  # type: ignore
    from onnx import TensorProto, helper, numpy_helper  # type: ignore
except ImportError:  # pragma: no cover - depends on the environment
    onnx = None

try:
    import onnxruntime as ort  # type: ignore
except ImportError:  # pragma: no cover - depends on the environment
    ort = None


def _make_torch_zip_ckpt(entries: list[tuple[str, str, int, tuple[int, ...], tuple[int, ...], bytes]]) -> bytes:
    """Build a minimal PyTorch zip checkpoint readable by `ep._TorchZipStore`.

    Each entry is `(tensor_name, storage_type, storage_offset, size, stride, raw_bytes)`.
    """
    state_dict: dict = {}
    storage_blobs: dict[str, bytes] = {}
    for idx, (name, st_type, offset, size, stride, raw_bytes) in enumerate(entries):
        key = str(idx)
        storage_blobs[key] = raw_bytes
        itemsize = ep._TORCH_STORAGE_TYPES[st_type][0].itemsize
        n_elems = len(raw_bytes) // itemsize
        state_dict[name] = (st_type, key, n_elems, offset, size, stride)

    def _encode_ckpt_pickle() -> bytes:
        # Protocol 2 pickle of OrderedDict([(name, _rebuild_tensor_v2(BINPERSID, offset, size, stride)), ...])
        out = bytearray()
        out += b"\x80\x02"  # PROTO 2
        out += b"ccollections\nOrderedDict\n"
        out += b")R"  # empty OrderedDict
        out += b"("  # MARK for setitems
        for name, (st_type, key, n_elems, offset, size, stride) in state_dict.items():
            out += pickle.dumps(name, protocol=2)[2:-1]
            out += b"ctorch._utils\n_rebuild_tensor_v2\n"
            out += b"("  # MARK args
            # Persistent storage tuple: ("storage", torch.<st_type>, key, "cpu", n_elems)
            out += b"("
            out += pickle.dumps("storage", protocol=2)[2:-1]
            out += f"ctorch\n{st_type}\n".encode("ascii")
            out += pickle.dumps(key, protocol=2)[2:-1]
            out += pickle.dumps("cpu", protocol=2)[2:-1]
            out += pickle.dumps(n_elems, protocol=2)[2:-1]
            out += b"tQ"  # TUPLE, BINPERSID
            out += pickle.dumps(offset, protocol=2)[2:-1]
            out += pickle.dumps(size, protocol=2)[2:-1]
            out += pickle.dumps(stride, protocol=2)[2:-1]
            out += b"tR"  # TUPLE, REDUCE
        out += b"u."  # SETITEMS, STOP
        return bytes(out)

    zip_buf = io.BytesIO()
    with zipfile.ZipFile(zip_buf, "w") as zf:
        zf.writestr("archive/data.pkl", _encode_ckpt_pickle())
        for key, blob in storage_blobs.items():
            zf.writestr(f"archive/data/{key}", blob)
    return zip_buf.getvalue()


class CanonicalizeFp16FailClosedTest(unittest.TestCase):
    """S-1: vision/TTS exporters must fail closed on NaN, +-Inf, and FP16 overflow."""

    EXPORTERS = (
        ("export_face_landmarker", efl.canonicalize_fp16),
        ("export_selfie_segmentation", ess.canonicalize_fp16),
        ("export_kokoro", ek.canonicalize_fp16),
    )

    def test_rejects_inf_nan_and_fp16_overflow(self) -> None:
        bad_inputs = (
            ("pos_inf", np.array([1.0, np.inf], dtype=np.float32)),
            ("neg_inf", np.array([-np.inf, 0.0], dtype=np.float32)),
            ("nan", np.array([np.nan], dtype=np.float32)),
            ("pos_overflow_70000", np.array([70000.0], dtype=np.float32)),
            ("neg_overflow_70000", np.array([-70000.0], dtype=np.float32)),
            ("exact_overflow_65520", np.array([65520.0], dtype=np.float32)),
        )
        for mod_name, fn in self.EXPORTERS:
            for case_name, arr in bad_inputs:
                with self.subTest(exporter=mod_name, case=case_name):
                    with self.assertRaises(ValueError):
                        fn(arr, "w")

    def test_accepts_finite_in_range_and_canonicalizes_neg_zero(self) -> None:
        arr = np.array([-65504.0, -0.0, 0.0, 1.5, 65504.0], dtype=np.float32)
        for mod_name, fn in self.EXPORTERS:
            with self.subTest(exporter=mod_name):
                out = fn(arr, "w")
                self.assertEqual(out.dtype, np.dtype("<f2"))
                self.assertTrue(np.all(np.isfinite(out)))
                u16 = out.view(np.uint16)
                self.assertFalse(np.any(u16 == 0x8000))
                self.assertEqual(int(u16[1]), 0x0000)
                self.assertEqual(float(out[0]), -65504.0)
                self.assertEqual(float(out[-1]), 65504.0)


class NormEpsilonFloorTest(unittest.TestCase):
    """S-2: rms_norm_eps / ln_eps validation and safe FP16 2^-24 flooring."""

    def test_prescaled_eps_helpers_floor_and_validate(self) -> None:
        min_f16 = float(np.float16(2.0 ** -24))
        for label, fn in (
            ("llm", eld._prescaled_rms_eps),
            ("whisper", ew._prescaled_ln_eps),
            ("moonshine", em._prescaled_ln_eps),
            ("parakeet", ep._prescaled_ln_eps),
        ):
            with self.subTest(helper=label):
                self.assertEqual(fn(1e-8, 1.0), min_f16)
                self.assertEqual(fn(1e-6, 1.0 / 128.0), min_f16)
                self.assertGreater(fn(1e-5, 1.0), min_f16)
                for bad_eps in (0.0, -1e-5, float("nan"), float("inf")):
                    with self.assertRaises(ValueError):
                        fn(bad_eps, 1.0)
                for bad_pre in (0.0, -0.5, float("nan"), float("inf")):
                    with self.assertRaises(ValueError):
                        fn(1e-5, bad_pre)

    def test_llm_decoder_rejects_invalid_rms_norm_eps(self) -> None:
        from test_export_llm_decoder import make_model_dir, qwen3_config

        for bad_eps in (0.0, -1e-6, float("nan"), float("inf")):
            with self.subTest(eps=bad_eps), tempfile.TemporaryDirectory() as tmp:
                d = make_model_dir(Path(tmp), qwen3_config(rms_norm_eps=bad_eps))
                with self.assertRaisesRegex(ValueError, "rms_norm_eps"):
                    eld.load_decoder_config(d)

    @unittest.skipIf(onnx is None, "onnx not installed")
    def test_llm_decoder_tiny_rms_eps_is_floored_in_prefill_decode_and_final_norm(self) -> None:
        from test_export_llm_decoder import make_model_dir, qwen3_config

        min_f16 = float(np.float16(2.0 ** -24))
        with tempfile.TemporaryDirectory() as tmp:
            d = make_model_dir(Path(tmp), qwen3_config(rms_norm_eps=1e-8, num_hidden_layers=2), seed=1)
            cfg = eld.load_decoder_config(d)
            store = SafetensorsStore(d)

            # Prefill (w_len=4): explicit FP16 Add constant tensor "rms_eps" must be floored at 2^-24 (0x0001).
            pre_bytes = eld.build_decoder_chunk_onnx(
                cfg, store, 0, 2, 4, 16, "fp16", "pre", rms_prescale=1.0 / 128.0, qk_norm_prescale=1.0
            )
            m_pre = onnx.load_from_string(pre_bytes)
            init_map = {t.name: numpy_helper.to_array(t) for t in m_pre.graph.initializer}
            self.assertIn("rms_eps", init_map)
            self.assertEqual(int(init_map["rms_eps"].view(np.uint16).reshape(-1)[0]), 0x0001)
            self.assertIn("rms_eps_s", init_map)
            self.assertEqual(int(init_map["rms_eps_s"].view(np.uint16).reshape(-1)[0]), 0x0001)

            # Decode (w_len=1) and final_norm: RMSNormalization epsilon attr must be >= 2^-24 so
            # Vane's Float16.floatToF16CanonicalZero never underflows it to 0x0000.
            dec_bytes = eld.build_decoder_chunk_onnx(
                cfg, store, 0, 2, 1, 16, "fp16", "dec", rms_prescale=1.0 / 128.0, qk_norm_prescale=1.0
            )
            m_dec = onnx.load_from_string(dec_bytes)
            rms_nodes = [n for n in m_dec.graph.node if n.op_type == "RMSNormalization"]
            self.assertGreater(len(rms_nodes), 0)
            for nd in rms_nodes:
                eps_attrs = [a.f for a in nd.attribute if a.name == "epsilon"]
                self.assertEqual(len(eps_attrs), 1)
                self.assertGreaterEqual(eps_attrs[0], min_f16)

            fn_bytes = eld.build_final_norm_onnx(cfg, store, rms_prescale=1.0)
            m_fn = onnx.load_from_string(fn_bytes)
            fn_rms = [n for n in m_fn.graph.node if n.op_type == "RMSNormalization"]
            self.assertEqual(len(fn_rms), 1)
            self.assertEqual([a.f for a in fn_rms[0].attribute if a.name == "epsilon"][0], min_f16)

            if ort is not None:
                # Zero activations through prefill chunk must NOT produce NaN (previously 0 / sqrt(0 + 0) -> NaN).
                dm, hkv, hd = cfg.hidden_size, cfg.num_kv_heads, cfg.head_dim
                feeds = {
                    "x": np.zeros((1, dm, 1, 4), dtype=np.float16),
                    "cos": np.ones((1, 1, hd // 2, 4), dtype=np.float16),
                    "sin": np.zeros((1, 1, hd // 2, 4), dtype=np.float16),
                    "mask": np.zeros((1, 1, 4, 16), dtype=np.float16),
                    "k_cache_0": np.zeros((1, hkv, 12, hd), dtype=np.float16),
                    "v_cache_0": np.zeros((1, hkv, 12, hd), dtype=np.float16),
                    "k_cache_1": np.zeros((1, hkv, 12, hd), dtype=np.float16),
                    "v_cache_1": np.zeros((1, hkv, 12, hd), dtype=np.float16),
                }
                sess = ort.InferenceSession(pre_bytes, providers=["CPUExecutionProvider"])
                outs = sess.run(None, feeds)
                for arr in outs:
                    self.assertTrue(np.all(np.isfinite(arr)), "prefill with rms_norm_eps=1e-8 produced non-finite output")


@unittest.skipIf(onnx is None, "onnx not installed")
class KokoroSqrtAndMediaPipeArityTest(unittest.TestCase):
    """S-3: Kokoro Sqrt constant resolution & MediaPipe I/O arity assertions."""

    def _run_kokoro_sqrt_case(self, nodes, inits, extra_inputs=()):
        g = helper.make_graph(
            nodes,
            "test_albert",
            [helper.make_tensor_value_info("x", TensorProto.FLOAT, [1, 12, 64, 64]), *extra_inputs],
            [helper.make_tensor_value_info("y", TensorProto.FLOAT, [1, 12, 64, 64])],
            initializer=inits,
        )
        m = helper.make_model(g, opset_imports=[helper.make_opsetid("", 20)])
        init_map = {t.name: t for t in m.graph.initializer}
        prod_map = {o: n for n in m.graph.node for o in n.output}
        spec = {
            "inputs": [("x", [1, 12, 64, 64])],
            "outputs": [("y", [1, 12, 64, 64])],
            "fold_albert_sqrt": True,
        }
        return ek.extract_chain_fp16(m, init_map, prod_map, "albert_test", spec)

    def test_kokoro_sqrt_computes_dynamic_sqrt_from_constant(self) -> None:
        for val, expected in ((64.0, 8.0), (144.0, 12.0)):
            with self.subTest(val=val):
                nodes = [
                    helper.make_node("Constant", [], ["c_val"], value=numpy_helper.from_array(np.array([val], dtype=np.float32))),
                    helper.make_node("Sqrt", ["c_val"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
                    helper.make_node("Div", ["x", "s_out"], ["y"], name="/encoder/albert/attention/Div"),
                ]
                sub, _ = self._run_kokoro_sqrt_case(nodes, [])
                sub_inits = {t.name: numpy_helper.to_array(t) for t in sub.graph.initializer}
                self.assertIn("s_out", sub_inits)
                self.assertEqual(float(sub_inits["s_out"].reshape(-1)[0]), expected)
                self.assertFalse(any(n.op_type == "Sqrt" for n in sub.graph.node))

    def test_kokoro_sqrt_resolves_shape_slice_cast_chain(self) -> None:
        inits = [
            numpy_helper.from_array(np.array([3], dtype=np.int64), name="s0"),
            numpy_helper.from_array(np.array([4], dtype=np.int64), name="e0"),
        ]
        nodes = [
            helper.make_node("Shape", ["x"], ["sh"], name="/attention/Shape"),
            helper.make_node("Slice", ["sh", "s0", "e0"], ["dh_i64"], name="/attention/Slice"),
            helper.make_node("Cast", ["dh_i64"], ["dh_f32"], to=TensorProto.FLOAT, name="/attention/Cast"),
            helper.make_node("Sqrt", ["dh_f32"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"], name="/encoder/albert/attention/Div"),
        ]
        sub, _ = self._run_kokoro_sqrt_case(nodes, inits)
        sub_inits = {t.name: numpy_helper.to_array(t) for t in sub.graph.initializer}
        self.assertEqual(float(sub_inits["s_out"].reshape(-1)[0]), 8.0)

    def test_kokoro_sqrt_rejects_non_constant_or_invalid_inputs(self) -> None:
        # 1. Runtime activation input (Relu(x))
        nodes_act = [
            helper.make_node("Relu", ["x"], ["act"]),
            helper.make_node("Sqrt", ["act"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaisesRegex(ValueError, "statically resolve"):
            self._run_kokoro_sqrt_case(nodes_act, [])

        # 2. Non-positive / non-finite / non-scalar constants
        bad_consts = (
            ("zero", np.array([0.0], dtype=np.float32)),
            ("negative", np.array([-4.0], dtype=np.float32)),
            ("nan", np.array([np.nan], dtype=np.float32)),
            ("inf", np.array([np.inf], dtype=np.float32)),
            ("non_scalar", np.array([64.0, 64.0], dtype=np.float32)),
        )
        for label, arr in bad_consts:
            with self.subTest(case=label):
                nodes = [
                    helper.make_node("Constant", [], ["c_val"], value=numpy_helper.from_array(arr)),
                    helper.make_node("Sqrt", ["c_val"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
                    helper.make_node("Div", ["x", "s_out"], ["y"]),
                ]
                with self.assertRaises(ValueError):
                    self._run_kokoro_sqrt_case(nodes, [])

    def test_kokoro_sqrt_handles_cse_shared_dag_diamond_in_slice(self) -> None:
        # CSE-shared Constant node `c1` feeds both `starts` and `steps` of Slice
        # on Shape(x) where x=[1, 16, 64, 64] (via Reshape) -> dim 1 = 16 -> sqrt = 4.0.
        nodes = [
            helper.make_node("Constant", [], ["r_sh"], value=numpy_helper.from_array(np.array([1, 16, 64, 64], dtype=np.int64))),
            helper.make_node("Reshape", ["x", "r_sh"], ["xr"]),
            helper.make_node("Shape", ["xr"], ["sh"]),
            helper.make_node("Constant", [], ["c0"], value=numpy_helper.from_array(np.array([0], dtype=np.int64))),
            helper.make_node("Constant", [], ["c1"], value=numpy_helper.from_array(np.array([1], dtype=np.int64))),
            helper.make_node("Constant", [], ["c2"], value=numpy_helper.from_array(np.array([2], dtype=np.int64))),
            helper.make_node("Slice", ["sh", "c1", "c2", "c0", "c1"], ["dh_i64"]),
            helper.make_node("Cast", ["dh_i64"], ["dh_f32"], to=TensorProto.FLOAT),
            helper.make_node("Sqrt", ["dh_f32"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        sub, _ = self._run_kokoro_sqrt_case(nodes, [])
        sub_inits = {t.name: numpy_helper.to_array(t) for t in sub.graph.initializer}
        self.assertEqual(float(sub_inits["s_out"].reshape(-1)[0]), 4.0)

    def test_kokoro_sqrt_fails_closed_on_dynamic_reshape_and_nonfinite_indices(self) -> None:
        # 1. Dynamic dim from Shape(dyn) feeding Reshape's shape tensor must not raise TypeError.
        dyn_in = helper.make_tensor_value_info("dyn", TensorProto.FLOAT, ["N", 12, 64, 64])
        nodes_dyn = [
            helper.make_node("Shape", ["dyn"], ["dyn_sh"]),
            helper.make_node("Reshape", ["x", "dyn_sh"], ["xr"]),
            helper.make_node("Shape", ["xr"], ["xr_sh"]),
            helper.make_node("Constant", [], ["c0"], value=numpy_helper.from_array(np.array([0], dtype=np.int64))),
            helper.make_node("Constant", [], ["c1"], value=numpy_helper.from_array(np.array([1], dtype=np.int64))),
            helper.make_node("Slice", ["xr_sh", "c0", "c1"], ["dim0"]),
            helper.make_node("Cast", ["dim0"], ["dim0_f"], to=TensorProto.FLOAT),
            helper.make_node("Sqrt", ["dim0_f"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_dyn, [], extra_inputs=(dyn_in,))

        # 2. Non-finite (np.inf) index in Gather and Slice must raise ValueError, not OverflowError.
        nodes_gather_inf = [
            helper.make_node("Shape", ["x"], ["sh"]),
            helper.make_node("Constant", [], ["inf_idx"], value=numpy_helper.from_array(np.array([np.inf], dtype=np.float32))),
            helper.make_node("Gather", ["sh", "inf_idx"], ["dh"]),
            helper.make_node("Sqrt", ["dh"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_gather_inf, [])

        nodes_slice_inf = [
            helper.make_node("Shape", ["x"], ["sh"]),
            helper.make_node("Constant", [], ["s0"], value=numpy_helper.from_array(np.array([np.inf], dtype=np.float32))),
            helper.make_node("Constant", [], ["e0"], value=numpy_helper.from_array(np.array([4], dtype=np.int64))),
            helper.make_node("Slice", ["sh", "s0", "e0"], ["dh"]),
            helper.make_node("Sqrt", ["dh"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_slice_inf, [])

    def test_kokoro_sqrt_enforces_slice_axes_gather_axis_and_shape_start_end(self) -> None:
        # 1. Slice with out-of-bounds axes=[1] on 1D Shape must fail closed.
        nodes_bad_slice_axis = [
            helper.make_node("Shape", ["x"], ["sh"]),
            helper.make_node("Constant", [], ["s0"], value=numpy_helper.from_array(np.array([3], dtype=np.int64))),
            helper.make_node("Constant", [], ["e0"], value=numpy_helper.from_array(np.array([4], dtype=np.int64))),
            helper.make_node("Constant", [], ["ax1"], value=numpy_helper.from_array(np.array([1], dtype=np.int64))),
            helper.make_node("Slice", ["sh", "s0", "e0", "ax1"], ["dh"]),
            helper.make_node("Sqrt", ["dh"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_bad_slice_axis, [])

        # 2. Gather with out-of-bounds axis=1 on 1D Shape must fail closed.
        nodes_bad_gather_axis = [
            helper.make_node("Shape", ["x"], ["sh"]),
            helper.make_node("Constant", [], ["idx"], value=numpy_helper.from_array(np.array([3], dtype=np.int64))),
            helper.make_node("Gather", ["sh", "idx"], ["dh"], axis=1),
            helper.make_node("Sqrt", ["dh"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_bad_gather_axis, [])

        # 3. Shape with opset-15 start/end attributes: valid slice resolves accurately;
        #    out-of-bounds start/end fails closed instead of silently ignoring attributes.
        nodes_shape_se_ok = [
            helper.make_node("Shape", ["x"], ["dh"], start=3, end=4),
            helper.make_node("Cast", ["dh"], ["dh_f"], to=TensorProto.FLOAT),
            helper.make_node("Sqrt", ["dh_f"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        sub, _ = self._run_kokoro_sqrt_case(nodes_shape_se_ok, [])
        sub_inits = {t.name: numpy_helper.to_array(t) for t in sub.graph.initializer}
        self.assertEqual(float(sub_inits["s_out"].reshape(-1)[0]), 8.0)

        nodes_shape_se_oob = [
            helper.make_node("Shape", ["x"], ["sh"], start=1, end=3),
            helper.make_node("Constant", [], ["s0"], value=numpy_helper.from_array(np.array([3], dtype=np.int64))),
            helper.make_node("Constant", [], ["e0"], value=numpy_helper.from_array(np.array([4], dtype=np.int64))),
            helper.make_node("Slice", ["sh", "s0", "e0"], ["dh"]),
            helper.make_node("Sqrt", ["dh"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_shape_se_oob, [])

    def test_kokoro_sqrt_resolves_real_albert_concat_reshape_div_sqrt1_chain(self) -> None:
        # Reproduce real Kokoro-82M ALBERT attention scale chain:
        #   Add (unknown shape) -> Shape -> Gather(0/1) -> Unsqueeze -> Concat([dyn, dyn, 12, 64])
        #   -> Reshape (with all-dynamic value_info) -> Transpose([0,2,1,3]) (all-dynamic value_info)
        #   -> Shape -> Slice([-1], [INT64_MAX]) -> Cast(FLOAT) -> Sqrt (8.0) -> Div(1.0, .) -> Sqrt_1 (~0.3535)
        inits = [
            numpy_helper.from_array(np.zeros((1,), dtype=np.float32), name="bias"),
            numpy_helper.from_array(np.array(0, dtype=np.int64), name="idx0"),
            numpy_helper.from_array(np.array(1, dtype=np.int64), name="idx1"),
            numpy_helper.from_array(np.array([0], dtype=np.int64), name="ax0"),
            numpy_helper.from_array(np.array([12], dtype=np.int64), name="c12"),
            numpy_helper.from_array(np.array([64], dtype=np.int64), name="c64"),
            numpy_helper.from_array(np.array([-1], dtype=np.int64), name="s_neg1"),
            numpy_helper.from_array(np.array([9223372036854775807], dtype=np.int64), name="e_max"),
            numpy_helper.from_array(np.array([1.0], dtype=np.float32), name="one_f32"),
        ]
        nodes = [
            helper.make_node("Add", ["x", "bias"], ["q_add"]),
            helper.make_node("Shape", ["q_add"], ["q_sh"]),
            helper.make_node("Gather", ["q_sh", "idx0"], ["d0"], axis=0),
            helper.make_node("Unsqueeze", ["d0", "ax0"], ["u0"]),
            helper.make_node("Gather", ["q_sh", "idx1"], ["d1"], axis=0),
            helper.make_node("Unsqueeze", ["d1", "ax0"], ["u1"]),
            helper.make_node("Concat", ["u0", "u1", "c12", "c64"], ["r_sh"], axis=0),
            helper.make_node("Reshape", ["q_add", "r_sh"], ["q_res"], allowzero=0),
            helper.make_node("Transpose", ["q_res"], ["q_tr"], perm=[0, 2, 1, 3]),
            helper.make_node("Shape", ["q_tr"], ["tr_sh"]),
            helper.make_node("Slice", ["tr_sh", "s_neg1", "e_max"], ["dh_i64"]),
            helper.make_node("Cast", ["dh_i64"], ["dh_f32"], to=TensorProto.FLOAT),
            helper.make_node("Sqrt", ["dh_f32"], ["s0_out"], name="/encoder/bert/attention/Sqrt"),
            helper.make_node("Div", ["one_f32", "s0_out"], ["inv_s0"], name="/encoder/bert/attention/Div"),
            helper.make_node("Sqrt", ["inv_s0"], ["s1_out"], name="/encoder/bert/attention/Sqrt_1"),
            # Consume BOTH s0_out and s1_out so both folded initializers are retained and checked.
            helper.make_node("Mul", ["x", "s1_out"], ["scaled_x"]),
            helper.make_node("Div", ["scaled_x", "s0_out"], ["y"]),
        ]
        value_infos = [
            helper.make_tensor_value_info("q_res", TensorProto.FLOAT, ["d0", "d1", "d2", "d3"]),
            helper.make_tensor_value_info("q_tr", TensorProto.FLOAT, ["d0", "d2", "d1", "d3"]),
        ]
        g = helper.make_graph(
            nodes,
            "test_real_kokoro_albert",
            [helper.make_tensor_value_info("x", TensorProto.FLOAT, [1, 12, 64, 64])],
            [helper.make_tensor_value_info("y", TensorProto.FLOAT, [1, 12, 64, 64])],
            initializer=inits,
            value_info=value_infos,
        )
        m = helper.make_model(g, opset_imports=[helper.make_opsetid("", 20)])
        init_map = {t.name: t for t in m.graph.initializer}
        prod_map = {o: n for n in m.graph.node for o in n.output}
        spec = {
            "inputs": [("x", [1, 12, 64, 64])],
            "outputs": [("y", [1, 12, 64, 64])],
            "fold_albert_sqrt": True,
        }
        sub, _ = ek.extract_chain_fp16(m, init_map, prod_map, "albert_real_chain", spec)
        sub_inits = {t.name: numpy_helper.to_array(t) for t in sub.graph.initializer}
        self.assertIn("s0_out", sub_inits)
        self.assertIn("s1_out", sub_inits)
        self.assertEqual(float(sub_inits["s0_out"].reshape(-1)[0]), 8.0)
        expected_s1 = float(np.float16(math.sqrt(1.0 / 8.0)))
        self.assertEqual(float(sub_inits["s1_out"].reshape(-1)[0]), expected_s1)
        self.assertNotEqual(float(sub_inits["s1_out"].reshape(-1)[0]), 8.0)
        self.assertFalse(any(n.op_type == "Sqrt" for n in sub.graph.node))

        # Div by zero and Concat with invalid axis=1 must fail closed with ValueError.
        nodes_div0 = [
            helper.make_node("Constant", [], ["c1"], value=numpy_helper.from_array(np.array([1.0], dtype=np.float32))),
            helper.make_node("Constant", [], ["c0"], value=numpy_helper.from_array(np.array([0.0], dtype=np.float32))),
            helper.make_node("Div", ["c1", "c0"], ["bad"]),
            helper.make_node("Sqrt", ["bad"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_div0, [])

        nodes_bad_concat = [
            helper.make_node("Constant", [], ["c64"], value=numpy_helper.from_array(np.array([64], dtype=np.int64))),
            helper.make_node("Concat", ["c64"], ["bad"], axis=1),
            helper.make_node("Sqrt", ["bad"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_bad_concat, [])

    def test_kokoro_sqrt_integer_div_even_vs_uneven_and_bool_rejected(self) -> None:
        # 1. Even integer Div(int64(768), int64(12)) -> Cast(FLOAT) -> Sqrt resolves cleanly to 8.0.
        nodes_even = [
            helper.make_node("Constant", [], ["c768"], value=numpy_helper.from_array(np.array([768], dtype=np.int64))),
            helper.make_node("Constant", [], ["c12"], value=numpy_helper.from_array(np.array([12], dtype=np.int64))),
            helper.make_node("Div", ["c768", "c12"], ["dh_i64"]),
            helper.make_node("Cast", ["dh_i64"], ["dh_f32"], to=TensorProto.FLOAT),
            helper.make_node("Sqrt", ["dh_f32"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        sub, _ = self._run_kokoro_sqrt_case(nodes_even, [])
        sub_inits = {t.name: numpy_helper.to_array(t) for t in sub.graph.initializer}
        self.assertEqual(float(sub_inits["s_out"].reshape(-1)[0]), 8.0)

        # 2. Uneven integer Div(int64(7), int64(2)) fails closed with ValueError.
        nodes_uneven = [
            helper.make_node("Constant", [], ["c7"], value=numpy_helper.from_array(np.array([7], dtype=np.int64))),
            helper.make_node("Constant", [], ["c2"], value=numpy_helper.from_array(np.array([2], dtype=np.int64))),
            helper.make_node("Div", ["c7", "c2"], ["bad"]),
            helper.make_node("Sqrt", ["bad"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_uneven, [])

        # 3. Overflowing integer Div(INT64_MIN, -1) fails closed with ValueError.
        nodes_overflow = [
            helper.make_node("Constant", [], ["cmin"], value=numpy_helper.from_array(np.array([-(1 << 63)], dtype=np.int64))),
            helper.make_node("Constant", [], ["cm1"], value=numpy_helper.from_array(np.array([-1], dtype=np.int64))),
            helper.make_node("Div", ["cmin", "cm1"], ["bad"]),
            helper.make_node("Sqrt", ["bad"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaises(ValueError):
            self._run_kokoro_sqrt_case(nodes_overflow, [])

        # 4. Boolean scalar constant feeding Sqrt fails closed with ValueError.
        nodes_bool = [
            helper.make_node("Constant", [], ["cb"], value=numpy_helper.from_array(np.array([True], dtype=np.bool_))),
            helper.make_node("Sqrt", ["cb"], ["s_out"], name="/encoder/albert/attention/Sqrt"),
            helper.make_node("Div", ["x", "s_out"], ["y"]),
        ]
        with self.assertRaisesRegex(ValueError, "Boolean"):
            self._run_kokoro_sqrt_case(nodes_bool, [])

    def _write_dummy_onnx(self, path: Path, n_inputs: int, n_outputs: int) -> None:
        inputs = [
            helper.make_tensor_value_info(f"in_{i}", TensorProto.FLOAT, [1, 3, 256, 256])
            for i in range(n_inputs)
        ]
        outputs = [
            helper.make_tensor_value_info(f"out_{i}", TensorProto.FLOAT, [1, 1, 256, 256])
            for i in range(n_outputs)
        ]
        src_name = "in_0" if n_inputs > 0 else "c0"
        inits = [] if n_inputs > 0 else [numpy_helper.from_array(np.zeros((1,), dtype=np.float32), name="c0")]
        nodes = [helper.make_node("Identity", [src_name], [f"out_{i}"]) for i in range(n_outputs)]
        g = helper.make_graph(nodes, "dummy", inputs, outputs, initializer=inits)
        m = helper.make_model(g, opset_imports=[helper.make_opsetid("", 17)])
        onnx.save(m, str(path))

    def test_mediapipe_face_landmarker_io_arity_enforced(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            good = root / "good.onnx"
            self._write_dummy_onnx(good, 1, 3)
            m = efl.convert_to_opset20_fp16(good)
            self.assertEqual(len(m.graph.input), 1)
            self.assertEqual(len(m.graph.output), 3)

            bad_in = root / "bad_in.onnx"
            self._write_dummy_onnx(bad_in, 2, 3)
            with self.assertRaisesRegex(ValueError, r"Expected 1 graph input\(s\), got 2"):
                efl.convert_to_opset20_fp16(bad_in)

            bad_out = root / "bad_out.onnx"
            self._write_dummy_onnx(bad_out, 1, 2)
            with self.assertRaisesRegex(ValueError, r"Expected 3 graph output\(s\), got 2"):
                efl.convert_to_opset20_fp16(bad_out)

    def test_mediapipe_selfie_segmentation_io_arity_enforced(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            good = root / "good.onnx"
            self._write_dummy_onnx(good, 1, 1)
            m = ess.convert_to_opset20_fp16(good)
            self.assertEqual(len(m.graph.input), 1)
            self.assertEqual(len(m.graph.output), 1)

            bad_in = root / "bad_in.onnx"
            self._write_dummy_onnx(bad_in, 2, 1)
            with self.assertRaisesRegex(ValueError, r"Expected 1 graph input\(s\), got 2"):
                ess.convert_to_opset20_fp16(bad_in)

            bad_out = root / "bad_out.onnx"
            self._write_dummy_onnx(bad_out, 1, 2)
            with self.assertRaisesRegex(ValueError, r"Expected 1 graph output\(s\), got 2"):
                ess.convert_to_opset20_fp16(bad_out)


class ParakeetStoreAndYamlTest(unittest.TestCase):
    """S-4: _TorchZipStore zero/negative dim bounds & quote-aware YAML comment stripping."""

    def test_torch_zip_store_zero_and_negative_dims(self) -> None:
        f32_4 = np.array([1.0, 2.0, 3.0, 4.0], dtype="<f4").tobytes()
        ckpt_bytes = _make_torch_zip_ckpt([
            ("empty_zero_storage", "FloatStorage", 0, (0, 4), (4, 1), b""),
            ("empty_middle_dim", "FloatStorage", 4, (3, 0, 5), (0, 5, 1), f32_4),
            ("empty_oob_offset", "FloatStorage", 5, (0, 4), (4, 1), f32_4),
            ("neg_dim", "FloatStorage", 0, (-1, 4), (4, 1), f32_4),
            ("zero_and_neg_dim", "FloatStorage", 0, (0, -2), (1, 1), f32_4),
            ("zero_and_neg_stride", "FloatStorage", 0, (0, 2), (-1, 1), f32_4),
            ("rank_mismatch", "FloatStorage", 0, (2, 2), (1,), f32_4),
            ("valid_slice", "FloatStorage", 1, (2,), (1,), f32_4),
            ("oob_slice", "FloatStorage", 3, (2,), (1,), f32_4),
        ])
        store = ep._TorchZipStore(io.BytesIO(ckpt_bytes))
        try:
            a0 = store.get_f32("empty_zero_storage")
            self.assertEqual(a0.shape, (0, 4))
            self.assertEqual(a0.dtype, np.float32)

            a1 = store.get_f32("empty_middle_dim")
            self.assertEqual(a1.shape, (3, 0, 5))
            self.assertEqual(a1.dtype, np.float32)

            v = store.get_f32("valid_slice")
            np.testing.assert_array_equal(v, np.array([2.0, 3.0], dtype=np.float32))

            for bad_name in (
                "empty_oob_offset",
                "neg_dim",
                "zero_and_neg_dim",
                "zero_and_neg_stride",
                "rank_mismatch",
                "oob_slice",
            ):
                with self.subTest(tensor=bad_name):
                    with self.assertRaises(ValueError):
                        store.get_f32(bad_name)
        finally:
            store.close()

    def test_nemo_yaml_preserves_hash_in_quotes_and_strips_comments(self) -> None:
        sample = """
# Top-level comment
d_model: 1024 # inline numeric comment
durations: [0, 1, 2, 3, 4] # inline list comment
double_hash: "#"
double_phrase: "foo # bar" # trailing comment
double_escaped: "a \\" # b" # trailing after escaped quote
single_hash: '#'
single_phrase: 'x # y' # trailing single comment
single_escaped: 'it''s # fine' # trailing escaped single
unquoted_frag: https://example.com#section # comment after url
apostrophe_plain: don't # trailing comment after apostrophe
encoder: # comment on block header
  layers: 24 # nested comment
tokens: # list header comment
  - "#"
  - "hello # world" # item trailing comment
  - 'single # item' # single item comment
  - plain # plain item comment
"""
        parsed = ep._parse_nemo_yaml(sample)
        self.assertEqual(parsed["d_model"], 1024)
        self.assertEqual(parsed["durations"], [0, 1, 2, 3, 4])
        self.assertEqual(parsed["double_hash"], "#")
        self.assertEqual(parsed["double_phrase"], "foo # bar")
        self.assertEqual(parsed["double_escaped"], 'a " # b')
        self.assertEqual(parsed["single_hash"], "#")
        self.assertEqual(parsed["single_phrase"], "x # y")
        self.assertEqual(parsed["single_escaped"], "it's # fine")
        self.assertEqual(parsed["unquoted_frag"], "https://example.com#section")
        self.assertEqual(parsed["apostrophe_plain"], "don't")
        self.assertEqual(parsed["encoder"], {"layers": 24})
        self.assertEqual(parsed["tokens"], ["#", "hello # world", "single # item", "plain"])


if __name__ == "__main__":
    unittest.main()
