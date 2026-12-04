#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Bake a compact courtyard transport and generate the software H17 reference."""

import argparse
from pathlib import Path

import numpy as np

ROWS, TERMS, PROBES, RANK, SCALE = 12, 512, 4096, 96, 32


def cosine_basis():
    y, x = np.mgrid[0:16, 0:32]
    x = (x.ravel() + 0.5) / 32
    y = (y.ravel() + 0.5) / 16
    frequencies = sorted(
        ((u, v) for u in range(32) for v in range(16)),
        key=lambda point: (point[0] ** 2 + point[1] ** 2, sum(point), point),
    )[:RANK]
    basis = np.array([np.cos(np.pi * u * x) * np.cos(np.pi * v * y) for u, v in frequencies])
    return basis / np.linalg.norm(basis, axis=1, keepdims=True)


def exponent(values):
    return np.maximum((values.view("<u2") >> 10) & 31, 1).astype(np.int16) - 15


def h17_reference(light, weights):
    coefficients = light.astype(np.float64)
    transport = weights.astype(np.float64)
    if np.max(np.abs(coefficients) @ np.abs(transport)) + RANK / 65536 >= 32768:
        raise ValueError("fixture could overflow the signed Q15.16 accumulator")
    light_exp, weight_exp = exponent(light), exponent(weights)
    total = np.zeros((ROWS, PROBES), dtype=np.int32)
    for k in range(RANK):
        product = coefficients[:, k, None] * transport[k] * 65536
        active = light_exp[:, k, None] + weight_exp[k] >= -16
        rounded = np.copysign(np.floor(np.abs(product) + 0.5), product)
        total += np.where(active, rounded, 0).astype(np.int32)
    output = total / (65536 * SCALE)
    # Break exact binary16 ties away from zero, matching the H17 output scale.
    result = np.nextafter(output, np.copysign(np.inf, output)).astype("<f2")
    result[result == 0] = 0
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    args = parser.parse_args()
    dense, compact = args.fixture / "k512", args.fixture / "k96"
    compact.mkdir()
    basis = cosine_basis()
    transport = np.fromfile(dense / "transport.bin", dtype="<f2").reshape(TERMS, PROBES)
    weights = (basis @ transport * SCALE).astype("<f2")
    weights.tofile(compact / "transport.bin")
    for bank in range(3):
        name = f"{bank}.bin"
        original = np.fromfile(dense / f"lights-{name}", dtype="<f2").reshape(ROWS, TERMS)
        light = (original.astype(np.float64) @ basis.T).astype("<f2")
        procedural = np.fromfile(dense / f"emitters-{name}", dtype="<f2").reshape(ROWS, RANK)
        expected = np.fromfile(dense / f"reference-{name}", dtype="<f2").reshape(ROWS, PROBES)
        light.tofile(compact / f"lights-{name}")
        for label, coefficients in (("grid", light), ("emitters", procedural)):
            modeled = h17_reference(coefficients, weights)
            worst = np.max(np.abs(modeled.astype(np.float64) - expected))
            if worst > 0.0013:
                raise ValueError(f"{label} bank {bank} exceeds coefficient tolerance ({worst})")
            suffix = "" if label == "grid" else "-emitters"
            modeled.tofile(compact / f"modeled{suffix}-{name}")
            print(f"{label} bank {bank}: {modeled.size} coefficients, max error {worst:.8f}")


if __name__ == "__main__":
    main()
