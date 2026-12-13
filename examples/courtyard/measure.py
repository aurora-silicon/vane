#!/usr/bin/env python3
"""Compare lighting producers while rendering an identical Vulkan scene."""

import argparse
import csv
import errno
import itertools
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import time

ARMS = ("dense-gpu", "compact-gpu", "compact-paired", "ane")
LOW, HIGH, MAX_DELTA = 106_800, 108_000, 500
WARMUP = 192
TARGET_RATE = 120


def gpu_sensor():
    paths = [label.with_name(label.name.replace("_label", "_input"))
             for label in Path("/sys/class/hwmon").glob("hwmon*/temp*_label")
             if label.read_text().strip() == "GPU Tg0D"]
    if len(paths) != 1:
        raise RuntimeError(f"expected one GPU Tg0D sensor, found {len(paths)}")
    return paths[0]


def temperature(sensor):
    try:
        return int(sensor.read_text())
    except OSError as error:
        if error.errno != errno.ENODATA:
            raise
        return None


def summary(timing, count, warmup, rate):
    frames, banks, rescues = [], [], []
    publications, fences, ownership = [], [], []
    result = None
    pixel_hash = None
    with timing.open() as source:
        for kind, *fields in csv.reader(source):
            values = tuple(map(int, fields))
            if kind == "frame":
                if len(values) != 4 or values[0] != len(frames):
                    raise RuntimeError(f"invalid frame row in {timing}")
                frames.append(values)
            elif kind == "bank":
                if len(values) != 6 or (banks and values[0] <= banks[-1][0]):
                    raise RuntimeError(f"duplicate or invalid bank in {timing}")
                banks.append(values)
            elif kind == "rescue":
                if len(values) != 2:
                    raise RuntimeError(f"invalid rescue in {timing}")
                rescues.append(values)
            elif kind == "publish":
                if len(values) != 2 or values[1] not in (0, 1):
                    raise RuntimeError(f"invalid publication in {timing}")
                publications.append(values)
            elif kind == "fence":
                if len(values) != 4 or min(values) < 0:
                    raise RuntimeError(f"invalid fence timing in {timing}")
                fences.append(values)
            elif kind == "ownership":
                if len(values) != 5 or min(values) < 0:
                    raise RuntimeError(f"invalid ownership timing in {timing}")
                ownership.append(values)
            elif kind == "result":
                if result is not None or len(values) != 4:
                    raise RuntimeError(f"invalid result in {timing}")
                result = values
            elif kind == "pixels":
                if pixel_hash is not None or len(values) != 1:
                    raise RuntimeError(f"invalid pixel hash in {timing}")
                pixel_hash = f"{values[0]:016x}"
            else:
                raise RuntimeError(f"unknown row type in {timing}")
    if (result is None or result[0] != count or result[1] != len(rescues) or
            result[2] or result[3] > 1 or len(frames) != count):
        raise RuntimeError(f"incomplete or incorrect replay in {timing}")
    if publications:
        delivered = sorted(row[0] for row in publications + rescues)
        if delivered != list(range((count + 31) // 32)):
            raise RuntimeError(f"missing or duplicated rendered bank in {timing}")

    def percentiles(values):
        values = sorted(values)
        if not values:
            return None
        return {f"p{q}": values[math.ceil(q / 100 * len(values)) - 1] for q in (50, 95, 99)}

    timed = frames[warmup:]
    banks = [row for row in banks if row[0] * 32 >= warmup]
    bank_fields = ("queue", "projection", "solve", "publication", "total")
    return {
        "frames": len(timed),
        "completion_interval_us": percentiles(row[2] for row in timed),
        "frame_service_us": percentiles(row[1] for row in timed),
        "scheduled_to_retire_us": percentiles(row[3] for row in timed) if rate else None,
        "deadline_misses": sum(row[3] > 1e6 / rate for row in timed) if rate else None,
        "bank_us": {name: percentiles(row[i] for row in banks) for i, name in enumerate(bank_fields, 1)},
        "timed_rescues": sum(epoch * 32 >= warmup for epoch, _ in rescues),
        "published_banks": publications,
        "fenced_bank_us": {
            name: percentiles(row[i] for row in fences if row[0] * 32 >= warmup)
            for i, name in enumerate(("submit", "wait_and_status", "semaphore_import"), 1)
        },
        "ownership_draw_us": {
            name: percentiles(row[4] for row in ownership if row[0] >= warmup and row[i])
            for i, name in ((2, "first_draw_with_acquire"), (3, "last_draw_with_release"))
        },
        "coefficient_checks": (count + 31) // 32,
        "max_channel_delta": result[3],
        "pixel_hash": pixel_hash,
    }


def visit(args, sensor, name, arm, frames, rate, *, pixels=False, warmup=0):
    out = args.output / name
    out.mkdir()
    timing = out / "timing.csv"
    arm_cmd = arm.replace("ane", "emulated", 1) if args.software and arm.startswith("ane") else arm
    command = [args.binary, args.fixture, arm_cmd, str(frames), str(rate), str(int(args.software)),
               str(int(pixels)), "0"]
    samples = []
    with timing.open("w") as stdout, (out / "device.txt").open("w") as stderr:
        process = subprocess.Popen(command, stdout=stdout, stderr=stderr)
        try:
            start = time.monotonic()
            deadline = start + (60 if args.software else 25)
            while process.poll() is None:
                elapsed = time.monotonic() - start
                if time.monotonic() >= deadline:
                    raise RuntimeError(f"visit exceeded its budget in {out}")
                if sensor:
                    samples.append((elapsed, temperature(sensor)))
                try:
                    process.wait(timeout=0.25)
                except subprocess.TimeoutExpired:
                    continue
            if process.returncode:
                raise RuntimeError(f"visit {out} exited {process.returncode}")
        finally:
            if process.poll() is None:
                process.kill()
                process.wait(timeout=3)
    data = summary(timing, frames, warmup, rate)
    temps = [reading for _, reading in samples if reading is not None]
    # Idle sysfs samples may be unavailable. A scoring visit still needs a
    # complete thermal series after the initial GPU activation interval.
    thermal_series = [reading for when, reading in samples if when >= 0.5]
    thermal_readings = [reading for reading in thermal_series if reading is not None]
    data.update(
        arm=arm, rate=rate, measured_seconds=time.monotonic() - start,
        thermal_band=len(thermal_series) >= 3 and all(
            temp is not None and LOW <= temp <= HIGH for temp in thermal_series
        ),
        first_millic=thermal_readings[0] if thermal_readings else None,
        median_millic=statistics.median(thermal_readings) if thermal_readings else None,
        min_millic=min(temps) if temps else None,
        max_millic=max(temps) if temps else None,
        missing_temperature_samples=len(samples) - len(temps),
    )
    (out / "sensor.json").write_text(json.dumps(samples) + "\n")
    (out / "summary.json").write_text(json.dumps(data, indent=2) + "\n")
    print(name, data["completion_interval_us"], data["timed_rescues"], data["first_millic"], flush=True)
    return data


def comparison(reference, candidate):
    matched = (
        reference["thermal_band"] and candidate["thermal_band"] and
        all(abs(reference[key] - candidate[key]) <= MAX_DELTA
            for key in ("first_millic", "median_millic"))
    )
    key = "scheduled_to_retire_us" if reference["rate"] else "completion_interval_us"
    change = {q: 100 * (candidate[key][q] / max(reference[key][q], 1) - 1) for q in ("p50", "p95", "p99")}
    return {
        "candidate": candidate["arm"],
        "reference": reference["arm"],
        "matched_temperature": matched,
        "metric": key,
        "change_pct": change,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--software", action="store_true")
    parser.add_argument("--fenced", action="store_true")
    parser.add_argument("--emitters", action="store_true", help="compare grid and direct RGB projection")
    parser.add_argument("--expected-kernel")
    args = parser.parse_args()
    if args.fenced and args.software:
        parser.error("fenced execution requires a device with ABI 3.2")
    if not args.software and os.uname().release != args.expected_kernel:
        raise SystemExit("running J700 kernel does not match the admitted kernel")
    args.output.mkdir()
    sensor = None if args.software else gpu_sensor()
    arms = ARMS + ("ane-fenced",) if args.fenced else ARMS
    if args.emitters:
        arms = tuple(arm for arm in arms if arm in ("compact-paired", "ane", "ane-fenced"))
        arms += tuple(arm + "-emitters" for arm in arms)
    for arm in arms:
        visit(args, sensor, f"quality-{arm}", arm, 96, 0, pixels=True)

    # Balanced Latin square. Reverse it as well when the arm count is odd
    # so each ordered neighbor pair occurs equally often.
    permutation = [0] + [((i + 1) // 2 if i % 2 else len(arms) - i // 2)
                         for i in range(1, len(arms))]
    rounds = [tuple(arms[(i + offset) % len(arms)] for i in permutation)
              for offset in range(len(arms))]
    if len(arms) % 2:
        rounds += [tuple(reversed(row)) for row in rounds]
    stress_frames, pace_frames = 6144, 576
    if args.software:
        rounds, stress_frames, pace_frames = rounds[:1], 288, 288
    else:
        visit(args, sensor, "preheat", "dense-gpu", 18432, 0)
    results = {}
    for phase, rate, frames, sequences in (
        ("stress", 0, stress_frames, rounds),
        ("paced", TARGET_RATE, pace_frames, rounds[:3]),
    ):
        measured = []
        drift_before = [visit(args, sensor, f"{phase}-aa-start-{i}", ARMS[0], frames, rate,
                              warmup=WARMUP) for i in range(2)]
        for index, sequence in enumerate(sequences):
            runs = {}
            for arm in sequence:
                runs[arm] = visit(args, sensor, f"{phase}-{index}-{arm}", arm, frames, rate, warmup=WARMUP)
            measured.append({
                "visits": runs,
                "comparisons": [comparison(runs[reference], runs[candidate])
                                for reference, candidate in itertools.combinations(arms, 2)],
            })
        drift_after = [visit(args, sensor, f"{phase}-aa-end-{i}", ARMS[0], frames, rate,
                             warmup=WARMUP) for i in range(2)]
        results[phase] = {
            "blocks": measured,
            "drift": [comparison(*pair) for pair in (drift_before, drift_after)],
        }
    (args.output / "comparison.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
