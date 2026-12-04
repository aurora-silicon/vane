#!/usr/bin/env python3
"""Verify probe-bank reuse and exact rescue on a lead-admitted Neo boot."""

import argparse
import csv
import json
import os
from pathlib import Path
import subprocess

from measure import summary

FRAMES = 160
RATE = 120
PERIOD = 32


def run(fixture, output, mode, force_late, software):
    output.mkdir()
    args = [fixture / "courtyard", fixture, mode, str(FRAMES), str(RATE), str(int(software)),
            "1", str(int(force_late))]
    timing = output / "timing.csv"
    with timing.open("w") as trace, (output / "device.txt").open("w") as error:
        subprocess.run(args, stdout=trace, stderr=error, check=True, timeout=15)
    data = summary(timing, FRAMES, 0, RATE)
    expected = [[i, i % 2] for i in range(FRAMES // PERIOD)]
    if force_late:
        expected = expected[:1]
    if list(map(list, data["published_banks"])) != expected:
        raise RuntimeError(f"unexpected rendered bank sequence in {output}")
    if data["timed_rescues"] != (FRAMES // PERIOD - 1 if force_late else 0):
        raise RuntimeError(f"unexpected rescue count in {output}")
    if data["pixel_hash"] is None:
        raise RuntimeError(f"missing pixel hash in {output}")
    if mode.removesuffix("-emitters") == "ane-fenced":
        with timing.open() as trace:
            ownership = [list(map(int, fields[:4]))
                         for kind, *fields in csv.reader(trace) if kind == "ownership"]
        sequence = [edge for bank, slot in expected
                    for edge in ([bank * PERIOD, slot, 1, 0],
                                 [(bank + 1) * PERIOD - 1, slot, 0, 1])]
        if ownership != sequence:
            raise RuntimeError(f"missing or invalid DMA-BUF ownership transfer in {output}")
    (output / "summary.json").write_text(json.dumps(data, indent=2) + "\n")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--mode", choices=("stock", "fenced", "software"), required=True)
    parser.add_argument("--emitters", action="store_true", help="project smooth RGB emitters directly")
    parser.add_argument("--expected-kernel")
    args = parser.parse_args()
    software = args.mode == "software"
    if not software and (not args.expected_kernel or os.uname().release != args.expected_kernel):
        parser.error("running Neo kernel must match the lead-admitted release string")
    fixture, output = args.fixture.resolve(), args.output.resolve()
    output.mkdir()
    mode = {"software": "emulated", "stock": "ane", "fenced": "ane-fenced"}[args.mode]
    controls = ["ane"] if args.mode == "fenced" else ["dense-gpu", "compact-gpu", "compact-paired"]
    suffix = "-emitters" if args.emitters else ""
    data = {control: run(fixture, output / control, control if control == "dense-gpu" else control + suffix,
                         False, software)
            for control in controls}
    data[mode] = run(fixture, output / mode, mode + suffix, False, software)
    if args.mode == "fenced" and data["ane"]["pixel_hash"] != data[mode]["pixel_hash"]:
        raise RuntimeError("fenced and in-place H17 rendered different pixels")
    if args.mode != "fenced" and data["compact-gpu"]["pixel_hash"] != data["compact-paired"]["pixel_hash"]:
        raise RuntimeError("paired and original compact GPU shaders rendered different pixels")
    data["forced-rescue"] = run(fixture, output / "forced-rescue", mode + suffix, True, software)
    (output / "smoke.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
