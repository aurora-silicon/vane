#!/usr/bin/env python3
"""Summarize paired J700 courtyard visits and their temperature qualification."""

import argparse
import csv
import json
from math import ceil
from pathlib import Path
from statistics import median

QUANTILES = ("p50", "p95", "p99")


def reduce_metrics(rows, key):
    return {q: median(row[key][q] for row in rows) for q in QUANTILES}


def summarize(phase):
    metric = phase["drift"][0]["metric"]
    blocks = phase["blocks"]
    arms = {}
    for arm in blocks[0]["visits"]:
        visits = [block["visits"][arm] for block in blocks]
        temperatures = [row["median_millic"] for row in visits if row["median_millic"] is not None]
        arms[arm] = {
            "visits": len(visits),
            "frames": sum(row["frames"] for row in visits),
            "timing_us": reduce_metrics(visits, metric),
            "bank_total_us": {q: median(row["bank_us"]["total"][q] for row in visits) for q in QUANTILES},
            "projection_us": {q: median(row["bank_us"]["projection"][q] for row in visits) for q in QUANTILES},
            "median_temperature_range_millic": [min(temperatures), max(temperatures)] if temperatures else [],
            "deadline_misses": sum(row["deadline_misses"] or 0 for row in visits),
            "rescues": sum(row["timed_rescues"] for row in visits),
        }

    comparisons = []
    for index, compare in enumerate(blocks[0]["comparisons"]):
        rows = [block["comparisons"][index] for block in blocks]
        matched = [row for row in rows if row["matched_temperature"]]
        comparisons.append({
            "reference": compare["reference"],
            "candidate": compare["candidate"],
            "paired_change_pct": reduce_metrics(rows, "change_pct"),
            "paired_wins": {q: sum(row["change_pct"][q] < 0 for row in rows) for q in QUANTILES},
            "pair_count": len(rows),
            "matched_temperature_pairs": len(matched),
            "temperature_matched_change_pct": reduce_metrics(matched, "change_pct") if matched else None,
        })
    return {"metric": metric, "arms": arms, "comparisons": comparisons, "aa": phase["drift"]}


def stimulus_intervals(path, arms):
    """Split stress frame gaps into frames near bank issue, publication or neither."""
    phases = {
        "request_onward_4_frames": range(20, 24),
        "publication": range(0, 1),
        "steady": (*range(1, 20), *range(24, 32)),
    }
    result = {}
    for arm in arms:
        visits = []
        for log in sorted(path.glob(f"stress-[0-9]*-{arm}/timing.csv")):
            with log.open() as source:
                frames = [(int(fields[0]) % 32, int(fields[2]))
                          for kind, *fields in csv.reader(source)
                          if kind == "frame" and int(fields[0]) >= 192]
            result_visit = {}
            for name, remainders in phases.items():
                selected = sorted(interval for index, interval in frames if index in remainders)
                result_visit[name] = {
                    f"p{q}": selected[ceil(q * len(selected) / 100) - 1] for q in (50, 95, 99)
                }
            visits.append(result_visit)
        if visits:
            result[arm] = {
                name: reduce_metrics(visits, name)
                for name in phases
            }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("comparison_json", type=Path)
    args = parser.parse_args()
    result = json.loads(args.comparison_json.read_text())
    summary = {name: summarize(phase) for name, phase in result.items()}
    summary["stress_frame_groups_us"] = stimulus_intervals(
        args.comparison_json.parent, summary["stress"]["arms"]
    )
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
