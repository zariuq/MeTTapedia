"""Compare complete replays with the original alternative and chapter budgets."""

import argparse
import json
from pathlib import Path
from statistics import median
from summary import read, write


def compare(prior, chapters, trials):
    alternatives = []
    for row in prior:
        prior_ms = row.get("prior_alternative_ms", row.get("alternative_ms"))
        if not prior_ms:
            continue
        key = row["source"] + "#" + row["name"]
        elapsed = [1000 * run[key]["alt_s"] for run in trials]
        ceiling = float(row.get("original_ms", row.get("before_ms")))
        alternatives.append(
            dict(
                source=row["source"],
                name=row["name"],
                alternative=row["alternative"],
                original_ms=ceiling,
                prior_alternative_ms=prior_ms,
                **{f"run_{i}_ms": round(t, 2) for i, t in enumerate(elapsed, 1)},
                median_ms=round(median(elapsed), 2),
                max_ms=round(max(elapsed), 2),
                all_under_ceiling="yes" if max(elapsed) <= ceiling else "no",
            )
        )
    chapters = [
        {
            "source": r["source"],
            "before_s": r.get("original_s", r.get("before_s")),
            "after_s": r.get("prior_s", r.get("after_s")),
        }
        for r in chapters
        if r["source"] != "TOTAL"
    ]
    totals = [0.0] * len(trials)
    chapter_trials = []
    for row in chapters:
        key = row["source"]
        elapsed = [float(run[key]["total_s"]) for run in trials]
        for i, t in enumerate(elapsed):
            totals[i] += t
        chapter_trials.append(
            dict(
                source=key,
                original_s=row["before_s"],
                prior_s=row["after_s"],
                **{f"run_{i}_s": round(t, 4) for i, t in enumerate(elapsed, 1)},
            )
        )
    before = sum(float(r["before_s"]) for r in chapters)
    after = sum(float(r["after_s"]) for r in chapters)
    chapter_trials.append(
        dict(
            source="TOTAL",
            original_s=round(before, 4),
            prior_s=round(after, 4),
            **{f"run_{i}_s": round(t, 4) for i, t in enumerate(totals, 1)},
        )
    )
    return alternatives, chapter_trials


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior-measurements", type=Path, required=True)
    parser.add_argument("--prior-chapters", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("trials", nargs="+", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    times, chapters = compare(
        read(args.prior_measurements),
        read(args.prior_chapters),
        [json.loads(p.read_text()) for p in args.trials],
    )
    write(times, args.out / "alternative-times.tsv")
    write(chapters, args.out / "chapter-trials.tsv")
    for row in times:
        if row["all_under_ceiling"] == "no":
            print(
                f"{row['source']}#{row['name']} exceeded {row['original_ms']} ms in at least one run."
            )
    total = chapters[-1]
    print(total)
    missed = any(row["all_under_ceiling"] == "no" for row in times)
    if missed or any(
        value > total["original_s"]
        for field, value in total.items()
        if field.startswith("run_")
    ):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
