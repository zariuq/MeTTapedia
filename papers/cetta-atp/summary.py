#!/usr/bin/env python3
"""Recompute the cost tables in Proof search in CeTTa from the adjacent observations."""
from collections import Counter, defaultdict
from csv import DictReader
from math import isfinite
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
POLICIES = ("oldest", "lightest", "guide:hand", "guide:predict", "focused")


def read(name):
    with (HERE / f"{name}.tsv").open() as stream:
        return list(DictReader(stream, delimiter="\t"))


def guidance(name):
    rows = read(name)
    problems = list(dict.fromkeys(r["problem"] for r in rows))
    cells = defaultdict(list)
    for r in rows:
        cells[r["problem"], r["policy"]].append(r)
    if not problems or len(rows) != len(problems) * 25:
        raise ValueError(f"{name} has missing or extra runs")
    times, counts, solved = {}, {}, {}
    batches = scored = 0
    print("\n", name, *POLICIES)
    for j, p in enumerate(problems):
        for i in range(5):
            offset = (j + i) % 5
            rotation = tuple(r["policy"] for r in rows if r["problem"] == p and int(r["round"]) == i + 1)
            if rotation != POLICIES[offset:] + POLICIES[:offset]:
                raise ValueError((p, i, rotation))
        for k in POLICIES:
            cell = cells[p, k]
            static = {(r["verdict"], int(r["selected"]), int(r["batches"]), int(r["scored"])) for r in cell}
            if len(static) != 1:
                raise ValueError(f"Runs differ for {p} under {k}")
            status, n, b, s = static.pop()
            if status not in ("checked", "out-of-fuel") or (status == "out-of-fuel" and n != 64):
                raise ValueError((p, k, status, n))
            if not (0 <= n <= 64 and 0 <= b <= s) or (s > 0) != (k == "guide:predict"):
                raise ValueError((p, k, n, b, s))
            elapsed = [float(r["elapsed_us"]) for r in cell]
            if not all(isfinite(x) and x > 0 for x in elapsed):
                raise ValueError((p, k, elapsed))
            times[p, k] = median(elapsed)
            counts[p, k] = n
            solved[p, k] = status == "checked"
            batches += b
            scored += s
        print(p, *(counts[p, k] if solved[p, k] else "-" for k in POLICIES))
    common = [p for p in problems if all(solved[p, k] for k in POLICIES)]
    print(f"One rotation has {scored} scored clauses in {batches} batches")
    print(f"Policy  proofs  selections  seconds  selections/{len(common)} common  ms/common set")
    for k in POLICIES:
        print(k, sum(solved[p, k] for p in problems), sum(counts[p, k] for p in problems),
              f"{sum(times[p, k] for p in problems) / 1e6:.3f}",
              sum(counts[p, k] for p in common), f"{sum(times[p, k] for p in common) / 1e3:.1f}")
    return {p: solved[p, "lightest"] for p in problems}


def partners():
    samples = defaultdict(dict)
    for r in read("partners"):
        shape, n, k = r["shape"], int(r["previous"]), int(r["queries"])
        hits = {"sparse": 2, "miss": 0, "dense": 2 * n, "equality": 5}[shape]
        key = shape, n, r["version"], int(r["sample"])
        if int(r["count"]) != hits * k or k in samples[key]:
            raise ValueError((key, k))
        samples[key][k] = int(r["instructions"])
    print("Shape  preceding clauses  active first (M)  given first (M)  ratio")
    for shape, n in dict.fromkeys(k[:2] for k in samples):
        def cost(version):
            runs = [samples[shape, n, version, i] for i in (1, 2, 3)]
            return median((r[16] - r[0]) / 16e6 for r in runs)
        a, b = cost("base"), cost("join")
        print(shape, n, f"{a:.2f}", f"{b:.2f}", f"{a/b:.1f}")


def main():
    partners()
    weight = guidance("guidance")
    guidance("axioms")
    articles = read("replay")
    if weight != {r["problem"]: r["weight_64"] == "checked" for r in articles}:
        raise ValueError("Weight and the independent superposition replay disagree")
    for r in articles:
        if r["connection_7"] == "checked" and 0 < int(r["actions"]) <= 7:
            continue
        if (r["connection_7"], r["actions"]) != ("NoProofWithin", "NA"):
            raise ValueError(r)
    print("\nConnection", Counter(r["connection_7"] for r in articles))
    for lane in ("he", "petta"):
        units = read("unit-" + lane)
        print(lane, Counter(r["result"] for r in units))
        print([(r["problem"], int(r["proof_steps"])) for r in units if r["result"] == "checked"])
    print("Reference outcomes", Counter((r["e"], r["vampire"]) for r in read("reference")))


if __name__ == "__main__":
    main()
