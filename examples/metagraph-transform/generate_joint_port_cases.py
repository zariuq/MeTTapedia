#!/usr/bin/env python3
"""Independent oracle for queries asking for literal leaves of aliased open roots.

There is no term unifier here. At one source variable, a literal cannot
be both an ancestor and a descendant, or have two values at one path.
Every other prescribed finite tree is constructible, if its parents have
enough ports. Empty spots can be filled with an arbitrary atom.
"""
import argparse
from itertools import combinations
import json
import random


def generate(count, seed):
    rng = random.Random(seed)
    variables = ["$x", "$y", "$slot0"]
    names = ["left", "right", "value"]
    cases = []
    for case in range(count):
        subjects = rng.choices(variables, k=rng.randrange(1,5))
        aliases = [rng.sample(variables, 2) for _ in range(rng.randrange(3))]
        group = {v:v for v in variables}
        for left, right in aliases:
            a,b = group[left], group[right]
            group = {k:a if v==b else v for k,v in group.items()}
        fs = rng.sample([["f",1],["g",1],["p",2],["z",0]],k=rng.randrange(3))
        asks = [dict(o=rng.randrange(len(subjects)), path=rng.choices(range(3),k=rng.randrange(3)),
                     want=rng.choice(names)) for _ in range(rng.randrange(5))]
        if asks and rng.randrange(3)==0:
            asks.append(dict(asks[0], want=rng.choice(names)))
        missing = bool(asks and rng.randrange(17)==0)
        if missing:
            asks[-1]["o"] = len(subjects)
        feasible = not missing
        for a,b in combinations(asks, 2):
            if missing or group[subjects[a["o"]]] != group[subjects[b["o"]]]:
                continue
            x,y = sorted((a,b), key=lambda q: len(q["path"]))
            if y["path"][:len(x["path"])] == x["path"] and (
                    x["path"] != y["path"] or x["want"] != y["want"]):
                feasible = False
        largest = max((i for q in asks for i in q["path"]), default=-1)
        raw = feasible and (largest < 0 or any(n > largest for _, n in fs))
        cases.append(dict(name=f"literal-{seed}-{case}",seeds=subjects,known=aliases,heads=fs,asks=asks,
                         raw=raw,verdict="entailed" if not asks else "possible-only" if raw else "unwitnessed",
                         exactAnswer="entailed" if not asks else "undecided" if feasible else "apart",
                         fanout=None,probes=None))
    return dict(version=1,cases=cases)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cases", type=int, default=128)
    p.add_argument("--seed", type=int, default=41)
    opts = p.parse_args()
    if opts.cases < 1:
        p.error("--cases must be positive")
    print(json.dumps(generate(opts.cases, opts.seed)))
