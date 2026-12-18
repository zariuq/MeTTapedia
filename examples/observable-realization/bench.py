"""Reproducible, correctness-gated algorithm comparisons (no runtime patches).

Each instruction run is a new process. Memory is the peak of Python-managed
allocations in the workload, measured in a separate run. Perf includes the
interpreter launch, imports, inputs, construction, edits and checksum.
"""
import argparse
from collections import Counter
from functools import lru_cache
import gc
import hashlib
import os
from pathlib import Path
import random
import statistics
import subprocess
import sys
import time
import tracemalloc

from contracts import (Population, direct, ground, lifted, moments, histogram, hist_ground,
                       hist_memo, hist_scan, encounter, memo_walk, focused, contract_edges)

METHODS = ("ground", "memo", "direct", "adaptive", "incremental")
# Smaller cases include the exhaustive reference. Larger ones include the
# algorithms with tractable complexity, never estimated timings for omissions.
CASES = {"population": (10, 4), "prefix": (8, 4), "edit": (7, 12),
         "irregular": (256, 200), "revisions": (30000, 96)}


def run(case, method, repeat):
    n, rounds = CASES[case]
    mode = METHODS.index(method)
    digest = hashlib.sha256()
    def emit(obj):
        digest.update(repr(obj).encode("ascii"))

    for _ in range(repeat):
        if case == "prefix":
            get = (hist_ground, hist_memo, histogram, hist_scan)[mode]
            for d in range(rounds):
                emit(get(n,d))
        elif case == "irregular":
            rng = random.Random(402)
            graph = [[rng.randrange(n) for _ in range(5 + i%17)] for i in range(n)]
            allowed = {i for i in range(n) if i % 3}
            for start in range(rounds):
                if mode == 0:
                    emit(sum(1 for _ in encounter(graph,allowed,start)))
                else:
                    emit((None,memo_walk,contract_edges,focused)[mode](graph,allowed,start))
        else:
            state = Population(n) if mode == 3 else None
            dense = [1]*n if mode != 3 else None
            totals = [n]*4 if mode == 4 else None
            # Reuse a full query only at identical populations and pin.
            @lru_cache(maxsize=8)
            def cached(row, pin):
                if case == "revisions":
                    return lifted(n,pin,row[0],moments(row,4))
                return ground(row,pin)
            for i in range(rounds):
                pin = bool(i%2)
                if case != "population":
                    key, w = (37 * (i//2)) % n, (1 if pin else 3)
                    if mode == 4:
                        previous, dense[key] = dense[key], w
                        for j in range(4):
                            totals[j] += w**(j+1) - previous**(j+1)
                    elif state is None:
                        dense[key] = w
                    else:
                        state.change(key,w)
                if mode == 0:
                    out = ground(dense,pin)
                elif mode == 1:
                    out = cached(tuple(dense),pin)
                elif mode == 2:
                    out = (direct(n,pin) if case == "population" else
                           lifted(n,pin,dense[0],moments(dense,4)))
                elif mode == 4:
                    out = lifted(n,pin,dense[0],totals)
                else:
                    out = state.query(pin)
                emit(sorted(out.items()))
            cached.cache_clear()
    return digest.hexdigest()


def measure(case, method, repeats, samples, instructions):
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "--worker", case, method,
           "--repeat", str(repeats)]
    memory, check = subprocess.check_output(cmd+["--memory"],text=True).split()
    costs = []
    times = []
    env = dict(os.environ, PYTHONHASHSEED="0", LC_ALL="C")
    for _ in range(samples):
        prefix = ["perf","stat","-x;","-e","instructions:u","--"] if instructions else []
        t = time.perf_counter_ns()
        p = subprocess.run(prefix+cmd,text=True,env=env,capture_output=True,check=True)
        times.append((time.perf_counter_ns()-t)/1e6)
        if p.stdout.strip() != check:
            raise RuntimeError("unstable output")
        if instructions:
            costs.append(int(next(line.split(";")[0] for line in p.stderr.splitlines()
                                  if ";instructions:u;" in line)))
    return check, memory, int(statistics.median(costs)) if costs else "-", round(statistics.median(times),2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", nargs=2)
    parser.add_argument("--memory", action="store_true")
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--samples", type=int, default=3)
    parser.add_argument("--perf", action="store_true")
    args = parser.parse_args()
    if args.worker:
        gc.collect()
        if args.memory:
            tracemalloc.start()
        result = run(*args.worker,args.repeat)
        if args.memory:
            print(tracemalloc.get_traced_memory()[1])
        print(result)
        return
    print("case method digest peak_bytes user_instructions startup_inclusive_ms")
    for case in CASES:
        ref = None
        for method in METHODS:
            if method == "incremental" and case not in ("edit","revisions"):
                continue
            if case == "revisions" and method == "ground":
                continue
            check, *cost = measure(case,method,args.repeat,args.samples,args.perf)
            if ref is not None and ref != check:
                raise RuntimeError((case,method,ref,check))
            ref = check
            print(case,method,check[:12],*cost,flush=True)


if __name__ == "__main__":
    main()
