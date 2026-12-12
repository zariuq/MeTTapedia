#!/usr/bin/env python3
"""Measure successful step-one tcalc projection work on a pinned CeTTa executable.

No comparison here qualifies a new route. All measured runs first have to
agree with the uninstrumented goldens. Ir is a Callgrind instruction count,
not latency. Intervals for different symbols may nest: do not add them up.
"""

import argparse
import hashlib
import json
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path


def workload(n, name):
    seeds = [f"(cell k{i:03d})" for i in range(n)]
    rules = []
    if name.startswith("read-"):
        _, kind, sharing = name.split("-")
        keys = [0 if sharing == "same" else i for i in range(n)]
        if kind == "hit":
            ports = " ".join(f"(cell k{k:03d})" for k in keys)
            rules.append(f"(rule demand (read {ports}))")
        else:
            # Distinct unobservable right sides keep one demand per declaration.
            for i, k in enumerate(keys):
                rules.append(f"(rule r{i} (read (missing k{k:03d})) (make (never r{i})))")
    elif name.startswith("move-"):
        copies = int(name.split("-")[1])
        seeds.append("(phase p0)")
        for i in range(6):
            make = " ".join([f"(phase p{i+1})", *(["(copy)"] * copies)])
            rules.append(f"(rule s{i} (take (phase p{i})) (make {make}))")
    elif name != "setup":
        raise ValueError(f"unknown workload: {name}")
    return "\n".join([*seeds, *rules]) + "\n"


def run(argv, timeout):
    return subprocess.run(argv, capture_output=True, timeout=timeout, check=False)


def checked(argv, timeout):
    p = run(argv, timeout)
    if p.returncode or p.stderr:
        raise ValueError(f"{Path(argv[0]).name} exit={p.returncode}, stderr={p.stderr[-500:]!r}")
    return p.stdout


def ir(path):
    data = path.read_text()
    events = re.findall(r"^events: (.+)$", data, re.M)
    totals = re.findall(r"^totals: (\d+)\s*$", data, re.M)
    if events != ["Ir"] or len(totals) != 1:
        raise ValueError(f"unexpected Callgrind event schema in {path.name}")
    return int(totals[0])


def profile(root, label, cli, toggled, after, golden, timeout):
    out = root / f"{label}.cg"
    log = root / f"{label}.vg"
    args = ["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}", f"--log-file={log}"]
    if toggled:
        args += ["--collect-atstart=no", f"--toggle-collect={toggled}"]
    if after:
        args.append(f"--dump-after={after}")
    if checked([*args, *cli], timeout) != golden:
        raise ValueError(f"{label}: instrumentation changed the answer")
    if not after:
        return ir(out)
    parts = sorted((p for p in root.glob(out.name + ".*") if p.suffix[1:].isdigit()),
                   key=lambda p: int(p.suffix[1:]))
    if any(f"desc: Trigger: --dump-after={after}\n" not in p.read_text() for p in parts):
        raise ValueError(f"{label}: wrong region dump")
    return [ir(p) for p in parts]


def note_calls(cli, timeout, root, pre):
    # The cache calls sp_read_note for each new pattern, but not on a hit.
    # Record the miss marker between opens; do not infer a cache hit from a
    # low instruction count, or from the position of a rule in a fixture.
    script = root / f"{pre}.gdb"
    cmds = ["set pagination off", "set confirm off", "set startup-with-shell off"]
    for sym in ("sp_explore", "tc_explore", "sp_open", "sp_read_note", "sp_commit"):
        cmds.extend([f"break {sym}", "commands", "silent", f'printf "PROJECTION-CALL:{sym}\\n"', "continue", "end"])
    script.write_text("\n".join([*cmds, "run", "quit", ""]))
    p = run(["gdb", "-q", "-nx", "-batch", "-iex", "set auto-load off", "-iex", "set debuginfod enabled off",
             "-x", str(script), "--args", *cli], timeout)
    dump = p.stdout + p.stderr
    if p.returncode or b"not defined" in dump or b"exited normally" not in dump:
        raise ValueError(f"{pre}: could not validate the native explorer and callbacks")
    markers = re.findall(rb"^PROJECTION-CALL:(\w+)$", dump, re.M)
    if markers.count(b"sp_explore") != 1 or b"tc_explore" in markers:
        raise ValueError(f"{pre}: not an exclusively native exploration")
    miss = []
    for m in markers:
        if m == b"sp_open":
            miss.append(False)
        elif m == b"sp_read_note":
            if not miss or miss[-1]:
                raise ValueError("miss marker without a unique cursor open")
            miss[-1] = True
    return miss, markers.count(b"sp_commit")


def summary(xs):
    return {"count": len(xs), "ir": sum(xs), "min": min(xs, default=None), "max": max(xs, default=None),
            "median": statistics.median(xs) if xs else None}


def semantic_observation(output, name, n):
    text = output.decode()
    m = re.search(r"^\(explored \(states (\d+)\) \(work (\d+)\) \(finished true\) \(cycle (true|false)\)\)$", text, re.M)
    if not m:
        raise ValueError(f"{name}: not a finished run")
    states, work, cycle = int(m[1]), int(m[2]), m[3] == "true"
    outcomes = [line for line in text.splitlines() if line.startswith("(outcome")]
    moving = name.startswith("move-")
    hits = name.startswith("read-hit-")
    if states != (7 if moving else 1) or work != states or cycle != hits or len(outcomes) != (0 if hits else 1):
        raise ValueError(f"{name}: wrong state, cycle or terminal count: {states}, {cycle}, {outcomes!r}")
    if outcomes:
        wanted = [f"(cell k{i:03d})" for i in range(n)]
        if moving:
            wanted += ["(phase p6)"] + ["(copy)"] * (6 * int(name.split("-")[1]))
        atoms = re.findall(r"\([^()]+\)", outcomes[0])
        if sorted(atoms) != sorted(wanted) or outcomes[0] != "(outcome " + " ".join(atoms) + ")":
            raise ValueError(f"{name}: wrong terminal occurrence bag")
    return {"states": states, "work": work, "cycle": cycle}


def measure(binary, root, n, name, timeout):
    f = root / f"{name}.tcalc"
    f.write_text(workload(n, name))
    cli = [str(binary), "--lang", "tcalc"]
    rest = ["--profile", "step=one;store=multiset;budget=100000", str(f)]
    private, native = cli + rest, cli + ["--space-engine", "native"] + rest
    expected = checked(private, timeout)
    if checked(native, timeout) != expected:
        raise ValueError(f"{name}: native run does not match the independent route")
    obs = semantic_observation(expected, name, n)
    miss, commits = note_calls(native, timeout, root, name)
    def region(label, symbol, dump=None):
        return profile(root, name+"-"+label, native, symbol, dump, expected, timeout)
    prep = region("seed", "sp_explore", "sp_intern")
    if not prep:
        raise ValueError(f"{name}: initial-state boundary not observed")
    obs.update(seed_to_first_intern_ir=prep[0], commits=commits)
    for route, argv in [("private", private), ("native", native)]:
        obs[route+"_process_ir"] = profile(root, name+"-"+route, argv, None, None, expected, timeout)
        symbol = "sp_explore" if route == "native" else "tc_explore"
        obs[route+"_explore_ir"] = profile(root, name+"-"+route+"-explore", argv, symbol, None, expected, timeout)
        if obs[route+"_explore_ir"] <= 0 or obs[route+"_explore_ir"] > obs[route+"_process_ir"]:
            raise ValueError(f"{name}: invalid {route} explorer interval")
    if name.startswith("read-"):
        parts = region("cursor", "sp_open", "sp_open")
        expected_fills = 1 if name.endswith("-same") else n
        if len(miss) != n or sum(miss) != expected_fills:
            raise ValueError(f"{name}: requested {n} opens / {expected_fills} fills; observed {len(miss)} / {sum(miss)}")
        if len(parts) != len(miss) or not parts or any(v <= 0 for v in parts):
            raise ValueError(f"{name}: callcount/toggle mismatch: {len(parts)}, {len(miss)}")
        obs["cursor_fill"] = summary([v for v, m in zip(parts, miss) if m])
        obs["cursor_reuse"] = summary([v for v, m in zip(parts, miss) if not m])
    if name.startswith("move-") or name == "setup":
        for key, sym in [("physical_add","space_add_atom_id"), ("physical_remove","space_remove_atom_id"),
                         ("successor_commit","sp_commit")]:
            parts = region(key, sym, sym)
            if any(v <= 0 for v in parts) or (key == "successor_commit" and len(parts) != commits):
                raise ValueError(f"{name}: invalid {key} region counters")
            obs[key] = summary(parts)
        copies = int(name.split("-")[1]) if name.startswith("move-") else 0
        expected_add = n + (7 + 6 * copies if name.startswith("move-") else 0)
        expected_remove = 6 if name.startswith("move-") else 0
        if (obs["physical_add"]["count"], obs["physical_remove"]["count"]) != (expected_add, expected_remove):
            raise ValueError(f"{name}: physical edits do not match the visited counted-state path")
    return obs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--size", type=int, default=16)
    parser.add_argument("--timeout", type=float, default=60)
    parser.add_argument("--case", action="append", choices=["setup","read-hit-same","read-hit-distinct",
        "read-miss-same","read-miss-distinct","move-0","move-4"])
    opts = parser.parse_args()
    if not 1 <= opts.size <= 1000 or opts.timeout <= 0:
        raise ValueError("choose a positive timeout and a fixture size between 1 and 1000")
    src = opts.binary.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="tcalc-measure-") as dirname:
        root = Path(dirname)
        binary = root / "cetta"
        shutil.copy2(src, binary)
        with binary.open("rb") as f:
            sha = hashlib.file_digest(f, "sha256").hexdigest()
        print(json.dumps({"binary_sha256": sha, "fixture_size": opts.size, "valgrind": checked(["valgrind","--version"],opts.timeout).decode().strip()}), flush=True)
        for name in opts.case or ["setup","read-hit-same","read-hit-distinct","read-miss-same","read-miss-distinct","move-0","move-4"]:
            print(json.dumps({"case":name, **measure(binary, root, opts.size, name, opts.timeout)}, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"projection measurement failed: {exc}")
