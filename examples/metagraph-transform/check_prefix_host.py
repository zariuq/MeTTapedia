#!/usr/bin/env python3
"""Compare the ground host controls with a CeTTa binary; never count a refusal as execution."""

import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def symbol(value):
    if not isinstance(value, str) or not re.fullmatch(r"[a-z][a-z0-9-]*", value):
        raise ValueError(f"invalid symbol in ground fixture: {value!r}")
    return value


def atom(value):
    return f"({symbol(value)})"


def program(case):
    lines = [atom(seed) for seed in case["seeds"]]
    for rule in case["rules"]:
        parts = [f"(take {atom(x)})" for x in rule["take"]]
        for g in rule["guards"]:
            term = atom(g["atom"])
            if g["kind"] == "absent":
                parts.append(f"(absent {term})")
            elif g["kind"] == "count" and type(g["n"]) is int and g["n"] >= 0:
                parts.append(f"(count {g['n']} {term})")
            else:
                raise ValueError(f"unsupported ground guard: {g!r}")
        parts.extend(f"(make {atom(x)})" for x in rule["make"])
        lines.append(f"(rule {symbol(rule['name'])} {' '.join(parts)})")
    return "\n".join(lines) + "\n"


def golden(result, budget):
    step = result["step"]
    if step not in ("one", "every", "round"):
        raise ValueError(f"unexpected step: {step}")
    region = " (region all)" if step == "every" else ""
    lines = [f"(interpretation (version tcalc@0.1) (step {step}) (ask after-tells)"
             f" (store multiset){region} (matches symmetric) (solver mgu-first-order)"
             f" (observe outcomes) (budget {budget}) (backend c))"]
    for end in result["outcomes"]:
        lines.append("(outcome" + "".join(" " + atom(x) for x in end) + ")")
    lines.append(f"(explored (states {result['states']}) (work {result['work']}) (finished true) (cycle false))")
    return ("\n".join(lines) + "\n").encode()


def trace_file(directory):
    p = directory / "entry.gdb"
    commands = ["set pagination off", "set confirm off", "set startup-with-shell off"]
    for name in ("sp_explore", "tc_explore"):
        commands += [f"break {name}", "commands", "silent", f'printf "PREFIX-ROUTE:{name}\\n"', "continue", "end"]
    p.write_text("\n".join([*commands, "run", "quit", ""]), encoding="utf-8")
    return p


def check_trace(gdb_file, cli, native, refused, timeout, env=None):
    dbg = ["gdb", "-q", "-nx", "-batch", "-iex", "set auto-load off", "-iex",
           "set debuginfod enabled off", "-x", str(gdb_file), "--args", *cli]
    out = subprocess.run(dbg, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout, env=env)
    hits = set(re.findall(rb"^PREFIX-ROUTE:(\w+)$", out.stdout, re.M))
    want = set() if refused else {b"sp_explore" if native else b"tc_explore"}
    if (out.returncode or hits != want or b"not defined" in out.stdout or
            b"Error in sourced command file" in out.stdout or b"[Inferior " not in out.stdout):
        raise ValueError(f"unverified explorer entry (wanted {want}, saw {hits}): {out.stdout[-600:]!r}")
    return "no explorer entered" if refused else next(iter(hits)).decode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("fixture", type=Path, nargs="?", default=Path(__file__).with_name("round-prefix.json"))
    parser.add_argument("--inventory", action="store_true", help="report unavailable native routes without failing the inventory")
    parser.add_argument("--trace", action="store_true", help="verify actual explorer entry using both current C symbols under gdb")
    parser.add_argument("--timeout", type=float, default=30)
    opts = parser.parse_args()
    binary = str(opts.binary.resolve(strict=True))
    data = json.loads(opts.fixture.read_text(encoding="utf-8"))
    if data["version"] != 1 or not data["hosts"]:
        raise ValueError("empty or unsupported suite")
    passed = [0, 0]
    refused = 0
    with open(binary, "rb") as stream:
        print(f"binary sha256: {hashlib.file_digest(stream, 'sha256').hexdigest()}")
    with tempfile.TemporaryDirectory(prefix="round-prefix-") as directory:
        root = Path(directory)
        trace = trace_file(root) if opts.trace else None
        for index, case in enumerate(data["hosts"]):
            source = root / f"case-{index}.tcalc"
            source.write_text(program(case), encoding="utf-8")
            if sorted(r["step"] for r in case["expected"]) != ["every", "one", "round"]:
                raise ValueError(f"missing or repeated discipline in {case['name']}")
            for result in case["expected"]:
                budget = 100
                step = result["step"]
                expected = golden(result, budget)
                for native in (False, True):
                    route = "native" if native else "private"
                    cli = [binary, "--lang", "tcalc", *(["--space-engine", "native"] if native else []),
                           "--profile", f"step={step};store=multiset;budget={budget}", str(source)]
                    run = subprocess.run(cli, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=opts.timeout)
                    refusal = (native and run.returncode == 2 and not run.stdout and
                               run.stderr.startswith(f"error: tcalc on a CeTTa space: (step {step}) ".encode()) and
                               run.stderr.rstrip().endswith(b"its step is not yet run here") and
                               len(run.stderr.splitlines()) == 1)
                    if not refusal and (run.returncode or run.stderr or run.stdout != expected):
                        raise ValueError(f"{case['name']}/{step}/{route}: exit={run.returncode}, expected {expected!r},"
                                         f" got stdout={run.stdout!r}, stderr={run.stderr!r}")
                    entry = check_trace(trace, cli, native, refusal, opts.timeout) if trace else "route entry not traced"
                    if refusal:
                        refused += 1
                    else:
                        passed[int(native)] += 1
                    print(f"{case['name']}/{step}/{route}: {'REFUSED' if refusal else 'MATCH'} ({entry})")
    print(f"private matches={passed[0]}, native matches={passed[1]}, native refusals={refused}")
    return 0 if not refused or opts.inventory else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"prefix host check failed: {exc}")
