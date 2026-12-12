#!/usr/bin/env python3
"""Exercise the same one-gate source rules as OpenPortCheck on a CeTTa binary."""
import argparse
from collections import Counter
import hashlib
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_prefix_host import check_trace, trace_file


def read_expr(text):
    tokens = re.findall(r"[()]|[^\s()]+", text)
    stack, roots = [], []
    for t in tokens:
        if t == "(":
            stack.append([])
        elif t == ")":
            if not stack:
                raise ValueError(f"unmatched ')' in {text!r}")
            expr = tuple(stack.pop())
            (stack[-1] if stack else roots).append(expr)
        else:
            (stack[-1] if stack else roots).append(t)
    if stack or len(roots) != 1:
        raise ValueError(f"expected a single complete expression: {text!r}")
    return roots[0]


def is_var(x):
    return isinstance(x, str) and x.startswith(("?", "$"))


def has_var(x):
    return any(map(has_var, x)) if isinstance(x, tuple) else is_var(x)


def align(a, b, left, right):
    if is_var(a) or is_var(b):
        return (is_var(a) and is_var(b)
                and left.setdefault(a, b) == b and right.setdefault(b, a) == a)
    if isinstance(a, tuple) and isinstance(b, tuple):
        return len(a) == len(b) and all(align(x, y, left, right) for x, y in zip(a, b))
    return a == b


def bag_agrees(got, expected):
    return len(got) == len(expected) and any(
        align(tuple(got), order, {}, {}) for order in permutations(expected))


def source(law):
    reads = " ".join(pat for _, pat in law["reads"])
    inputs = f" (read {reads})" if reads else ""
    constraints = "".join(f' ({op} (= {q["formal"]} {q["want"]}))'
                          for key, op in (("binds", "tell"), ("asks", "check")) for q in law[key])
    return "\n".join([*law["seeds"], f"(rule fire (take (gate)){inputs}{constraints} (make (done)))", ""])


def check(run, name, timing, expected, budget):
    lines = run.stdout.decode().splitlines()
    header = (f"(interpretation (version tcalc@0.1) (step one) (ask {timing}-tells) (store multiset)"
              f" (matches symmetric) (solver mgu-first-order) (observe outcomes) (budget {budget}) (backend c))")
    n = 1 + int(expected["fires"])
    stop = f"(explored (states {n}) (work {n}) (finished true) (cycle false))"
    if run.returncode or run.stderr or len(lines) != 3 or lines[0] != header or lines[2] != stop:
        raise ValueError(f"{name}/{timing}: exit={run.returncode}, stdout={run.stdout!r}, stderr={run.stderr!r}")
    outcome = read_expr(lines[1])
    if not isinstance(outcome, tuple) or outcome[:1] != ("outcome",) or not bag_agrees(
            outcome[1:], [read_expr(term) for term in expected["atoms"]]):
        raise ValueError(f"{name}/{timing}: wrong outcome, multiplicity, or shared unknowns: {lines[1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("fixture", type=Path, nargs="?", default=Path(__file__).with_name("open-ports.json"))
    parser.add_argument("--inventory", action="store_true", help="report explicit native refusals separately")
    parser.add_argument("--trace", action="store_true", help="verify actual explorer entry with gdb")
    opts = parser.parse_args()
    binary = str(opts.binary.resolve(strict=True))
    cases = json.loads(opts.fixture.read_text())
    if cases["version"] != 1 or not cases["laws"]:
        raise ValueError("empty or unsupported suite")
    budget, timeout = 100, 45
    counts = Counter()
    with open(binary, "rb") as f:
        print(f"binary sha256: {hashlib.file_digest(f, 'sha256').hexdigest()}", flush=True)
    with tempfile.TemporaryDirectory(prefix="open-port-rules-") as dirname:
        folder = Path(dirname)
        trace = trace_file(folder) if opts.trace else None
        for ix, law in enumerate(cases["laws"]):
            file = folder / f"{ix}.tcalc"
            file.write_text(source(law))
            for timing in ("before", "after"):
                output = None
                for native in (False, True):
                    route = "native" if native else "private"
                    cli = [binary, "--lang", "tcalc", *(["--space-engine", "native"] if native else []),
                           "--profile", f"step=one;ask={timing}-tells;store=multiset;budget={budget}", str(file)]
                    run = subprocess.run(cli, capture_output=True, timeout=timeout)
                    refused = (native and run.returncode == 2 and not run.stdout and run.stderr ==
                               b"error: tcalc on a CeTTa space: an initial atom has unknowns, which this store does not hold yet\n"
                               and any(has_var(read_expr(fact)) for fact in law["seeds"]))
                    if not refused:
                        check(run, law["name"], timing, law[timing], budget)
                        if native and run.stdout != output:
                            raise ValueError(f"{law['name']}/{timing}: routes disagree byte for byte")
                        output = run.stdout
                    entry = check_trace(trace, cli, native, refused, timeout) if trace else "untraced"
                    counts[(route, refused)] += 1
                    print(f"{law['name']}/{timing}/{route}: {'REFUSED' if refused else 'MATCH'} ({entry})", flush=True)
    print(f"private matches={counts['private',False]}, native matches={counts['native',False]},"
          f" native refusals={counts['native',True]}")
    return 0 if opts.inventory or counts["native",True] == 0 else 1


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, KeyError, ValueError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"open port host check failed: {exc}")
