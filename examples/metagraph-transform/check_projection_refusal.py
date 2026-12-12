#!/usr/bin/env python3
"""Check working, budget-cut, and refused projections using a fault-injected CLI."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_open_ports_host import read_expr


BUILD = """
.PHONY: build-projection-probe
build-projection-probe:
	@test -n "$(filter native/tcalc/tcalc_space.%,$(CONFIG_BIN_OBJ))"
	$(CC) $(CPPFLAGS) $(CFLAGS) -c -o "$(PROBE).o" "$(WRAPPER)"
	$(CC) $(CFLAGS) $(CETTA_EXPORT_LDFLAGS) -Wl,--wrap=cetta_tcalc_space_run_file,--wrap=space_add_atom_id,--wrap=space_add_atom_ids_batch,--wrap=realloc -o "$(PROBE)" "$(PROBE).o" $(CONFIG_BIN_OBJ) $(BRIDGE_DEPS) $(LDFLAGS)
"""

def expand(atoms, bag):
    out = []
    for i, n in bag:
        if not (0 <= i < len(atoms) and n > 0):
            raise ValueError(f"invalid counted atom {i}, {n}")
        out.extend([atoms[i]] * n)
    return out


def program(p):
    atoms = p["atoms"]
    lines = expand(atoms, p["input"])
    lines.extend(f"(halt {atoms[i]})" for i in p["halt"])
    for i, r in enumerate(p["rules"]):
        body = " ".join(f"({op} {' '.join(expand(atoms, r[op]))})"
                        for op in ("take", "make") if r[op])
        lines.append(f"(rule r{i} {body})")
    return "\n".join(lines) + "\n"


def attempt(binary, path, fuel, growth, timeout):
    args = [str(binary), "--lang", "tcalc", "--space-engine", "native", "--profile",
            f"step=one;store=multiset;budget={fuel}", str(path)]
    return subprocess.run(args, env={**os.environ, "PROJECTION_FAIL_GROWTH": str(growth)},
                          capture_output=True, text=True, timeout=timeout)


def check(proc, p, c):
    fuel, growth = c["fuel"], c["growth"]
    stderr = proc.stderr.splitlines()
    trace = re.fullmatch(r"projection-probe growths=(\d+) refusals=(\d+) add-calls=(\d+)",
                         stderr[-1] if stderr else "")
    if not trace:
        raise ValueError("missing injection witness")
    got_growths, refusals, adds = map(int, trace.groups())
    if fuel == 0:
        # The mathematical zero budget is valid; this CLI profile excludes it.
        if (proc.returncode, proc.stdout, stderr[:-1], got_growths, refusals, adds) != (
                2, "", ["error: the profile value budget=0 is not one this axis takes"], 0, 0, 0):
            raise ValueError("unexpected zero-budget route")
        return "profile refusal"
    refused = c["cut"] == "refused"
    if refusals != int(refused) or refused and (got_growths != growth or adds == 0):
        raise ValueError(f"wrong injection witness: {trace[0]}")
    if proc.returncode != int(refused) or len(stderr) != 1:
        raise ValueError(f"exit {proc.returncode}; stderr {stderr}; stdout {proc.stdout}")
    lines = proc.stdout.splitlines()
    header = (f"(interpretation (version tcalc@0.1) (step one) (ask after-tells) (store multiset)"
              f" (matches symmetric) (solver mgu-first-order) (observe outcomes) (budget {fuel}) (backend c))")
    tail = (f"(explored (states {c['states']}) (work {c['work']}) "
            f"(finished {'true' if c['cut'] == 'finished' else 'false'}) (cycle false)"
            + (" (memory exhausted))" if refused else ")"))
    if len(lines) < 2 or lines[0] != header or lines[-1] != tail:
        raise ValueError(f"wanted {tail}; got {proc.stdout}")
    got = []
    for line in lines[1:-1]:
        expr = read_expr(line)
        if not isinstance(expr, tuple) or expr[:1] != ("outcome",):
            raise ValueError(f"invalid outcome {line!r}")
        got.append(Counter(expr[1:]))
    want = [Counter(map(read_expr, expand(p["atoms"], bag))) for bag in c["terminals"]]
    if got != want:
        raise ValueError(f"wrong terminal occurrences: {got} vs {want}")
    return c["cut"]


def headroom(probe, root, timeout):
    # Both endpoints have 64 occurrences. The private allocator's choice
    # is not an output contract: a mover that avoids growth can succeed.
    for take, put in ((1, 0), (0, 1)):
        p = dict(atoms=["(a)", "(b)"], input=[[0, 1], [1, 63]], halt=[],
                 rules=[dict(take=[[take, 1]], make=[[put, 1]])])
        path = root / "capacity.tcalc"
        path.write_text(program(p))
        observed = []
        for growth in (0, 2):
            proc = attempt(probe, path, 2, growth, timeout)
            if proc.returncode == 1 and growth:
                cut, states, terms = "refused", 2, []
            elif take == 1:  # More b occurrences can still be taken.
                cut, states, terms = "budget", 3, []
            else:
                cut, states, terms = "finished", 2, [[[1, 64]]]
            check(proc, p, dict(fuel=2, growth=growth, cut=cut, states=states,
                                work=2, terminals=terms))
            observed.append((cut, int(re.search(r"growths=(\d+)", proc.stderr)[1])))
        if (observed[0][1] >= 2) != (observed[1][0] == "refused"):
            raise ValueError(f"unconfirmed growth/refusal pair: {observed}")
        print(f"64-to-64 {p['atoms'][take]} -> {p['atoms'][put]}: {observed}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--probe", type=Path, help="already-instrumented complete CLI")
    source.add_argument("--source", type=Path, help="configured and built hosted-tcalc source tree")
    parser.add_argument("--fixture", type=Path, default=Path(__file__).with_name("projection-refusal.json"))
    parser.add_argument("--timeout", type=float, help="optional timeout per run in seconds")
    parser.add_argument("--headroom", action="store_true", help="also measure transient occurrence-buffer growth")
    args = parser.parse_args()
    data = json.loads(args.fixture.read_text())
    if data["version"] != 1 or not data["programs"]:
        raise ValueError("unsupported or empty suite")
    failures = 0
    counts = Counter()
    with tempfile.TemporaryDirectory(prefix="projection-refusal-") as work:
        root = Path(work)
        if args.probe:
            probe = args.probe.resolve(strict=True)
        else:
            probe = root / "probe"
            wrapper = Path(__file__).with_name("fault_projection_write.c").resolve()
            subprocess.run(["make", "-s", "-f", "Makefile", "-f", "-", f"PROBE={probe}",
                            f"WRAPPER={wrapper}", "build-projection-probe"], input=BUILD,
                           cwd=args.source.resolve(strict=True), text=True, check=True)
        for i, p in enumerate(data["programs"]):
            path = root / f"case-{i}.tcalc"
            path.write_text(program(p))
            for c in p["checks"]:
                try:
                    result = attempt(probe, path, c["fuel"], c["growth"], args.timeout)
                    counts[check(result, p, c)] += 1
                except ValueError as exc:
                    failures += 1
                    print(f"{p['name']} fuel={c['fuel']} growth={c['growth']}: {exc}", file=sys.stderr)
        if args.headroom:
            headroom(probe, root, args.timeout)
    print(f"observations: {dict(counts)}, mismatches={failures}")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
