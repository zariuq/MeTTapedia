#!/usr/bin/env python3
"""Compare ground message delivery in two tcalc stores against occurrence-level exploration."""
import argparse
import hashlib
from pathlib import Path
import random
import re
import subprocess
import tempfile

from check_open_ports_host import read_expr
from check_prefix_host import trace_file, check_trace


def cases(samples):
    yield "competing-duplicates", [("recv", "a", "x"), ("send", "a", "p"), ("send", "a", "p")]
    yield "crossed-delivery", [("recv", "a", "x"), ("recv", "a", "y"), ("send", "a", "p"), ("send", "a", "q")]
    yield "unrelated-residue", [("recv", "a", "x"), ("send", "b", "p"), ("keep", "a", "x")]
    yield "split-channels", [(k, c, v) for c in "ab" for k, v in (("recv", "x"), ("send", "p"))]
    yield "balanced-copies", [("recv", "a", "x"), ("send", "a", "p")] * 8
    yield "empty", []
    rng = random.Random(21709)
    for i in range(samples):
        yield f"generated-{i}", [(rng.choice(("recv", "send", "keep")), rng.choice("ab"), rng.choice("pq"))
                                 for _ in range(rng.randrange(9))]


def successors(atoms):
    # Choose positions, not values: identical sends give distinct choices.
    for i, (op, c, recipient) in enumerate(atoms):
        if op == "recv":
            for j, (other, d, payload) in enumerate(atoms):
                if other == "send" and c == d:
                    rest = [a for k, a in enumerate(atoms) if k != i and k != j]
                    yield tuple(sorted([*rest, ("got", recipient, payload)]))


def explore(atoms):
    root = tuple(sorted(atoms))
    layers, layer, final = [], {root}, set()
    seen = {root}
    while layer:
        layers.append(layer)
        later = set()
        for state in layer:
            moves = set(successors(state))
            if not moves:
                final.add(state)
            later.update(moves)
        layer = later - seen
        seen.update(layer)
    return layers, final


def read_run(binary, path, budget, native, trace):
    cli = [binary, "--lang", "tcalc"]
    if native:
        cli.extend(["--space-engine", "native"])
    cli.extend(["--profile", f"step=one;store=multiset;budget={budget}", path])
    if trace is not None:
        check_trace(trace, cli, native, False, 45)
    result = subprocess.run(cli,
                            capture_output=True, text=True, timeout=30, check=True)
    if result.stderr:
        raise ValueError(f"{path.name}: {result.stderr}")
    forms = [read_expr(line) for line in result.stdout.splitlines()]
    expected = ("interpretation", ("version", "tcalc@0.1"), ("step", "one"), ("ask", "after-tells"),
                ("store", "multiset"), ("matches", "symmetric"), ("solver", "mgu-first-order"),
                ("observe", "outcomes"), ("budget", str(budget)), ("backend", "c"))
    if forms[0] != expected or forms[-1][0] != "explored" or any(x[0] != "outcome" for x in forms[1:-1]):
        raise ValueError(f"{path.name}: unexpected report {forms}")
    stat = dict(forms[-1][1:])
    if set(stat) != {"states", "work", "finished", "cycle"} or stat["cycle"] != "false":
        raise ValueError(stat)
    return result.stdout, stat, [tuple(sorted(x[1:])) for x in forms[1:-1]]


def root_offers(binary, path, atoms):
    # Implementation diagnostic for a symbol-bearing native provider. This
    # callback count is not the semantic number of occurrence-level choices.
    script = path.with_suffix(".gdb")
    script.write_text("\n".join(("set pagination off", "set confirm off", "set startup-with-shell off",
                                 "set $offers = 0", "break sp_commit", "commands", "silent",
                                 "set $offers = $offers + 1", "continue", "end", "run",
                                 'printf "NATIVE-COMMIT-OFFERS %u\\n", $offers', "")))
    probe = subprocess.run(["gdb", "-q", "-nx", "-batch", "-iex", "set auto-load off",
                            "-iex", "set debuginfod enabled off", "-x", script, "--args", binary,
                            "--lang", "tcalc", "--space-engine", "native", "--profile",
                            "step=one;store=multiset;budget=1", path], capture_output=True,
                           text=True, timeout=45, check=True)
    counters = re.findall(r"^NATIVE-COMMIT-OFFERS (\d+)$", probe.stdout, re.M)
    if len(counters) != 1 or "exited normally" not in probe.stdout or "not defined" in probe.stderr:
        raise ValueError(f"{path.name}: native callback probe unavailable: {probe.stdout} {probe.stderr}")
    moves = list(successors(atoms))
    print(f"{path.stem}: {len(moves)} participant choices, {counters[0]} native commit callbacks, "
          f"{len(set(moves))} successor bags")


def check_case(binary, path, atoms, trace, offers):
    lines = ["(" + " ".join(atom) + ")" for atom in atoms]
    lines.append("(rule deliver (take (recv $c $who) (send $c $what)) (make (got $who $what)))")
    path.write_text("\n".join(lines) + "\n")
    layers, final = explore(atoms)
    size = sum(map(len, layers))
    if final != layers[-1]:
        raise ValueError("the ground delivery profile should have uniform terminal depth")
    # At a complete breadth-first layer boundary the discovered inventory is
    # independent of neighbour order. Inside a layer compare both real stores.
    ends, total = {0: 1}, 0
    for i, layer in enumerate(layers):
        total += len(layer)
        ends[total] = total + (len(layers[i+1]) if i+1 < len(layers) else 0)
    budgets = sorted({1, size, size+1, *(n for k in ends for n in (k-1, k, k+1) if n > 0)})
    for budget in budgets:
        reports = [read_run(binary, path, budget, native, trace if budget == size else None)
                   for native in (False, True)]
        for _, stat, outcomes in reports:
            work, states = int(stat["work"]), int(stat["states"])
            if (work != min(size, budget) or stat["finished"] != str(work == size).lower() or
                    not work <= states <= size or (work in ends and states != ends[work]) or
                    not set(outcomes) <= final or len(set(outcomes)) != len(outcomes) or
                    len(outcomes) != max(0, work - (size - len(final)))):
                raise ValueError(f"{path.stem}/{budget}: {stat}, {outcomes}, reference {ends}, {final}")
        if reports[0][0] != reports[1][0]:
            raise ValueError(f"{path.stem}/{budget}: ordered explorer reports differ: {reports}")
    if path.stem == "competing-duplicates" and (len(list(successors(atoms))), len(final)) != (2,1):
        raise ValueError("duplicates control")
    if path.stem == "crossed-delivery" and (len(list(successors(atoms))), len(final), size) != (4,2,7):
        raise ValueError("pairing control")
    if offers:
        root_offers(binary, path, atoms)
    return len(budgets), size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--samples", type=int, default=64)
    parser.add_argument("--trace", action="store_true", help="verify both entry points on every named case with GDB")
    parser.add_argument("--offers", action="store_true", help="count sp_commit callbacks for the first native expansion")
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    if args.samples < 0:
        parser.error("--samples must be nonnegative")
    programs = runs = states = 0
    with tempfile.TemporaryDirectory() as work:
        trace = trace_file(Path(work)) if args.trace else None
        for name, atoms in cases(args.samples):
            n, s = check_case(binary, Path(work) / (name+".tcalc"), atoms,
                              None if name.startswith("generated-") else trace,
                              args.offers and name in ("competing-duplicates", "crossed-delivery", "balanced-copies"))
            programs += 1
            runs += 2*n
            states += s
    print(f"{programs} programs; {states} reference states; {runs} passing CLI runs; "
          f"sha256={hashlib.sha256(binary.read_bytes()).hexdigest()}")


if __name__ == "__main__":
    main()
