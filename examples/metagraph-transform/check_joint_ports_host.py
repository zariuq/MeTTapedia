#!/usr/bin/env python3
"""Compare finite existential path queries with ordinary isolated tcalc firings.

Each source rule chooses constructors and equates *whole enclosing patterns*
to roots. Successful tells die with the probe; they do not instantiate the
caller's space. Locals-only and resident open inputs are separate routes.
"""
import argparse
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check_open_ports_host import align, has_var, read_expr
from check_prefix_host import check_trace, trace_file


def render(t):
    return "(" + " ".join(map(render, t)) + ")" if isinstance(t, tuple) else t


def variables(t):
    if isinstance(t, tuple):
        return set().union(*(variables(x) for x in t))
    if not re.fullmatch(r"\$?[A-Za-z0-9_-]+", t):
        raise ValueError(f"unsupported fixture atom: {t!r}")
    return {t} if t.startswith("$") else set()


def renamed(t, env):
    return tuple(renamed(x, env) for x in t) if isinstance(t, tuple) else env.get(t, t)


def named_heads(term):
    if not isinstance(term, tuple):
        return []
    return [(term[0],len(term)-1), *(h for t in term[1:] for h in named_heads(t))]


def program(case, resident, synthesized):
    roots = list(map(read_expr, case["seeds"]))
    known = [(read_expr(a), read_expr(b)) for a, b in case["known"]]
    asks = [(q["o"], tuple(q["path"]), read_expr(q["want"])) for q in case["asks"]]
    vs = sorted(set().union(*(variables(t) for t in
                roots + [x for e in known for x in e] + [v for _, _, v in asks])))
    env = {v: f"$s{i}" for i, v in enumerate(vs)}
    facts = [("gate",)]
    takes = facts.copy()
    if resident:
        # Seed variables live across occurrences, not in the rule-local frame.
        state_names = {v: f"$u{i}" for i, v in enumerate(vs)}
        facts += [("env", *(state_names[v] for v in vs))]
        takes += [("env", *(env[v] for v in vs))]
        facts += [("root", str(i), renamed(t, state_names)) for i, t in enumerate(roots)]
        takes += [("root", str(i), f"$r{i}") for i in range(len(roots))]
    lines = [render(f) for f in facts]
    demanded = {}
    for o, path, _ in asks:
        if not 0 <= o < len(roots):
            break
        for depth, port in enumerate(path):
            if port < 0:
                raise ValueError("negative port")
            demanded.setdefault((o, path[:depth]), set()).add(port)
    else:
        keys = list(demanded)
        fs = case["heads"]
        if synthesized:
            ports = [i for _,p,_ in asks for i in p]
            inputs = [x for e in known for x in e] + [v for _,_,v in asks] + [roots[o] for o,_,_ in asks]
            fs = list(dict.fromkeys([("port",max(ports)+1), *(h for t in inputs for h in named_heads(t))])) if ports else []
        for tag, n in fs:
            if not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]*", tag) or type(n) != int or n < 0:
                raise ValueError("invalid constructor")
        menus = [[(tag, n) for tag, n in fs if max(demanded[k]) < n] for k in keys]
        for rule_id, heads in enumerate(product(*menus)):
            shape = dict(zip(keys, heads))
            eqs = [(renamed(a, env), renamed(b, env)) for a, b in known]
            for at, (o, path, target) in enumerate(asks):
                term = renamed(target, env)
                for depth in reversed(range(len(path))):
                    tag, n = shape[o, path[:depth]]
                    children = [f"$h{at}_{depth}_{i}" for i in range(n)]
                    children[path[depth]] = term
                    term = (tag, *children)
                source = f"$r{o}" if resident else renamed(roots[o], env)
                eqs.append((source, term))
            tell = " (tell " + " ".join(render(("=", a, b)) for a,b in eqs) + ")" if eqs else ""
            lines.append(f"(rule try{rule_id} (take {' '.join(map(render,takes))}){tell} (make (witness)))")
    if len(lines) == len(facts):
        # No constructor vector (or a missing root); not an empty successful rule.
        lines.append("(rule unavailable (take (missing)) (make (witness)))")
    return "\n".join(lines)+"\n", facts


def key(t):
    return (t[0], t[1] if t[0] == "root" else "")


def verify(proc, fires, facts, budget):
    lines = proc.stdout.decode().splitlines()
    count = 2 if fires else 1
    header = (f"(interpretation (version tcalc@0.1) (step one) (ask after-tells) (store multiset)"
              f" (matches symmetric) (solver mgu-first-order) (observe outcomes) (budget {budget}) (backend c))")
    footer = f"(explored (states {count}) (work {count}) (finished true) (cycle false))"
    if proc.returncode or proc.stderr or len(lines) != 3 or lines[0] != header or lines[-1] != footer:
        raise ValueError(f"exit={proc.returncode}, stdout={proc.stdout[-350:]!r}, stderr={proc.stderr[-350:]!r}")
    got = read_expr(lines[1])
    if not isinstance(got, tuple) or not got or got[0] != "outcome":
        raise ValueError("expected one terminal outcome")
    want = [("witness",)] if fires else facts
    if not align(tuple(sorted(got[1:],key=key)), tuple(sorted(want,key=key)), {}, {}):
        raise ValueError(f"wrong outcome, occurrence count or variable sharing: {lines[1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--fixture", type=Path, default=Path(__file__).with_name("joint-ports.json"))
    parser.add_argument("--inventory", action="store_true", help="record explicit unsupported native inputs")
    parser.add_argument("--trace", action="store_true", help="check the entered explorer using debugger symbols")
    parser.add_argument("--timeout", type=float)
    opts = parser.parse_args()
    binary = opts.binary.resolve(strict=True)
    data = json.loads(opts.fixture.read_text())
    if data["version"] != 1 or not data["cases"]:
        raise ValueError("empty or unsupported suite")
    counts = Counter()
    sha = lambda: hashlib.sha256(binary.read_bytes()).hexdigest()
    pin = sha()
    with tempfile.TemporaryDirectory(prefix="joint-port-rules-") as work:
        path = Path(work)
        trace = trace_file(path) if opts.trace else None
        for case in data["cases"]:
            for resident, synthesized in product((False,True),repeat=2):
                kind = ("resident" if resident else "locals-only") + ("/finite" if synthesized else "/listed")
                src, facts = program(case, resident, synthesized)
                expected = case["exactAnswer"] in ("entailed","undecided") if synthesized else case["raw"]
                source = path/"query.tcalc"
                source.write_text(src)
                for native in (False, True):
                    route = "native" if native else "private"
                    cli = [str(binary), "--lang", "tcalc", *(["--space-engine","native"] if native else []),
                           "--profile", "step=one;store=multiset;budget=10", str(source)]
                    proc = subprocess.run(cli, capture_output=True, timeout=opts.timeout)
                    refusal = (native and any(map(has_var, facts)) and proc.returncode == 2 and not proc.stdout and
                               proc.stderr == b"error: tcalc on a CeTTa space: an initial atom has unknowns, which this store does not hold yet\n")
                    try:
                        if not refusal:
                            verify(proc, expected, facts, 10)
                        if trace:
                            check_trace(trace, cli, native, refusal, opts.timeout)
                    except (ValueError, KeyError, IndexError) as exc:
                        raise ValueError(f"{case['name']}/{kind}/{route}: {exc}") from exc
                    counts[kind,route,"refusal" if refusal else "match"] += 1
    if sha() != pin:
        raise ValueError("binary changed during the comparison")
    print(f"binary {pin}; traced={opts.trace}")
    for k,n in sorted(counts.items()):
        print("/".join(k), n)
    return int(not opts.inventory and any(k[2] == "refusal" for k in counts))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        sys.exit(f"joint-port host check failed: {exc}")
