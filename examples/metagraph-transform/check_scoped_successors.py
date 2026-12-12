#!/usr/bin/env python3
"""Check scoped open successors through the CLI; compare budgets and terminal bags separately."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess
import tempfile

from check_open_bags_host import canonical
from check_open_ports_host import read_expr
from check_prefix_host import trace_file, check_trace
from scoped_report import expected_report, OPEN_REFUSALS


RESUMPTION_STATES = {
    "guarded-vector-waits": 1,
    "guarded-vector-resumes": 5,
    "guarded-vector-wrong-length": 2,
    "guarded-vector-changed-demand": 3,
    "unifying-vector-can-instantiate": 3,
}


def guarded_resumptions():
    """Same stored unknown; check it without binding, or explicitly unify."""
    choices = ["(choice a)", "(choice b)"]
    prefix = ["(ticket)", "(held $tail)", "(mirror $tail)", "(demand one)", *choices]
    wait = ("(rule resume (take (ticket)) "
            "(read (demand one) (held $tail) (choice $value)) "
            "(check (= $tail (vec $value))) (make (h $value)))")
    reveal = "(read (held $tail) (choice $value)) (tell (= $tail (vec $value)))"

    def completed(value, demand="one"):
        return [*(["(ticket)"] if demand != "one" else [f"(h {value})"]),
                f"(held (vec {value}))", f"(mirror (vec {value}))",
                f"(demand {demand})", *choices]

    answers = [completed(value) for value in ("a", "b")]
    yield "guarded-vector-waits", [*prefix, wait], [prefix], False
    yield "guarded-vector-resumes", [
        *prefix, "(resolve)", wait,
        f"(rule reveal (take (resolve)) {reveal})",
    ], answers, False
    yield "guarded-vector-wrong-length", [
        *prefix, "(resolve)", wait,
        "(rule reveal (take (resolve)) (read (held $tail)) (tell (= $tail (vec a b))))",
    ], [["(ticket)", "(held (vec a b))", "(mirror (vec a b))", "(demand one)", *choices]], False
    yield "guarded-vector-changed-demand", [
        *prefix, "(resolve)", wait,
        f"(rule reveal (take (resolve) (demand one)) {reveal} (make (demand opaque)))",
    ], [completed(value, "opaque") for value in ("a", "b")], False
    yield "unifying-vector-can-instantiate", [
        *prefix,
        "(rule instantiate (take (ticket)) (read (demand one) (held (vec $value)) "
        "(choice $value)) (make (h $value)))",
    ], answers, False


def programs(samples):
    old = json.loads(Path(__file__).with_name("open-bags.json").read_text())
    for case in old["runs"]:
        yield case["name"], case["source"], case["outcomes"], False
    yield from guarded_resumptions()
    yield "ground-read-through-open", [
        "(gate)", "(item $x)", "(mirror $x)",
        "(rule act (take (gate)) (read (item a)) (make (done)))",
    ], [["(done)", "(item a)", "(mirror a)"]], False
    yield "failed-occurs-then-next", [
        "(gate)", "(cell $v)", "(mirror $v)", "(choice a)",
        "(rule no (take (gate)) (read (cell $x)) (tell (= $x (box $x))) (make (bad)))",
        "(rule yes (take (gate)) (read (cell $x) (choice $x)) (make (done)))",
    ], [["(done)", "(cell a)", "(mirror a)", "(choice a)"]], False
    yield "refuse-absence", [
        "(gate)", "(item $v)", "(rule wait (take (gate)) (absent (item forbidden)) (make (bad)))",
    ], [["(gate)", "(item $x)"]], False
    yield "return-to-open-state", [
        "(loop $x)", "(rule renew (take (loop $p)) (make (loop $fresh)))",
    ], [], True
    yield "count-copies-at-shared-tell", [
        "(gate)", "(vote y)", "(vote y)", "(vote $v)", "(mirror $v)",
        "(rule after (take (gate)) (read (mirror $x)) (tell (= $x n)) (count 2 (vote y)) (make (done)))",
    ], [["(vote y)", "(vote y)", "(vote n)", "(mirror n)", "(done)"]], False
    rng = random.Random(217102)
    for k in range(samples):
        opts = rng.sample(["a", "z", "7", "(fruit pear)", "(pair (s 1) k)"], rng.randint(1,3))
        options = [f"(option {v})" for v in opts]
        # An answer remains a bag: duplicate background atoms must survive;
        # equal options are two physical choices leading to one successor.
        if k % 3 == 0:
            options.append(options[0])
        base = ["(extra a)"]*(k%4)
        kept = ["(mirror $x)"]*(k%3+1)
        roots = ["(gate)", "(keep $y)", "(cell $x)", *kept, *options, *base]
        steps = [
            "(rule start (take (gate)) (read (option $v) (cell $x) (keep $y)) "
            "(tell (= $x (box $v $y))) (make (hold $y $fresh $fresh) (ticket $fresh)))",
            "(rule resume (take (hold $y $z $z)) (read (option $w) (ticket $z)) "
            "(tell (= $y $w)) (make (stamp $z $w)))",
            "(rule finish (take (stamp $z $w)) (tell (= $z (seal $w))) (make (checked $w)))",
        ]
        rng.shuffle(roots)
        rng.shuffle(steps)
        answers = [[*base, *options, f"(keep {w})", f"(cell (box {v} {w}))",
                    *[f"(mirror (box {v} {w}))" for _ in kept], f"(ticket (seal {w}))", f"(checked {w})"]
                   for v in opts for w in opts]
        yield f"three-edits-{k}", roots+steps, answers, False
        # Two rules publish the same correlated open bag in different orders.
        # Distinguish renaming each root separately from renaming the whole state.
        # The next rule binds an old root: both branches must update its unselected mirrors.
        nodes = ["$a", "$b", "$w", "$n"]
        edges = [f"(edge {rng.choice(nodes)} {rng.choice(nodes)})" for _ in range(rng.randint(2,5))]
        shuffled = edges.copy()
        rng.shuffle(shuffled)
        roots = ["(gate)", "(root $a $b)", "(keep $a)", "(keep $b)", "(stable x)"]
        def branch(name, atoms):
            return (f"(rule {name} (take (gate)) (read (root $a $b)) "
                    f"(make (running) {' '.join(atoms)}))")
        transition = "(rule close (take (running)) (read (root $a $b)) (tell (= $a (link $b))) (make (closed)))"
        terminal = ["(root (link $b) $b)", "(keep (link $b))", "(keep $b)", "(stable x)", "(closed)",
                    *[e.replace("$a","(link $b)") for e in edges]]
        yield f"shared-graph-{k}", [*roots, branch("left",edges), branch("right",shuffled), transition], [terminal], False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("control", type=Path, help="ordinary binary, private explorer")
    parser.add_argument("candidate", type=Path, help="scoped candidate, explicit hosted explorer")
    parser.add_argument("--scan", type=Path, help="also check full-scan scoped candidate")
    parser.add_argument("--samples", type=int, default=64)
    parser.add_argument("--trace", action="store_true", help="trace entry point of named cases at full budget")
    args = parser.parse_args()
    if args.samples < 0: parser.error("samples must be nonnegative")
    binaries = [(args.control.resolve(strict=True),None)]
    engines=("native","native-candidate-exact")
    binaries.extend((args.candidate.resolve(strict=True),engine) for engine in engines)
    if args.scan:
        binaries.extend((args.scan.resolve(strict=True),engine) for engine in engines)
    def digest(p):
        with p.open("rb") as stream:
            return hashlib.file_digest(stream,"sha256").hexdigest()
    pins = [digest(p) for p,_ in binaries]
    programs_checked = budgets = 0
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        trace = trace_file(root) if args.trace else None
        for name, source, answers, cyclic in programs(args.samples):
            path = root/(name+".tcalc")
            path.write_text("\n".join(source)+"\n")
            expected = {canonical([read_expr(x) for x in roots]) for roots in answers}
            for fuel in (1,2,3,5,11,100):
                profile=f"step=one;store=multiset;budget={fuel}"
                base=[binaries[0][0],"--lang","tcalc","--space-engine","native","--profile",profile,path]
                default=subprocess.run(base,capture_output=True,timeout=30)
                needed=default.returncode==2 and not default.stdout and default.stderr in OPEN_REFUSALS
                if not needed and (default.returncode or default.stderr):
                    raise ValueError(f"{name}/{fuel}: unknown default behavior: {default.stderr!r}")
                for binary,host in binaries:
                    cmd = [binary,"--lang","tcalc",*(["--space-engine",host] if host else []),
                           "--profile",profile+(";store-atoms=open" if host else ""),path]
                    run = subprocess.run(cmd,capture_output=True,timeout=30)
                    if run.returncode or run.stderr:
                        raise ValueError(f"{name}/{fuel}/{host}: {run.returncode}, {run.stdout}, {run.stderr}")
                    if not host:
                        private=run.stdout
                        if not needed and default.stdout!=private:
                            raise ValueError(f"{name}/{fuel}: control providers disagree")
                    elif run.stdout!=expected_report(private,needed):
                        raise ValueError(f"{name}/{fuel}/{host}: report differs: {run.stdout!r} vs {private!r}")
                    if trace and fuel==100 and not name.startswith(("three-edits-","shared-graph-")):
                        check_trace(trace,cmd,bool(host),False,30)
                    if host and fuel==100 and name in ("shared-tell-choice","same-chain-different-presentation"):
                        off=subprocess.run([*cmd[:-2],profile,path],capture_output=True,timeout=30,
                                           env=dict(os.environ,CETTA_TCALC_OPEN_SPACE="1"))
                        if (off.returncode,off.stdout,off.stderr)!=(default.returncode,default.stdout,default.stderr):
                            raise ValueError(f"{name}/{host}: default refusal changed")
                forms = [read_expr(line) for line in private.decode().splitlines()]
                if forms[0][0]!="interpretation" or forms[-1][0]!="explored" or any(t[0]!="outcome" for t in forms[1:-1]):
                    raise ValueError(f"{name}/{fuel}: unrecognized report")
                stat = dict(forms[-1][1:])
                got = {canonical(t[1:]) for t in forms[1:-1]}
                # The legacy profile may print more than one spelling of an
                # equivalent open bag. The raw report comparison above retains
                # that observation. Here the independent oracle is up to renaming.
                if (not got<=expected or int(stat["work"])>fuel or
                        (fuel==100 and (stat["finished"]!="true" or got!=expected or
                         stat["cycle"]!=str(cyclic).lower()))):
                    raise ValueError(f"{name}/{fuel}: wrong terminal classes, charge, or cycle: {private!r}")
                if (fuel == 100 and name in RESUMPTION_STATES and
                        int(stat["states"]) != RESUMPTION_STATES[name]):
                    raise ValueError(f"{name}: binding before the tell or an extra branch: {private!r}")
                budgets+=1
            programs_checked+=1
    if pins!=[digest(p) for p,_ in binaries]:
        raise ValueError("binary changed during qualification")
    print(f"{programs_checked} programs, {budgets} budget comparisons, {budgets*len(binaries)} CLI runs; sha256 {pins}")


if __name__=="__main__":
    main()
