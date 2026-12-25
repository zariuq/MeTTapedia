"""Random programs of the monadic family: construct, check, and compare with a bounded least model.

  python3 -I -B fuzz_regular.py [--programs 300] [--seed 1] [--size 6] [--bound 9]

For each program: construct.py builds a certificate, regular.py checks it, and the answers on all closed
terms up to --size symbols are compared with T_P iterated on the closed terms up to --bound symbols. That
iteration is sound (what it derives is in the least model) and, for atoms on small terms, usually complete;
a disagreement in one direction is an error of the certificate or the checker, in the other it is reported
as not confirmed within the bound.
"""
import argparse, itertools, json, random, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from construct import construct
from regular import Certificate, Invalid, Outside, Program
from tptp import read_text, show


def random_program(rng):
    consts = ["a", "b"][: rng.randint(1, 2)]
    unary = ["f", "g"][: rng.randint(1, 2)]
    binary = ["h"] if rng.random() < 0.4 else []
    preds = ["p", "q", "r", "s"][: rng.randint(2, 4)]
    nullary = ["n", "m"][: rng.randint(0, 2)]
    order = preds + nullary
    rng.shuffle(order)
    lvl = {p: i for i, p in enumerate(order)}  # a strict order to respect the rank conditions
    lines = []

    def lower(p):
        return [q for q in preds if lvl[q] < lvl[p]]

    for k in range(rng.randint(3, 9)):
        p = rng.choice(preds + nullary)
        kind = rng.random()
        if p in nullary:
            ys = lower(p)
            if not ys:
                continue
            q1, q2 = rng.choice(ys), rng.choice(ys)
            lines.append(f"{p} | ~{q1}(Y) | ~{q2}(Y)")
            continue
        if kind < 0.25:
            lines.append(f"{p}({rng.choice(consts)})")
        elif kind < 0.55:
            f = rng.choice(unary)
            q = rng.choice(preds)
            lines.append(f"{p}({f}(X)) | ~{q}(X)")
        elif kind < 0.7:
            f, g = rng.choice(unary), rng.choice(unary)
            q = rng.choice(preds)
            lines.append(f"{p}({f}({g}(X))) | ~{q}(X)")
        elif kind < 0.8 and binary:
            q, r = rng.choice(preds), rng.choice(preds)
            lines.append(f"{p}(h(X,Y)) | ~{q}(X) | ~{r}(Y)")
        elif kind < 0.9 and lower(p):
            q = rng.choice(lower(p))
            lines.append(f"{p}(X) | ~{q}(X)")
        elif nullary and [n for n in nullary if lvl[n] < lvl[p]]:
            n = rng.choice([n for n in nullary if lvl[n] < lvl[p]])
            f = rng.choice(unary)
            q = rng.choice(preds)
            lines.append(f"{p}({f}(X)) | ~{q}(X) | ~{n}")
    return "\n".join(f"cnf(c{i}, axiom, ( {l} ))." for i, l in enumerate(lines))


def terms(funs, n):
    """All closed terms with at most n symbols."""
    by = {1: [(c,) for c, k in funs.items() if k == 0]}
    for size in range(2, n + 1):
        out = []
        for f, k in funs.items():
            if k == 0:
                continue
            for parts in compositions(size - 1, k):
                for kids in itertools.product(*[by.get(p, []) for p in parts]):
                    out.append((f, *kids))
        by[size] = out
    return [t for s in sorted(by) for t in by[s]]


def compositions(total, k):
    if k == 1:
        if total >= 1:
            yield (total,)
        return
    for first in range(1, total - k + 2):
        for rest in compositions(total - first, k - 1):
            yield (first, *rest)


def bounded_least(prog, universe):
    facts, changed = set(), True
    uni = set(universe)
    while changed:
        changed = False
        for name, head, body in prog.rules:
            vs = sorted({x for a in [head] + body for x in vars_of(a)})
            for values in itertools.product(universe, repeat=len(vs)):
                s = dict(zip(vs, values))
                ground = [inst(a, s) for a in body]
                if any(any(t not in uni for t in g[1:]) for g in ground):
                    continue
                if all(g in facts for g in ground):
                    h = inst(head, s)
                    if all(t in uni for t in h[1:]) and h not in facts:
                        facts.add(h)
                        changed = True
    return facts


def vars_of(a):
    out = []

    def go(t):
        if isinstance(t, str):
            out.append(t)
        else:
            for x in t[1:]:
                go(x)
    for t in a[1:]:
        go(t)
    return out


def inst(t, s):
    if isinstance(t, str):
        return s[t]
    return (t[0], *(inst(a, s) for a in t[1:]))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--programs", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--size", type=int, default=5)
    ap.add_argument("--bound", type=int, default=7)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    counts = {"checked": 0, "outside": 0, "rejected": 0, "wrong": 0, "unconfirmed": 0, "empty": 0}
    for i in range(a.programs):
        text = random_program(rng)
        if not text:
            counts["empty"] += 1
            continue
        prog = Program([(st[1], st[2], st[3], "fuzz") for st in read_text(text) if st[0] == "cnf"])
        try:
            data = construct(prog, [])
        except Outside:
            counts["outside"] += 1
            continue
        cert = Certificate(data, prog)
        try:
            cert.check()
        except (Invalid, Outside) as e:
            counts["rejected"] += 1
            print("REJECTED", i, e, "\n" + text)
            continue
        counts["checked"] += 1
        small, big = terms(prog.funs, a.size), terms(prog.funs, a.bound)
        least = bounded_least(prog, big)
        for p, n in prog.preds.items():
            atoms = [(p,)] if n == 0 else [(p, t) for t in small]
            for at in atoms:
                says = cert.holds(at)
                if at in least and not says:
                    counts["wrong"] += 1
                    print("WRONG (derived but not accepted)", i, show(at), "\n" + text)
                elif says and at not in least:
                    counts["unconfirmed"] += 1
    print(json.dumps(counts))
    sys.exit(1 if counts["wrong"] or counts["rejected"] else 0)


if __name__ == "__main__":
    main()
