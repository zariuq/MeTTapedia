#!/usr/bin/env python3
"""Independent checks of the finite cases, sharing no code with the Lean program.

  1. The case lists: all nonincreasing lists of positive block sizes with sum plus length at most n.
  2. The formulas: rebuilt here from the description in the README and compared as sets of clauses.
  3. The proofs of small cases: every clause of the LRAT proof is confirmed by its own unit propagation.
  4. Refusals: altered proofs and proofs of another case are not accepted by the Lean program.
  5. Satisfiable neighbours: the first sizes with a model are satisfiable and decode to a graph with all
     properties.

usage: check_cases.py PROGRAM SOLVER DIRECTORY [largest size for steps 1 and 2] [largest size for step 3]
"""
import collections
import itertools
import pathlib
import subprocess
import sys


def fail(text):
    print("FAILED:", text)
    sys.exit(1)


def shapes(budget, cap):
    yield ()
    for b in range(1, min(cap, budget - 1) + 1):
        for rest in shapes(budget - b - 1, b):
            yield (b,) + rest


def atoms(n):
    """Names of the propositional variables, in the numbering of the program (from 1)."""
    e = {("e", u, w): u * n + w + 1 for u in range(n) for w in range(n)}
    p = {("p", u, w, x): n * n + (u * n + w) * n + x + 1 for u in range(n) for w in range(n) for x in range(n)}
    return e, p, lambda a, i: n * n + n ** 3 + i * n + a + 1


def formula(n, blocks, cover):
    """Squares are 0..m-1 in blocks, then the cover (if any), then the other nonsquares."""
    block = [i for i, b in enumerate(blocks) for _ in range(b)]
    m, r = len(block), len(blocks) if cover else 0
    e, p, same = atoms(n)
    E, P = lambda u, w: e["e", u, w], lambda u, w, x: p["p", u, w, x]
    V, S, C, N = range(n), range(m), range(m, m + r), range(m, n)
    F = set()
    add = lambda *c: F.add(frozenset(c))
    for u, w, x in itertools.product(V, V, V):          # p(u,w,x) holds iff u -> x -> w
        add(-P(u, w, x), E(u, x)), add(-P(u, w, x), E(x, w)), add(P(u, w, x), -E(u, x), -E(x, w))
    for u, w in itertools.product(V, V):                # at most one path of length two
        for x, y in itertools.combinations(V, 2):
            add(-P(u, w, x), -P(u, w, y))
    for u in V:
        add(*[E(u, s) for s in S])                      # every vertex has a square successor
        for s in S:
            add(*[P(u, s, x) for x in V])               # every vertex reaches every square
    for v in N:
        add(*[E(s, v) for s in S])                      # every nonsquare has a square predecessor
        for x in V:
            add(-E(v, x), -E(x, v))                     # and does not reach itself
    for i, c in enumerate(C):
        for s in S:
            add(E(c, s) if block[s] == i else -E(c, s))
    for c, d in itertools.combinations(C, 2):
        for w in V:
            add(-E(c, w), -E(d, w))

    def ordered(a, first, second):                      # first >= second, reading left to right
        for i, (x, y) in enumerate(zip(first, second)):
            before = [-same(a, i - 1)] if i else []
            add(*before, x, -y), add(*before, x, y, same(a, i)), add(*before, -x, -y, same(a, i))

    for s in range(m - 1):
        if block[s] == block[s + 1]:
            ordered(s, [E(s, s)] + [E(s, c) for c in C], [E(s + 1, s + 1)] + [E(s + 1, c) for c in C])
    for v in range(m + r, n - 1):
        ordered(v, [E(x, v) for x in [*C, *S]], [E(x, v + 1) for x in [*C, *S]])
    return F


def read_cnf(text):
    head, *lines = text.splitlines()
    clauses = [tuple(map(int, l.split()))[:-1] for l in lines]
    if head.split()[3] != str(len(clauses)):
        fail("clause count in the header")
    return clauses


def confirm(clauses, proof):
    """Check a textual LRAT proof that uses unit propagation only."""
    known = {i + 1: c for i, c in enumerate(clauses)}
    for line in proof.splitlines():
        f = line.split()
        if f[1] == "d":
            for i in f[2:-1]:
                known.pop(int(i), None)
            continue
        cut = f.index("0", 1)
        clause, hints = tuple(map(int, f[1:cut])), list(map(int, f[cut + 1:-1]))
        holds = {-l for l in clause}                     # assume the clause fails
        for h in hints:
            if h < 0:
                return "resolution on a literal is not handled here"
            left = {l for l in known[h] if -l not in holds}
            if not left:
                break
            if len(left) != 1:
                return "a hint is not a unit clause"
            holds |= left
        else:
            return "no conflict"
        if not clause:
            return None
        known[int(f[0])] = clause
    return "no empty clause"


def main():
    program, solver, folder = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
    top, top_proof = (int(sys.argv[4]) if len(sys.argv) > 4 else 11), (int(sys.argv[5]) if len(sys.argv) > 5 else 9)
    run = lambda *a: subprocess.run([program, *map(str, a)], capture_output=True, text=True)
    refuted = {}

    def solve(kind, n, blocks):
        cnf, lrat = folder / "case.cnf", folder / "case.lrat"
        cnf.write_text(run("cnf", kind, n, *blocks).stdout)
        r = subprocess.run([solver, "-q", "--lrat", "--no-binary", cnf, lrat], capture_output=True, text=True)
        return r, lrat

    # 1 and 2
    for n in range(2, 17):
        listed = [tuple(map(int, l.split())) for l in run("list", "cover", n).stdout.splitlines()]
        if len(listed) != len(set(listed)) or set(listed) != {s for s in shapes(n, n) if s}:
            fail(f"case list for {n} vertices")
    compared = 0
    for n in range(2, top + 1):
        cases = [("cover", s) for s in shapes(n, n) if s] + [("plain", (k,)) for k in range(1, n)]
        for kind, blocks in cases:
            got = {frozenset(c) for c in read_cnf(run("cnf", kind, n, *blocks).stdout)}
            if got != formula(n, blocks, kind == "cover"):
                fail(f"formula {kind} {n} {blocks}")
            compared += 1
    print(f"case lists for 2 to 16 vertices agree; {compared} formulas up to {top} vertices agree")

    # 3
    confirmed = 0
    for n in range(2, top_proof + 1):
        for kind, blocks in [("cover", s) for s in shapes(n, n) if s] + [("plain", (k,)) for k in range(1, n)]:
            r, lrat = solve(kind, n, blocks)
            problem = confirm(read_cnf((folder / "case.cnf").read_text()), lrat.read_text())
            if r.returncode != 20 or problem:
                fail(f"proof {kind} {n} {blocks}: {problem}")
            confirmed += 1
    print(f"{confirmed} proofs up to {top_proof} vertices confirmed by separate unit propagation")

    # 4
    r, lrat = solve("cover", 9, (2, 2, 1))
    good = lrat.read_text().splitlines()
    altered = folder / "altered.lrat"
    adds = [i for i, l in enumerate(good) if l.split()[1] != "d"]
    long = [i for i in adds if len(good[i].split()[good[i].split().index("0", 1) + 1:-1]) > 2]

    def attempt(name, lines, *case):
        altered.write_text("\n".join(lines) + "\n")
        r = run("check", *case, altered)
        if (r.returncode, r.stdout.strip()) != (1, "NOT ACCEPTED"):
            fail(f"{name}: {r.returncode} {r.stdout.strip()} {r.stderr.strip()}")
        print("  refused:", name)

    altered.write_text("\n".join(good) + "\n")
    if run("check", "cover", 9, 2, 2, 1, altered).returncode != 0:
        fail("the unaltered proof")
    attempt("the last step removed", good[:-1], "cover", 9, 2, 2, 1)
    attempt("empty proof", [""], "cover", 9, 2, 2, 1)
    attempt("a proof of another case", good, "cover", 9, 3, 1, 1)
    attempt("a proof for another number of vertices", good, "cover", 10, 2, 2, 1)
    i = long[len(long) // 2]
    f = good[i].split()
    cut = f.index("0", 1)
    attempt("one hint removed", good[:i] + [" ".join(f[:cut + 1] + f[cut + 2:])] + good[i + 1:], "cover", 9, 2, 2, 1)
    attempt("cut in the middle of a line", good[:i] + [" ".join(f[:cut])], "cover", 9, 2, 2, 1)
    attempt("only the empty clause, with one hint", ["99999 0 1 0"], "cover", 9, 2, 2, 1)

    # 5
    for kind, n, blocks in [("cover", 17, (3, 3, 2)), ("plain", 11, (7,)), ("plain", 13, (5,))]:
        r, _ = solve(kind, n, blocks)
        if r.returncode != 10:
            fail(f"{kind} {n} {blocks} should be satisfiable")
        true = {int(x) for l in r.stdout.splitlines() if l.startswith("v") for x in l.split()[1:]}
        E = [{w for w in range(n) if u * n + w + 1 in true} for u in range(n)]
        m = sum(blocks)
        paths = collections.Counter((u, w) for u in range(n) for x in E[u] for w in E[x])
        ok = all(paths[u, s] == 1 for u in range(n) for s in range(m)) and max(paths.values()) == 1 \
            and all(not paths[v, v] for v in range(m, n)) \
            and all(any(v in E[s] for s in range(m)) for v in range(m, n)) and all(min(E[u]) < m for u in range(n))
        if kind == "cover":
            cover = [E[m + i] for i in range(len(blocks))]
            ok &= sum(map(len, cover)) == len(set().union(*cover)) and set(range(m)) <= set().union(*cover)
        if not ok:
            fail(f"decoded graph for {kind} {n} {blocks}")
        print(f"  satisfiable, as it should be: {kind} {n} {blocks}")
    for f in ("case.cnf", "case.lrat", "altered.lrat"):
        (folder / f).unlink()
    print("all checks passed")


if __name__ == "__main__":
    main()
