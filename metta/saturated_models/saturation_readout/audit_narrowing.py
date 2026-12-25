"""Differential audit of the narrowing solver and of the clause check, against ground evaluation.

  python3 -I -B audit_narrowing.py [--systems 400] [--goals 6] [--seed 1] [--clauses 0] [--without STEP ...]

`eqlogic.solve` returns substitutions that are claimed to cover, modulo a convergent rewrite system, every
solution of its goals. Four steps of it are optimizations whose correctness is an argument: pruning, variable
elimination, decomposition below constructors, and subsumption. The reference here uses none of them.

Solver level: random convergent systems (projections, erasing, duplicating and non-linear left sides, ground
rules, collapses) and random goals that share variables. Every tuple of small ground normal forms that solves
the goals must be an instance, modulo the system, of a returned substitution; every returned substitution must
solve the goals. A solution that is not covered is searched again with larger instances before it is reported,
then the goals and the rules are reduced while the loss persists.

Clause level (--clauses N): random problems of unit equations, unit facts and clauses with up to two
conclusions. The verdict of negsel.py must agree with second_reader.py, which shares no code with it: a clause
that "holds" has no false instance, and the witness of a "false" clause is false by direct evaluation.

Named fixtures always run. --without switches a step off (prune, eliminate, decompose, subsume), to see which
step a loss comes from.
"""
import argparse, itertools, random, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from eqlogic import LPO, TRS, Open, is_var, orient, solve, subst, variables
from tptp import show

SIG = {"a": 0, "b": 0, "c": 1, "d": 1, "f": 1, "g": 1, "k": 1, "h": 2}
CONS = ["a", "b", "c", "d"]


# ---------------------------------------------------------------------------------- the ground reference


def pool(trs, size, sig=SIG, cap=100_000):
    """All ground normal forms with at most `size` symbols, smallest first."""
    by = {n: [] for n in range(1, size + 1)}
    for n in range(1, size + 1):
        for f, k in sorted(sig.items()):
            if k == 0:
                args = [()] if n == 1 else []
            elif k == 1:
                args = ((t,) for t in by.get(n - 1, []))
            else:
                args = ((s, t) for m in range(1, n - 1) for s in by[m] for t in by[n - 1 - m])
            for ar in args:
                t = (f, *ar)
                if trs.step_root(t) is None:
                    by[n].append(t)
        if sum(map(len, by.values())) > cap:
            break
    return [t for n in range(1, size + 1) for t in by[n]]


def covers(theta, names, target, trs, terms, defined):
    """Is target an instance of theta on names, modulo trs, with values taken from terms?"""
    rho, rest, todo = {}, [], [(theta.get(x, x), t) for x, t in zip(names, target)]
    while todo:
        p, t = todo.pop()
        if is_var(p):
            if rho.setdefault(p, t) != t:
                return False
        elif (p[0], len(p)) not in defined:
            if p[0] != t[0] or len(p) != len(t):
                return False
            todo.extend(zip(p[1:], t[1:]))
        else:
            rest.append((p, t))
    free = [v for v in dict.fromkeys(v for p, _ in rest for v in variables(p)) if v not in rho]
    if len(free) > 2:
        terms = terms[:60]
    for vals in itertools.product(terms, repeat=len(free)):
        r = {**rho, **dict(zip(free, vals))}
        if all(trs.normal(subst(p, r)) == t for p, t in rest):
            return True
    return False


def lost(goals, trs, small, large, options, stats=None):
    """(kind, detail) of the first violated claim, or None; raises Open if the solver does not finish."""
    names = variables(("g", *[t for g in goals for t in g]))
    out = solve(goals, trs, names, depth=5, budget=20_000, **options)
    defined = {(l[0], len(l)) for l, _ in trs.rules}
    for theta in out:
        for s, t in goals:
            if trs.normal(subst(s, theta)) != trs.normal(subst(t, theta)):
                return "wrong", theta
    values = small if len(names) < 3 else small[:16]
    hits = 0
    for sigma in itertools.product(values, repeat=len(names)):
        rho = dict(zip(names, sigma))
        if all(trs.normal(subst(s, rho)) == trs.normal(subst(t, rho)) for s, t in goals):
            if not any(covers(theta, names, sigma, trs, small, defined) for theta in out) and \
               not any(covers(theta, names, sigma, trs, large, defined) for theta in out):
                return "lost", rho
            hits += 1
    if stats is not None and hits:
        stats["with solutions"] += 1
        stats["ground solutions"] += hits
        stats["several unifiers"] += len(out) > 1
    return None


# ---------------------------------------------------------------------------------- generators


def term(rng, depth, syms, vs, p_var=0.35):
    if depth == 0 or rng.random() < p_var:
        return rng.choice(vs) if vs and rng.random() < 0.8 else (rng.choice(["a", "b"]),)
    f = rng.choice(syms)
    return (f, *[term(rng, depth - 1, syms, vs, p_var) for _ in range(SIG[f])])


def system(rng):
    """A convergent system biased to the shapes that interact with pruning and elimination."""
    symbols = rng.sample(["a", "b", "c", "d"], 4) + rng.sample(["f", "g", "k", "h"], 4)
    order = LPO({s: i for i, s in enumerate(symbols)})
    rules = []
    for _ in range(rng.randint(1, 5)):
        f = rng.choice(["f", "f", "g", "g", "k", "h"])
        kind = rng.random()
        if SIG[f] == 2:
            l = rng.choice([("h", "U", "U"), ("h", ("c", "U"), "V"), ("h", "U", (rng.choice(["a", "b"]),)), ("h", ("d", "U"), ("c", "V"))])
        elif kind < 0.6:
            l = (f, (rng.choice(["c", "d"]), "U"))
        elif kind < 0.85:
            l = (f, (rng.choice(["a", "b"]),))
        else:
            l = (f, (rng.choice(["f", "g", "k"]), "U"))
        vs = variables(l)
        r = rng.choice(vs) if vs and rng.random() < 0.45 else term(rng, 2, ["c", "d", "f", "g", "h"], vs, 0.5)
        rules.append((l, r))
    try:
        rules = orient(rules, order)
        trs = TRS(rules) if rules else None
    except ValueError:
        return None
    if trs is None or trs.joinable_pairs():
        return None
    trs.precedence = symbols[::-1]  # largest first
    return trs


def goals_for(rng, trs):
    vs = ["X", "Y", "Z"][:rng.choice([1, 2, 2, 3])]
    if len(vs) > 1 and rng.random() < 0.4:
        # goals that depend on each other: each variable is needed on the other side of another goal
        roots = [l for l, _ in trs.rules if len(l) == 2] or [("f", "U")]
        cut = lambda x: (rng.choice(roots)[0], x if rng.random() < 0.85 else (rng.choice(["c", "d"]), x))
        turn = vs[1:] + vs[:1]
        goals = [(cut(x), cut(y)) for x, y in zip(vs, turn)]
        return goals if rng.random() < 0.7 else [(("h", *[g[0] for g in goals[:2]]), ("h", *[g[1] for g in goals[:2]]))] + goals[2:]
    side = lambda: term(rng, rng.choice([1, 2, 2, 3]), ["f", "g", "k", "h", "c", "d"], vs, 0.3)
    return [(side(), side()) for _ in range(rng.choice([1, 2, 2, 3]))]


FIXTURES = [
    # a value bound by narrowing contains a variable that is eliminated afterwards
    ("value through an eliminated variable", [(("f", ("c", "U")), "U"), (("g", ("a",)), ("b",))],
     [(("f", "X"), ("g", "Z")), (("g", "Z"), ("b",))]),
    ("both sides collapse, the rest needs the other variable",
     [(("f", ("c", "U")), "U"), (("g", ("d", "U")), "U"), (("k", ("d", ("a",))), ("b",))],
     [(("f", "X"), ("g", "Z")), (("k", "Z"), ("b",))]),
    ("crossed goals", [(("f", ("c", "U")), "U"), (("g", ("c", "U")), ("a",))], [(("f", "X"), ("g", "Z")), (("f", "Z"), ("g", "X"))]),
    ("crossed collapses", [(("f", ("c", "U")), "U"), (("g", ("c", "U")), ("d", "U"))],
     [(("f", "X"), ("g", "Z")), (("f", "Z"), ("g", "Y"))]),
    ("a variable below a defined symbol", [(("f", ("a",)), ("a",)), (("f", ("c", "U")), ("c", ("f", "U")))], [("X", ("f", "X"))]),
    ("a non-linear left side", [(("h", "U", "U"), "U"), (("f", ("c", "U")), "U")], [(("h", ("f", "X"), "Y"), ("b",))]),
    ("erasing", [(("h", ("c", "U"), "V"), "U"), (("g", ("a",)), ("b",))], [(("h", "X", ("g", "Y")), ("g", "Y"))]),
]


def reduce_case(rules, goals, small, large, options):
    """Drop goals, drop rules and replace subterms while the loss persists."""
    def bad(rs, gs):
        try:
            t = TRS(rs)
            return bool(rs) and bool(gs) and not t.joinable_pairs() and lost(gs, t, pool(t, small), pool(t, large, cap=3000), options)
        except (Open, ValueError, RecursionError):
            return None
    changed = True
    while changed:
        changed = False
        tries = [(rules[:i] + rules[i + 1:], goals) for i in range(len(rules))]
        tries += [(rules, goals[:i] + goals[i + 1:]) for i in range(len(goals))]
        for i, g in enumerate(goals):
            for j in (0, 1):
                if not is_var(g[j]):
                    tries += [(rules, goals[:i] + [(u, g[1]) if j == 0 else (g[0], u)] + goals[i + 1:]) for u in g[j][1:]]
        for rs, gs in tries:
            if bad(rs, gs):
                rules, goals, changed = rs, gs, True
                break
    return rules, goals, bad(rules, goals)


# ---------------------------------------------------------------------------------- clause level


def clause_audit(rng, count, options):
    """negsel.py against second_reader.py on random problems."""
    import second_reader
    from negsel import Model, Outside
    from tptp import show_clause
    seen, bad = {"holds": 0, "false": 0, "open": 0, "skipped": 0}, []
    while sum(seen.values()) < count:
        trs = system(rng)
        if trs is None:
            continue
        preds = {"p": 1, "q": 1, "r": 2}
        at = lambda d, vs: (lambda q: (q, *[term(rng, d, ["f", "g", "c", "d", "h"], vs, 0.45) for _ in range(preds[q])]))(rng.choice(list(preds)))
        facts = [at(2, ["U", "V"]) for _ in range(rng.randint(1, 4))]
        lits = []
        for _ in range(rng.randint(1, 3)):
            lits.append((False, at(2, ["X", "Y"]) if rng.random() < 0.6 else ("=", term(rng, 2, ["f", "g", "c", "h"], ["X", "Y"]), term(rng, 2, ["f", "g", "c"], ["X", "Y"]))))
        if rng.random() < 0.3:
            s, t = rng.choice(["f", "g", "k"]), rng.choice(["f", "g", "k"])
            lits = [(False, ("=", ("h", (s, "X"), (s, "Y")), ("h", (t, "Y"), (t, "X"))))]
        for _ in range(rng.randint(0, 2)):
            lits.append((True, at(2, ["X", "Y"]) if rng.random() < 0.7 else ("=", term(rng, 2, ["f", "g", "c"], ["X", "Y"]), term(rng, 1, ["c", "d"], ["X", "Y"]))))
        clause = tuple(lits)
        model = Model(None, trs.rules, [], facts, SIG)
        model.without = options.get("without", frozenset())
        model.budget, model.closure_limit = 3000, 150
        try:
            verdict = model.check_clause(clause, depth=4)
        except (Outside, RecursionError):
            seen["skipped"] += 1
            continue
        seen[verdict["result"]] += 1
        if verdict["result"] == "open":
            continue
        with tempfile.TemporaryDirectory() as d:
            sig_clause = [(True, ("=", (s, *["X"] * n), (s, *["X"] * n))) for s, n in SIG.items()]
            (Path(d) / "p.p").write_text(f"cnf(c1,axiom, {show_clause(clause)}).\n" + f"cnf(sig,axiom, {show_clause(sig_clause)}).\n")
            units = [((True, ("=", l, r)),) for l, r in trs.rules] + [((True, f),) for f in facts]
            (Path(d) / "o.out").write_text("\n".join(f"cnf(u{i},plain, {show_clause(u)})." for i, u in enumerate(units)) + "\n")
            order = {"order": "lpo", "precedence": trs.precedence}
            second = second_reader.check(Path(d) / "p.p", Path(d) / "o.out", {"order": order}, d, 3000)
        if second["result"] == "invalid":
            seen["skipped"] += 1
            continue
        found = "c1" in second["false clauses"]
        if verdict["result"] == "holds" and found:
            bad.append(("holds, but has a false instance", trs.rules, facts, clause, second["clauses"][0]["false"][:1]))
        if verdict["result"] == "false":
            w = {x: v for x, v in verdict["witness"].items()}
            if not witness_false(clause, w, model):
                bad.append(("the witness is not a counterexample", trs.rules, facts, clause, w))
    return seen, bad


def witness_false(clause, witness, model):
    """Direct evaluation of the clause at the witness (texts of closed terms), here and not in negsel.py."""
    from regular import parse_term
    rho = {x: parse_term(t) for x, t in witness.items()}
    normal = lambda t: model.trs.normal(subst(t, rho))
    facts = model.narrowing_closure()
    for positive, a in clause:
        if a[0] == "=":
            value = normal(a[1]) == normal(a[2])
        else:
            value = any(match_fact(f, normal(a)) for f in facts)
        if value == positive:
            return False
    return True


def match_fact(f, a):
    from eqlogic import match
    return match(f, a) is not None


# ---------------------------------------------------------------------------------- main


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--systems", type=int, default=400)
    ap.add_argument("--goals", type=int, default=6)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--clauses", type=int, default=0)
    ap.add_argument("--without", nargs="*", default=[], choices=["prune", "eliminate", "decompose", "subsume", "release"],
                    help="switch a step off; release restores the faulty rule, which the audit must find")
    ap.add_argument("--show", type=int, default=3)
    a = ap.parse_args()
    options = {"without": frozenset(a.without)} if a.without else {}
    rng = random.Random(a.seed)
    sys.setrecursionlimit(20000)
    failures, stats = [], {"goal sets": 0, "open": 0, "with solutions": 0, "ground solutions": 0, "several unifiers": 0}

    def run(name, trs, goals):
        stats["goal sets"] += 1
        small, large = pool(trs, 4)[:40], pool(trs, 7, cap=3000)
        try:
            r = lost(goals, trs, small, large, options, stats)
        except (Open, RecursionError):
            stats["open"] += 1
            return
        if r:
            failures.append((name, trs.rules, goals, r))

    for name, rules, goals in FIXTURES:
        run(name, TRS(rules), goals)
    fixtures = len(failures)
    made = 0
    while made < a.systems:
        trs = system(rng)
        if trs is None:
            continue
        made += 1
        for _ in range(a.goals):
            run(f"system {made}", trs, goals_for(rng, trs))
    print(f"solver: {stats['goal sets']} goal sets on {a.systems} random systems and {len(FIXTURES)} fixtures, "
          f"{stats['open']} not finished; {stats['with solutions']} with solutions ({stats['ground solutions']} ground, all "
          f"compared), {stats['several unifiers']} needing several unifiers; {len(failures)} violations ({fixtures} in the fixtures)")
    for name, rules, goals, (kind, detail) in failures[:a.show]:
        rs, gs, r = reduce_case(list(rules), list(goals), 4, 7, options)
        kind, detail = r or (kind, detail)
        print(f"  {kind} [{name}]")
        print("    rules:", "; ".join(f"{show(l)} -> {show(r)}" for l, r in rs))
        print("    goals:", "; ".join(f"{show(s)} = {show(t)}" for s, t in gs))
        print("    " + ("solution not covered:" if kind == "lost" else "returned, but not a solution:"),
              {x: show(t) for x, t in detail.items()})
    total = len(failures)
    if a.clauses:
        seen, bad = clause_audit(rng, a.clauses, options)
        print(f"clauses: {sum(seen.values())} random clauses, {seen}, {len(bad)} disagreements")
        for what, rules, facts, clause, w in bad[:a.show]:
            print(f"  {what}: rules {[f'{show(l)} -> {show(r)}' for l, r in rules]} facts {[show(f) for f in facts]} clause {clause} at {w}")
        total += len(bad)
    print("failures:", total)
    sys.exit(1 if total else 0)


if __name__ == "__main__":
    main()
