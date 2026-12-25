"""The model of a finished Horn run in which a negative literal is selected in every clause that has one.

  python3 -I -B negsel.py PROBLEM.p OUTPUT.out --tptp TPTP [--json CERT.json]

Such a run gives facts only through its positive units. The model M has as elements the closed terms modulo
the positive unit equations, and a predicate holds of [t] iff t is equal in M to an instance of a positive
unit of that predicate. This file builds M from the output and checks it against the original problem:

1. the unit equations are oriented by an order found here (LPO or KBO); every rule decreases in it, so
   rewriting terminates; every critical pair joins, so the system R is convergent; every unit equation
   joins in R and every rule of R is a unit equation or was derived from them by completion (recorded);
2. for every input clause, the conditions are solved modulo R over R-normal substitutions by narrowing
   (eqlogic.solve, complete for normalized solutions); for each solution the conclusion must hold for all
   further instances: an equation joins, an atom is an instance of a fact, otherwise the variables are
   split by their head symbols and the cases are checked again;
3. ground atoms are evaluated by matching normal forms against the narrowing closure of the facts, if it is
   finite.

The prover's output is only used for its positive units; the rest of the check reads the original problem.
"""
import argparse, itertools, json, sys, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from eqlogic import (KBO, LPO, TRS, Open, canonical, complete, instance_of, is_var, match, orient, positions,
                     rename, signature, solve, subst, unify_all, variables)
from tptp import ParseError, read_output, read_problem, show, show_clause, told_apart, uses


class Outside(Exception):
    """The run or the problem is outside what this reading supports; the message says why."""


# ------------------------------------------------------------------------------------------- the units


def units(final):
    eqs, facts = [], []
    for name, role, clause in final:
        if len(clause) == 1 and clause[0][0]:
            atom = clause[0][1]
            if atom[0] == "=":
                if atom[1] != atom[2]:
                    eqs.append((atom[1], atom[2]))
            else:
                facts.append(atom)
    return eqs, facts


def symbols_of(clauses):
    """The function symbols and constants with their arities. Predicates are not terms: the elements of the
    model are the closed terms over these symbols only."""
    return signature([t for c in clauses for _, a in c for t in a[1:]])


def candidate_orders(sig):
    """LPO and KBO for precedences from simple heuristics, then all precedences if the signature is small."""
    syms = sorted(sig)
    keys = [lambda f: (sig[f], f), lambda f: (-sig[f], f), lambda f: f, lambda f: (sig[f], f[::-1])]
    seen = []
    for k in keys:
        order = sorted(syms, key=k)
        for o in (order, order[::-1]):
            if o not in seen:
                seen.append(o)
    for prec in seen:
        rank = {f: i for i, f in enumerate(prec)}
        yield LPO(rank)
        yield KBO({f: 1 for f in syms}, rank)
    if len(syms) <= 8:
        for prec in itertools.permutations(syms):
            prec = list(prec)
            if prec in seen:
                continue
            rank = {f: i for i, f in enumerate(prec)}
            yield LPO(rank)
            yield KBO({f: 1 for f in syms}, rank)


def convergent_system(eqs, sig, max_orders=100000):
    """(order, rules, derivation log) with R convergent and equivalent to eqs, or raise Outside."""
    tried, fallback, cache = 0, None, {}
    for order in candidate_orders(sig):
        tried += 1
        if tried > max_orders:
            break
        rules = orient(eqs, order)
        if rules is None:
            continue
        key = frozenset(rules)
        if key not in cache:
            cache[key] = not TRS(rules).joinable_pairs()
        if cache[key]:
            return order, rules, [{"rule": k, "from": ["input", k]} for k in range(len(rules))]
        if fallback is None:
            fallback = order
    if fallback is not None:
        done = complete(eqs, fallback)
        if done is not None:
            return fallback, done[0], done[1]
    raise Outside(f"no convergent orientation of the {len(eqs)} unit equations among {tried} orders"
                  f" ({len(cache)} distinct orientations)")


# ------------------------------------------------------------------------------------------- the model


class Model:
    def __init__(self, order, rules, log, facts, sig):
        self.order, self.rules, self.log, self.sig = order, rules, log, dict(sig)
        if not any(n == 0 for n in self.sig.values()):
            name = "$c0"  # the closed terms need a constant, with a name that nothing else has
            while name in self.sig:
                name += "0"
            self.sig[name] = 0
        self.trs = TRS(rules)
        self.facts = [canonical(self.trs.normal(f)) for f in facts]
        self.closure = None
        self.without = frozenset()  # optimizations of solve that audit_narrowing.py switches off
        self.budget = 200_000  # search nodes for one condition
        self.closure_limit = 2000  # patterns of fact instances kept for ground evaluation

    # -- ground evaluation
    def narrowing_closure(self, limit=None):
        """Normal forms of fact instances: a finite set of patterns, or None if it does not close."""
        limit = limit or self.closure_limit
        seen, known, todo = [], set(), list(self.facts)
        while todo:
            q = canonical(self.trs.normal(todo.pop()))
            if q in known:
                continue
            known.add(q)
            seen.append(q)
            if len(seen) > limit:
                return None
            for p, u in positions(q):
                for l, r in self.trs.rules:
                    ren = {}
                    s = unify_all([(u, rename(l, ren))])
                    if s is not None:
                        todo.append(subst(q, {x: v for x, v in s.items() if x in variables(q)}))
        return seen

    def holds_ground(self, atom):
        if atom[0] == "=":
            return self.trs.normal(atom[1]) == self.trs.normal(atom[2])
        if self.closure is None:
            self.closure = self.narrowing_closure()
            if self.closure is None:
                raise Outside("the narrowing closure of the facts does not close")
        a = self.trs.normal(atom)
        return any(match(q, a) is not None for q in self.closure)

    # -- clause checking
    def conditions(self, clause):
        eqs, atoms, heads = [], [], []
        for positive, a in clause:
            if positive:
                heads.append(a)
            elif a[0] == "=":
                eqs.append((a[1], a[2]))
            else:
                atoms.append(a)
        return eqs, atoms, heads

    def solutions(self, clause, depth):
        """A complete set of substitutions (over normal values) that make all conditions true in M.
        Conditions are solved one after another; for an atom, each fact is a separate case."""
        eqs, atoms, heads = self.conditions(clause)
        names = variables(("c", *[x for e in eqs for x in e], *atoms, *[t for h in heads for t in h[1:]]))
        partial = [{}]
        # atoms first, those with the fewest candidate facts first, then the equations: a condition
        # without a matching fact ends the search before any narrowing
        cands = lambda a: sum(f[0] == a[0] and len(f) == len(a) for f in self.facts)
        todo = [("atom", a) for a in sorted(atoms, key=cands)] + [("eq", e) for e in eqs]
        for kind, c in todo:
            nxt = []
            for theta in partial:
                if kind == "eq":
                    goal = [(subst(c[0], theta), subst(c[1], theta))]
                    options = [(goal, [])]
                else:
                    a = subst(c, theta)
                    options = []
                    for f in self.facts:
                        if f[0] == a[0] and len(f) == len(a):
                            ren = {}
                            fr = rename(f, ren)
                            options.append((list(zip(a[1:], fr[1:])), list(ren.values())))
                for goals, extra in options:
                    live = variables(("g", *[x for g in goals for x in g]))
                    for s in solve(goals, self.trs, live, depth=depth, budget=self.budget, without=self.without):
                        new = {x: subst(v, s) for x, v in theta.items()}
                        for x, v in s.items():
                            if x not in new and x not in extra:
                                new[x] = v
                        new = {x: v for x, v in new.items() if x in names and v != x}
                        if any(instance_of(new, o, names) for o in nxt):
                            continue
                        nxt = [o for o in nxt if not instance_of(o, new, names)] + [new]
            partial = nxt
            if not partial:
                break
        return heads, names, partial

    def constants(self):
        return [f for f, n in sorted(self.sig.items()) if n == 0]

    def literal_true(self, head, h):
        """Every instance of the (instantiated) conclusion h holds, shown symbolically."""
        if head[0] == "=":
            return self.trs.normal(h[1]) == self.trs.normal(h[2])
        hn = self.trs.normal(h)
        return any(match(f, hn) is not None for f in self.facts)

    def heads_hold(self, heads, theta, split=2):
        """(True, None) if every instance makes some conclusion true; (False, closed instance) for a
        counterexample; (None, None) if neither was shown. No conclusion: the conditions are refuted only
        if they have no solution, so any solution is a counterexample."""
        if not heads:
            return False, theta
        hs = [subst(h, theta) for h in heads]
        if any(self.literal_true(h0, h) for h0, h in zip(heads, hs)):
            return True, None
        vs = variables(("hs", *[t for h in hs for t in h[1:]]))
        if not vs:
            return (True, None) if any(self.holds_ground(h) for h in hs) else (False, theta)
        if split == 0:
            for values in itertools.product(self.constants(), repeat=len(vs)):
                g = dict(zip(vs, [(c,) for c in values]))
                if not any(self.holds_ground(subst(h, g)) for h in hs):
                    return False, {x: subst(v, g) for x, v in {**theta, **{y: y for y in vs}}.items()}
            return None, None
        x = vs[0]
        results = []
        for f, n in sorted(self.sig.items()):
            # an apostrophe cannot occur in a TPTP variable, so the new names are new
            pat = (f, *[f"{x}'{f}'{i}" for i in range(n)]) if n else (f,)
            r, w = self.heads_hold(heads, {**{y: subst(v, {x: pat}) for y, v in theta.items()}, x: pat}, split - 1)
            if r is False:
                return False, w
            results.append(r)
        return (True, None) if all(r is True for r in results) else (None, None)

    def head_holds(self, head, theta, split=2):
        return self.heads_hold([] if head is None else [head], theta, split)

    def true_at(self, clause, rho):
        """The clause at a closed instance, by evaluating every literal."""
        return any(self.holds_ground(subst(a, rho)) == positive for positive, a in clause)

    def check_clause(self, clause, depth=6):
        """"holds", "false" with a closed counterexample that has been evaluated, or "open"."""
        try:
            head, names, sols = self.solutions(clause, depth)
        except Open as e:
            return {"result": "open", "why": f"narrowing not finished ({e})"}
        cases = []
        for theta in sols:
            ok, witness = self.heads_hold(head, theta)
            cases.append({"theta": {x: show(v) for x, v in theta.items()}, "holds": ok})
            if ok is False:
                # variables left in the witness are arbitrary: close them with a constant, then evaluate
                c = (self.constants()[0],)
                rho = {x: subst(witness.get(x, x), {v: c for v in variables(witness.get(x, x))}) for x in names}
                if self.true_at(clause, rho):
                    raise RuntimeError(f"the counterexample {rho} does not refute the clause {clause}")
                return {"result": "false", "witness": {x: show(v) for x, v in rho.items()}, "cases": cases}
        if all(c["holds"] is True for c in cases):
            return {"result": "holds", "cases": len(cases)}
        return {"result": "open", "why": "a conclusion could not be decided", "cases": cases}


def supported(given):
    """How the problem uses its symbols (tptp.uses); an input that this reading would misread is refused."""
    if not given:
        raise Outside("no input clause was read")
    try:
        return uses([c for _, _, c, _ in given])
    except ParseError as e:
        raise Outside(str(e)) from None


def read_model(final, problem_clauses):
    use = supported(problem_clauses)
    final = [(name, role, c) for (name, role, _), c in zip(final, told_apart([c for _, _, c in final], use))]
    eqs, facts = units(final)
    sig = symbols_of([c for _, _, c, _ in problem_clauses] + [c for _, _, c in final])
    order, rules, log = convergent_system(eqs, symbols_of([[(True, ("=", s, t))] for s, t in eqs]) or {"_": 0})
    return Model(order, rules, log, facts, sig), eqs


def check(problem, output_text, tptp, depth=6):
    given = read_problem(problem, tptp)
    final = read_output(output_text)
    t0 = time.monotonic()
    model, eqs = read_model(final, given)
    for s, t in eqs:
        if model.trs.normal(s) != model.trs.normal(t):
            raise Outside("a unit equation does not join in the system")
    rows = []
    for name, role, clause, origin in given:
        r = model.check_clause(clause, depth)
        rows.append({"clause": name, "role": role, "origin": origin, **r})
    return {"order": model.order.describe(), "rules": len(model.rules),
            "rule list": [[show(l), show(r)] for l, r in model.rules],
            "fact list": [show(f) for f in model.facts],
            "completion": sum(1 for e in model.log if e["from"][0] != "input"),
            "facts": len(model.facts), "input clauses": len(given),
            "holds": sum(r["result"] == "holds" for r in rows),
            "false": [r["clause"] for r in rows if r["result"] == "false"],
            "open": [r["clause"] for r in rows if r["result"] == "open"],
            "seconds": round(time.monotonic() - t0, 2), "clauses": rows}, model


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--depth", type=int, default=6)
    ap.add_argument("--json", type=Path)
    a = ap.parse_args()
    try:
        res, model = check(a.problem, a.output.read_text(), a.tptp, a.depth)
    except Outside as e:
        print(json.dumps({"result": "outside", "why": str(e)}))
        sys.exit(2)
    brief = {k: v for k, v in res.items() if k != "clauses"}
    print(json.dumps(brief))
    for r in res["clauses"]:
        if r["result"] != "holds":
            print(" ", r["clause"], r["result"], r.get("why", ""), r.get("cases", "")[:3] if isinstance(r.get("cases"), list) else "")
    if a.json:
        a.json.write_text(json.dumps(res, indent=1))
    sys.exit(0 if not res["false"] and not res["open"] else 1)


if __name__ == "__main__":
    main()
