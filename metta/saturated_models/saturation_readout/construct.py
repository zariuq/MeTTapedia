"""Construct an automaton certificate for a monadic definite program, uniformly.

  python3 -I -B construct.py PROGRAM.p OUT.json [--upper P ...]

The family (checked syntactically; a violation is reported as outside):

- every predicate of the lower layer has arity 0 or 1; predicates given with --upper (any arity) are read
  by descent and must satisfy the descent conditions of regular.py;
- a lower clause has a linear conclusion p(t) of any depth, or a nullary conclusion p;
- each condition of a lower clause is q(x) for a variable x of the conclusion, or a nullary atom, or q(y)
  for a variable y not in the conclusion; the predicates of the last two kinds are of lower rank;
- a clause p(x) with a bare variable as conclusion has only conditions of lower rank.

Ranks are the strongly connected components of the dependency order. The construction flattens deep
conclusions with auxiliary predicates (internal to the construction), runs the subset construction from
the constants over the reachable states, and evaluates the nullary and existential conditions on the
reachable states, repeating until nothing changes. States are named by the sets of predicates they hold.
The certificate is then checked by regular.py, which knows nothing of this construction. That every program of
the family has a certificate passing both checks is proved in Lean (`family_certificate` in UniformFamily);
that this script computes one is tested by fuzz_regular.py, not proved.
"""
import argparse, itertools, json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from regular import Outside, Program, is_var, term_vars
from tptp import read_problem, show


def sccs(nodes, edges):
    """Tarjan; returns components in reverse topological order (dependencies first)."""
    index, low, stack, on, out, counter = {}, {}, [], set(), [], [0]

    def visit(v):
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on.add(v)
        for w in edges.get(v, ()):
            if w not in index:
                visit(w)
                low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], index[w])
        if low[v] == index[v]:
            comp = []
            while True:
                w = stack.pop()
                on.discard(w)
                comp.append(w)
                if w == v:
                    break
            out.append(comp)

    for v in nodes:
        if v not in index:
            visit(v)
    return out


def ranks(prog):
    deps = {}
    for name, head, body in prog.rules:
        deps.setdefault(head[0], set()).update(b[0] for b in body)
    order = sccs(sorted(prog.preds), {p: sorted(d) for p, d in deps.items()})
    return {p: i for i, comp in enumerate(order) for p in comp}


class Flat:
    """A flat clause: conclusion p over (f, [vars]) or ('$var', x) or None (nullary);
    conditions: unary on conclusion variables, and global conditions (nullary atoms, existentials)."""

    def __init__(self, pred, shape, local, glob):
        self.pred, self.shape, self.local, self.glob = pred, shape, local, glob


def flatten(prog, upper, rank):
    flats, counter = [], [0]
    for name, head, body in prog.rules:
        if head[0] in upper:
            continue
        if len(head) > 2:
            raise Outside(f"{name}: {head[0]} has arity {len(head) - 1} and is not an upper predicate")
        hv = term_vars(("h", *head[1:]))
        if len(hv) != len(set(hv)):
            raise Outside(f"{name}: the conclusion is not linear")
        local, glob = [], []
        extra = {}
        for b in body:
            if b[0] in upper:
                raise Outside(f"{name}: a lower conclusion depends on the upper predicate {b[0]}")
            if len(b) == 1:
                if rank[b[0]] >= rank[head[0]]:
                    raise Outside(f"{name}: the nullary condition {b[0]} is not of lower rank")
                glob.append(("atom", b[0]))
            elif len(b) == 2 and is_var(b[1]) and b[1] in hv:
                local.append((b[0], b[1]))
            elif len(b) == 2 and is_var(b[1]):
                if rank[b[0]] >= rank[head[0]]:
                    raise Outside(f"{name}: {b[0]} on a variable outside the conclusion is not of lower rank")
                extra.setdefault(b[1], []).append(b[0])
            else:
                raise Outside(f"{name}: the condition {show(b)} is not on a variable")
        for y, preds in extra.items():
            glob.append(("exists", tuple(sorted(set(preds)))))
        if len(head) == 1:
            flats.append(Flat(head[0], None, local, glob))
            continue
        t = head[1]
        if is_var(t):
            if any(rank[q] >= rank[head[0]] for q, _ in local):
                raise Outside(f"{name}: a conclusion on a bare variable with a condition of the same rank")
            flats.append(Flat(head[0], ("$var", t), local, glob))
            continue

        # a deep conclusion: an auxiliary predicate for each inner non-variable argument; a condition
        # q(x) goes to the clause in which x is an argument
        def make(pred, t, glob):
            own, args = [], []
            for a in t[1:]:
                if is_var(a):
                    args.append(a)
                else:
                    counter[0] += 1
                    aux, y = f"$aux{counter[0]}", f"$y{counter[0]}"
                    make(aux, a, [])
                    args.append(y)
                    own.append((aux, y))
            loc = [(q, x) for q, x in local if x in args] + own
            flats.append(Flat(pred, (t[0], args), loc, glob))

        make(head[0], t, glob)
    return flats


def construct(prog, upper):
    rank = ranks(prog)
    flats = flatten(prog, set(upper), rank)
    funs = dict(prog.funs)
    truths = set()  # global conditions known true

    def glob_ok(g):
        return all(c in truths for c in g)

    def close(base, flats_eps):
        s = set(base)
        changed = True
        while changed:
            changed = False
            for fl in flats_eps:
                if fl.pred not in s and glob_ok(fl.glob) and all(q in s for q, _ in fl.local):
                    s.add(fl.pred)
                    changed = True
        return frozenset(s)

    eps = [fl for fl in flats if fl.shape is not None and fl.shape[0] == "$var"]
    while True:
        def step(f, kids):
            base = set()
            for fl in flats:
                if fl.shape is None or fl.shape[0] != f or len(fl.shape[1]) != len(kids) or not glob_ok(fl.glob):
                    continue
                env = dict(zip(fl.shape[1], kids))
                if all(q in env[x] for q, x in fl.local):
                    base.add(fl.pred)
            return close(base, eps)

        reach, rep, delta, todo = {}, {}, {}, True
        while todo:
            todo = False
            for f, n in sorted(funs.items()):
                for kids in itertools.product(list(reach), repeat=n):
                    if (f, kids) in delta:
                        continue
                    q = step(f, kids)
                    delta[(f, kids)] = q
                    if q not in reach:
                        reach[q] = (f, *[rep[k] for k in kids]) if n else (f,)
                        rep[q] = reach[q]
                        todo = True
        new = set()
        for fl in flats:
            if fl.shape is None and glob_ok(fl.glob):
                new.add(("atom", fl.pred))
        for fl in flats:
            for g in fl.glob:
                if g[0] == "exists" and any(all(q in s for q in g[1]) for s in reach):
                    new.add(g)
        if new <= truths:
            break
        truths |= new

    names = {s: "{" + ",".join(sorted(p for p in s if not p.startswith("$"))) + "}" for s in reach}
    # states with the same visible predicates but different auxiliary ones stay distinct
    seen = {}
    for s in sorted(reach, key=lambda s: sorted(s)):
        n = names[s]
        seen[n] = seen.get(n, 0) + 1
        if seen[n] > 1:
            names[s] = f"{n}#{seen[n]}"
    accept = {}
    for p, n in prog.preds.items():
        if p in upper:
            continue
        if n == 0:
            accept[p] = [[]] if ("atom", p) in truths else []
        else:
            accept[p] = [[names[s]] for s in reach if p in s]
    depth = max([depth_of(h[1]) for _, h, _ in prog.rules if h[0] not in upper and len(h) == 2] + [1])
    return {"schema": "readout-automaton/1", "states": [names[s] for s in reach],
            "delta": [[f, [names[k] for k in kids], names[q]] for (f, kids), q in sorted(delta.items(), key=str)],
            "accept": accept, "reps": {names[s]: show(t) for s, t in rep.items()},
            "rank": rank, "depth": depth, "upper": sorted(upper)}


def depth_of(t):
    return 0 if is_var(t) else 1 + max([depth_of(a) for a in t[1:]] + [0])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("program", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--upper", nargs="*", default=[])
    a = ap.parse_args()
    try:
        cert = construct(Program(read_problem(a.program)), a.upper)
    except Outside as e:
        print(json.dumps({"result": "outside", "why": str(e)}))
        sys.exit(2)
    a.out.write_text(json.dumps(cert, indent=1) + "\n")
    print(json.dumps({"result": "constructed", "states": len(cert["states"]), "depth": cert["depth"]}))


if __name__ == "__main__":
    main()
