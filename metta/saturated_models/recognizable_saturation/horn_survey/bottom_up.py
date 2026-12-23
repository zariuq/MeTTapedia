"""Can the final clauses with missing variables be evaluated in the other direction?

  python3 -I -B bottom_up.py RESULTS.ndjson OUT.ndjson --vampire V --tptp DIRECTORY [--facts N] [--keep DIR]

For every run in RESULTS that ended with such a clause, the run is repeated and an explicit model is built
from its final clauses:

- the equations without conditions are oriented and used for rewriting; all critical pairs must join;
- facts are collected upwards: every way to meet the conditions of a clause with known facts gives a new
  fact, which is kept unless it is an instance of a known one. Facts may contain variables.

If this ends, a closed equation holds if both sides have the same normal form, and a closed atom if its
normal form is an instance of a fact. Then every input clause is checked in this model.

The result is "model", "limit" (more than N facts), or the reason why the method does not apply: an equation
with a condition that is not already true, an equation that is not oriented, an equation with variables as
a condition, or a condition that would need narrowing.
"""
import argparse, json, subprocess, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from survey import FLAGS, lpo, read_problem, trace, variables


class NotCovered(Exception):
    pass


def walk(t, s):
    while isinstance(t, str) and t in s:
        t = s[t]
    return t


def occurs(x, t, s):
    t = walk(t, s)
    return t == x if isinstance(t, str) else any(occurs(x, a, s) for a in t[1:])


def unify(a, b, s):
    """A substitution extending s, or None."""
    todo = [(a, b)]
    s = dict(s)
    while todo:
        a, b = todo.pop()
        a, b = walk(a, s), walk(b, s)
        if a == b:
            continue
        if isinstance(a, str) or isinstance(b, str):
            if not isinstance(a, str):
                a, b = b, a
            if occurs(a, b, s):
                return None
            s[a] = b
        elif a[0] != b[0] or len(a) != len(b):
            return None
        else:
            todo += zip(a[1:], b[1:])
    return s


def apply(t, s):
    t = walk(t, s)
    return t if isinstance(t, str) else (t[0], *(apply(a, s) for a in t[1:]))


def rename(t, names, prefix):
    if isinstance(t, str):
        return names.setdefault(t, f"{prefix}{len(names)}")
    return (t[0], *(rename(a, names, prefix) for a in t[1:]))


def match(pattern, t):
    """The substitution that makes the pattern equal to t, or None."""
    s = {}
    todo = [(pattern, t)]
    while todo:
        a, b = todo.pop()
        if isinstance(a, str):
            if s.setdefault(a, b) != b:
                return None
        elif isinstance(b, str) or a[0] != b[0] or len(a) != len(b):
            return None
        else:
            todo += zip(a[1:], b[1:])
    return s


def instance(t, of):
    return match(of, t) is not None


def normal(t, rules):
    """Normal form, innermost; variables count as constants."""
    if isinstance(t, str):
        return t
    t = (t[0], *(normal(a, rules) for a in t[1:]))
    for left, right in rules:
        s = match(left, t)
        if s is not None:
            return normal(rename_all(right, s), rules)
    return t


def rename_all(t, s):
    return s[t] if isinstance(t, str) else (t[0], *(rename_all(a, s) for a in t[1:]))


def places(t):
    """The subterms that are not variables, each with a function that replaces it."""
    if isinstance(t, str):
        return
    yield t, lambda new: new
    for i, a in enumerate(t[1:], 1):
        for u, put in places(a):
            yield u, lambda new, i=i, put=put: (*t[:i], put(new), *t[i + 1:])


def joins(rules):
    """All critical pairs have equal normal forms."""
    for l1, r1 in rules:
        for l2, r2 in rules:
            names = {}
            left, right = rename(l2, names, "R"), rename(r2, names, "R")
            for u, put in places(l1):
                s = unify(u, left, {})
                if s is not None and normal(apply(put(right), s), rules) != normal(apply(r1, s), rules):
                    return False
    return True


def settled(atom, rules):
    """The atom in normal form; instances by normal forms must be normal again."""
    atom = (atom[0], *(normal(a, rules) for a in atom[1:]))
    for a in atom[1:]:
        for u, _ in places(a):
            if any(unify(u, rename(left, {}, "R"), {}) is not None for left, _ in rules):
                raise NotCovered("narrowing needed")
    return atom


def answers(clause, facts, rules):
    """The positive literal, or None, for every way to meet the conditions."""
    head = next((a for sign, a in clause if sign), None)
    found = [{}]
    for i, c in enumerate(a for sign, a in clause if not sign):
        if c[0] == "=":
            if variables(c):
                raise NotCovered("equation as a condition")
            found = found if normal(c[1], rules) == normal(c[2], rules) else []
            continue
        c = settled(c, rules)
        found = [s2 for s in found for f in facts if f[0] == c[0]
                 and (s2 := unify(c, rename(f, {}, f"F{i}_"), s)) is not None]
    for s in found:
        yield None if head is None else apply(head, s)


def true(atom, facts, rules):
    if atom[0] == "=":
        return normal(atom[1], rules) == normal(atom[2], rules)
    atom = (atom[0], *(normal(a, rules) for a in atom[1:]))
    return any(instance(atom, f) for f in facts)


def least_model(clauses, limit, rules=()):
    """The facts; None if there are more than `limit`; "contradiction"."""
    facts, new = [], True
    while new:
        new = False
        for clause in clauses:
            for head in list(answers(clause, facts, rules)):
                if head is None:
                    return "contradiction"
                if true(head, facts, rules):
                    continue
                if head[0] == "=":
                    raise NotCovered("equation with a condition")
                fact = rename(settled(head, rules), {}, "V")
                facts = [f for f in facts if not instance(f, fact)] + [fact]
                new = True
                if len(facts) > limit:
                    return None
    return facts


def false_clauses(clauses, facts, rules=()):
    return [c for c in clauses if any(h is None or not true(h, facts, rules) for h in answers(c, facts, rules))]


def explicit_model(out, given, order, limit):
    rank, final = trace(out)
    rules = []
    for _, clause, _ in final:
        if len(clause) == 1 and clause[0][0] and clause[0][1][0] == "=":
            s, t = clause[0][1][1:]
            if order != "lpo" or not (lpo(s, t, rank) or lpo(t, s, rank)):
                raise NotCovered("equation not oriented")
            rules.append((s, t) if lpo(s, t, rank) else (t, s))
    if not joins(rules):
        raise NotCovered("critical pair")
    facts = least_model([c for _, c, _ in final], limit, rules)
    if not isinstance(facts, list):
        return {"result": facts or "limit"}
    return {"result": "model", "equations": len(rules), "facts": len(facts),
            "input clauses": len(given), "false input clauses": len(false_clauses(given, facts, rules))}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--facts", type=int, default=2000)
    ap.add_argument("--keep", type=Path)
    a = ap.parse_args()
    rows = [json.loads(line) for line in a.results.read_text().splitlines()]
    with open(a.out, "w") as log:
        for r in rows:
            if not r.get("with missing variables"):
                continue
            p = next((a.tptp / "Problems").glob(f"*/{r['problem']}.p"))
            out = subprocess.run([a.vampire, "--mode", "vampire", "-t", "10", "-m", "3000", "-to", r["order"], *FLAGS,
                                  "--include", str(a.tptp), str(p)], capture_output=True, text=True, timeout=60).stdout
            if a.keep:
                (a.keep / f"{r['problem']}-{r['order']}.txt").write_text(out)
            given = read_problem(p, a.tptp)
            rec = {"problem": r["problem"], "order": r["order"]}
            try:
                rec |= explicit_model(out, given, r["order"], a.facts)
            except NotCovered as e:
                rec["result"] = str(e)
            print(rec, flush=True)
            log.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
