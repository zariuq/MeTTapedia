"""Check a cover of branches for a problem with propositional splits, and answer all-model questions.

  python3 -I -B branches.py PROBLEM.p REPORT.json [--query ATOM ...]

A report names the split atoms (predicates without arguments) and lists branches. A branch is an
assignment of the split atoms with an automaton certificate (regular.py) for the program that the
assignment leaves: clauses with a true split literal are dropped, false split literals are removed. A
branch may instead be eliminated: then a clause of the problem must consist only of split literals that the
assignment makes false. The report may also list learned constraints (clauses over split atoms); each must
be justified the same way, by the problem's clauses, or it is rejected.

Checked:
  cover         every assignment of the split atoms is a listed branch or an elimination
  eliminations  each eliminated assignment falsifies a clause of the problem made of split literals
  learned       each learned constraint excludes only assignments that are eliminated
  branches      each remaining program is definite and its certificate is checked; the model is then
                checked against every clause of the problem (all literals, any number positive)
Answers for a closed atom A:
  entailed      A is in the least model of every branch (each branch program is implied by the problem
                and the assignment, and a definite program's least model is in every model of it)
  independent   A is in the least model of some branch, and absent from the least model of another
  refuted       A is absent from the least model of every branch: only "not entailed" follows, unless the
                branch models are the only models; the receiver says "not entailed" and gives the branches
A single branch gives a model of the problem; it says nothing about other models.
"""
import argparse, itertools, json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from regular import Certificate, Inconsistent, Invalid, Outside, Program, parse_atom, parse_literal
from tptp import ParseError, read_problem, show, show_literal, uses


class Rejected(Exception):
    pass


def reduce(clauses, split, value):
    """The clauses that the assignment leaves, with split literals removed; None marks a clause made false."""
    out = []
    for name, role, clause, origin in clauses:
        keep, satisfied = [], False
        for pos, atom in clause:
            if atom in split:
                if value[atom] == pos:
                    satisfied = True
                    break
            else:
                keep.append((pos, atom))
        if satisfied:
            continue
        out.append((name, role, tuple(keep), origin))
    return out


def falsified(clause, split, value):
    return all(atom in split and value[atom] != pos for pos, atom in clause)


def check_model(cert, clauses):
    """Every clause of the problem holds in the automaton model, for all represented assignments. Clauses
    with an upper predicate are part of the branch program and were checked with its certificate."""
    for name, role, clause, origin in clauses:
        if any(a[0] in cert.upper for _, a in clause):
            continue
        names = sorted({x for _, a in clause for t in a[1:] for x in vars_of(t)})
        for rho in cert.assignments(names):
            if not any(cert.accepts(a, rho) == pos for pos, a in clause):
                raise Rejected(f"the branch model fails the clause {name} with {rho}")


def vars_of(t):
    if isinstance(t, str):
        return [t]
    return [x for a in t[1:] for x in vars_of(a)]


def check(problem, report):
    clauses = read_problem(problem)
    if not clauses:
        raise Rejected("no input clause was read")
    try:
        uses([c for _, _, c, _ in clauses])
        split = [parse_atom(s) for s in report["split"]]
        constraints = [[parse_literal(l) for l in learned] for learned in report.get("learned", [])]
    except (ParseError, Invalid) as e:
        raise Rejected(str(e)) from None
    for s in split:
        # p(a) may also be an instance of p(X) in another clause, and a value for p(X) is not one for all X
        if len(s) > 1:
            raise Rejected(f"the split atom {show(s)} has arguments")
    if len(set(split)) < len(split):
        raise Rejected("a split atom is listed twice")
    def indexed(rows):
        table = {}
        for row in rows:
            bits = row.get("assignment") if isinstance(row, dict) else None
            if not isinstance(bits, list) or len(bits) != len(split) or any(type(v) is not bool for v in bits):
                raise Rejected("expected one Boolean per split atom")
            key = tuple(bits)
            if key in table:
                raise Rejected("duplicate branch assignment")
            table[key] = row
        return table

    branches = indexed(report.get("branches", []))
    eliminated = indexed(report.get("eliminated", []))
    if branches.keys() & eliminated.keys():
        raise Rejected("a branch is also listed as eliminated")
    done = []
    for values in itertools.product([False, True], repeat=len(split)):
        value = dict(zip(split, values))
        key = tuple(values)
        if key in eliminated:
            name = eliminated[key]["clause"]
            hits = [c for n, _, c, _ in clauses if n == name]
            if not hits or not falsified(hits[0], split, value):
                raise Rejected(f"the elimination of {list(key)} is not justified by {name}")
            continue
        if key not in branches:
            raise Rejected(f"the assignment {list(key)} is neither a branch nor eliminated: the cover is incomplete")
        left = reduce(clauses, split, value)
        for name, role, clause, origin in left:
            if not clause:
                raise Rejected(f"the branch {list(key)} falsifies {name}; it must be eliminated, not listed")
        try:
            cert = Certificate(branches[key]["certificate"], Program(left))
            cert.check()
        except (Invalid, Outside, Inconsistent) as e:
            raise Rejected(f"branch {list(key)}: {type(e).__name__}: {e}")
        check_model(cert, [(n, r, tuple(l for l in c if l[1] not in split), o) for n, r, c, o in clauses
                           if not any(l[1] in split and value[l[1]] == l[0] for l in c)])
        done.append((key, cert))
    for lits in constraints:
        learned = " | ".join(map(show_literal, lits))
        if any(a not in split for _, a in lits):
            raise Rejected(f"the learned constraint {learned} has an atom that is not split")
        for values in itertools.product([False, True], repeat=len(split)):
            value = dict(zip(split, values))
            if all(value[a] != pos for pos, a in lits) and tuple(values) not in eliminated:
                raise Rejected(f"the learned constraint {learned} excludes the branch {list(values)}, which is not eliminated")
    if not done:
        raise Rejected("inconsistent: every branch was eliminated")
    return split, done


def answer(done, atom, split=()):
    if not done:
        raise Rejected("no live branch for a model reading")
    if atom in split:
        i = list(split).index(atom)
        inside = [key for key, cert in done if key[i]]
    else:
        inside = [key for key, cert in done if cert.holds(atom)]
    if len(inside) == len(done):
        return "entailed", inside
    if inside:
        return "independent", inside
    return "not entailed", inside


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem", type=Path)
    ap.add_argument("report", type=Path)
    ap.add_argument("--query", nargs="*", default=[])
    a = ap.parse_args()
    try:
        split, done = check(a.problem, json.loads(a.report.read_text()))
        answers = {q: answer(done, parse_atom(q), split)[0] for q in a.query}
    except (Rejected, Invalid) as e:
        print(json.dumps({"result": "rejected", "first failing obligation": str(e)}))
        sys.exit(1)
    print(json.dumps({"result": "cover", "branches": [list(k) for k, _ in done], "answers": answers}))


if __name__ == "__main__":
    main()
