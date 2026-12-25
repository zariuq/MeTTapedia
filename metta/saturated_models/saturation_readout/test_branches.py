"""Controls for branches.py on the routes problem, and the reading of a live AVATAR branch.

  python3 -I -B test_branches.py [--vampire-output FILE]     (also under -O)
"""
import argparse, copy, itertools, json, re, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from branches import Rejected, answer, check, reduce
from construct import construct
from regular import Program, parse_atom
from tptp import read_output, read_problem

FAILS = []


def expect(name, got, want):
    ok = want(got) if callable(want) else got == want
    print("ok  " if ok else "FAIL", name, "" if ok else f"got {got!r}")
    if not ok:
        FAILS.append(name)


def verdict(report, problem=HERE / "examples" / "routes.p"):
    try:
        check(problem, report)
        return "cover"
    except Rejected as e:
        return "rejected: " + str(e)


def verdict_on(text, report=None, split=()):
    """The verdict on a problem given as text; without a report, on the branches that construct.py makes for split."""
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "p.p"
        p.write_text(text)
        if report is None:
            atoms, clauses = [parse_atom(s) for s in split], read_problem(p)
            report = {"split": list(split), "branches": [
                {"assignment": list(v), "certificate": construct(Program(reduce(clauses, atoms, dict(zip(atoms, v)))), [])}
                for v in itertools.product([False, True], repeat=len(atoms))]}
        return verdict(report, p)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--vampire-output", type=Path)
    a = ap.parse_args()
    rep = json.loads((HERE / "examples" / "routes-cover.json").read_text())
    expect("the cover", verdict(rep), "cover")
    split, done = check(HERE / "examples" / "routes.p", rep)
    answers = {q: answer(done, parse_atom(q), split)[0] for q in ["fire", "odd(z)", "even(s(z))", "route_a", "pair(s(z),s(z))"]}
    expect("answers", answers, {"fire": "entailed", "odd(z)": "independent", "even(s(z))": "independent",
                                "route_a": "independent", "pair(s(z),s(z))": "entailed"})

    def mutate(f):
        r = copy.deepcopy(rep)
        f(r)
        return r

    expect("duplicate assignment", verdict(mutate(lambda r: r["branches"].append(r["branches"][0]))),
           lambda v: "duplicate branch" in v)
    expect("not a Boolean", verdict(mutate(lambda r: r["branches"][0].update(assignment=[0, 1]))),
           lambda v: "Boolean" in v)
    expect("contradictory branch records", verdict(mutate(lambda r: r["eliminated"].append(r["branches"][0]))),
           lambda v: "also listed" in v)
    expect("eliminating both branches reports inconsistency", verdict_on(
        "cnf(a,axiom,p). cnf(b,axiom,~p).", {"split":["p"], "eliminated":[
            {"assignment":[False], "clause":"a"}, {"assignment":[True], "clause":"b"}]}),
        lambda v: "inconsistent" in v)

    b_only_a = mutate(lambda r: r.update(branches=[b for b in r["branches"] if b["assignment"] == [True, False]]))
    expect("an overlooked branch", verdict(b_only_a), lambda v: "cover is incomplete" in v)
    expect("a spurious learned constraint", verdict(mutate(lambda r: r.update(learned=[["~route_b"]]))),
           lambda v: "learned constraint" in v)
    expect("a justified learned constraint", verdict(mutate(lambda r: r.update(learned=[["route_a", "route_b"]]))), "cover")

    expect("a learned constraint with an atom that is not split", verdict(mutate(lambda r: r.update(learned=[["fire"]]))),
           lambda v: "not split" in v)
    expect("a split name with a negation", verdict(mutate(lambda r: r.update(split=["route_a", "~route_b"]))), lambda v: "not an atom" in v)

    def escape(r):
        a_cert = next(b["certificate"] for b in r["branches"] if b["assignment"] == [True, False])
        for b in r["branches"]:
            if b["assignment"] == [False, True]:
                b["certificate"] = copy.deepcopy(a_cert)
    expect("a certificate used outside its branch", verdict(mutate(escape)), lambda v: v.startswith("rejected: branch [False, True]"))

    def forged(r):
        r["branches"] = [b for b in r["branches"] if b["assignment"] != [False, True]]
        r["eliminated"].append({"assignment": [False, True], "clause": "one_route"})
    expect("a forged elimination", verdict(mutate(forged)), lambda v: "not justified" in v)

    def merged(r):
        r["eliminated"] = [e for e in r["eliminated"] if e["assignment"] != [True, True]]
        a_cert = next(b["certificate"] for b in r["branches"] if b["assignment"] == [True, False])
        r["branches"].append({"assignment": [True, True], "certificate": a_cert})
    expect("merging the two routes", verdict(mutate(merged)), lambda v: "must be eliminated" in v)

    # p(a) is false in one branch, and p(X) still makes it true there: q, which follows, would seem independent
    expect("a split atom with arguments", verdict_on("cnf(b,axiom, p(X)). cnf(c,axiom,( q | ~p(a) )).", split=["p(a)"]),
           lambda v: "has arguments" in v)
    # with p listed twice an answer would read the wrong one of the two values: p, a clause, would seem independent
    expect("a split atom listed twice", verdict_on("cnf(b,axiom, p). cnf(c,axiom,( q(c) | ~p )).", {
        "split": ["p", "p"], "branches": [], "eliminated": [{"assignment": [v, w], "clause": "b"} for v in (False, True) for w in (False, True)]}),
           lambda v: "listed twice" in v)
    # $true is not an ordinary predicate: this clause says that route_a holds
    expect("a symbol with a fixed meaning", verdict_on((HERE / "examples" / "routes.p").read_text() + "\ncnf(x,axiom,( route_a | ~ $true )).\n", rep),
           lambda v: "fixed meaning" in v)

    # a live AVATAR branch: its split assignment is one listed branch, and its units are branch
    # assumptions, not consequences: ~even(s(z)) is in the saturation, yet even(s(z)) is not refuted
    if a.vampire_output:
        text = a.vampire_output.read_text()
        sat = text.split("SZS output start Saturation.")[1].split("SZS output end Saturation.")[0]
        final = read_output(sat)
        units = {(lits[0][0], lits[0][1]) for _, _, lits in final if len(lits) == 1}
        assignment = [(True, parse_atom(s)) in units for s in split_names(rep)]
        expect("the AVATAR branch is a listed branch", assignment in [b["assignment"] for b in rep["branches"]], True)
        expect("the saturation contains ~even(s(z))", (False, parse_atom("even(s(z))")) in units, True)
        expect("even(s(z)) is not refuted over all models", answers["even(s(z))"], "independent")
    print("failures:", len(FAILS))
    sys.exit(1 if FAILS else 0)


def split_names(rep):
    return rep["split"]


if __name__ == "__main__":
    main()
