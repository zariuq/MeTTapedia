"""Controls for regular.py: the template certificates and mutations of them, without a prover.

  python3 -I -B test_regular.py        (also under -O)
"""
import copy, json, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from regular import Certificate, Inconsistent, Invalid, Outside, Program, parse_atom
from tptp import read_problem, read_text

FAILS = []


def expect(name, got, want):
    ok = got == want if not callable(want) else want(got)
    print("ok  " if ok else "FAIL", name, "" if ok else f"got {got!r}")
    if not ok:
        FAILS.append(name)


def program(path=None, text=None):
    if text is not None:
        return Program([(st[1], st[2], st[3], "text") for st in read_text(text) if st[0] == "cnf"])
    return Program(read_problem(path))


def verdict(prog, data):
    try:
        Certificate(data, prog).check()
        return "least model"
    except Invalid as e:
        return "invalid: " + str(e).split(":")[0]
    except Outside as e:
        return "outside"
    except Inconsistent:
        return "inconsistent"


def main():
    ex = HERE / "examples"
    orig, rev = program(ex / "parity.p"), program(ex / "parity-revised.p")
    po, pr = json.loads((ex / "parity.json").read_text()), json.loads((ex / "parity-revised.json").read_text())
    expect("parity certificate", verdict(orig, po), "least model")
    expect("revised certificate", verdict(rev, pr), "least model")
    expect("stale certificate for the revision", verdict(rev, po), "invalid: closure")
    expect("revised certificate for the original", verdict(orig, pr), "invalid: justification")

    def mutate(data, f):
        d = copy.deepcopy(data)
        f(d)
        return d

    expect("depth 1 cannot fit even(s(s(x)))", verdict(orig, mutate(po, lambda d: d.update(depth=1))), "invalid: justification")
    expect("a missing transition", verdict(orig, mutate(po, lambda d: d["delta"].pop())), "invalid: no transition for s['o']")
    expect("a wrong representative", verdict(orig, mutate(po, lambda d: d["reps"].update(e="s(z)"))), lambda v: v.startswith("invalid: the representative"))
    expect("accepting fire forces pair(z,z)", verdict(orig, mutate(po, lambda d: d["accept"].update(fire=[[]]))), "invalid: closure")
    # closed under every clause, but fire has no justification: only the converse check catches it
    over = mutate(po, lambda d: d["accept"].update(fire=[[]], pair=[["e", "e"], ["o", "o"]]))
    expect("a closed over-approximation", verdict(orig, over), "invalid: justification")
    expect("dropping even at e", verdict(orig, mutate(po, lambda d: d["accept"].update(even=[]))), "invalid: closure")
    expect("odd ranked below even", verdict(orig, mutate(po, lambda d: d["rank"].update(odd=0, even=1))), "invalid: justification")
    expect("an unknown state", verdict(orig, mutate(po, lambda d: d["accept"].update(even=[["q9"]]))), lambda v: v.startswith("invalid: an accepted tuple"))
    expect("a transition for a symbol not in the program", verdict(orig, mutate(po, lambda d: d["delta"].append(["t", [], "e"]))), lambda v: v.startswith("invalid: a transition"))
    # an unrepresented state may accept anything: it is never reached, and closure is checked over represented states
    junk = mutate(po, lambda d: (d["states"].append("junk"), d["accept"]["even"].append(["junk"]), d["accept"]["odd"].append(["junk"]),
                                 d["delta"].append(["s", ["junk"], "junk"])))
    expect("an unreachable state accepted by both", verdict(orig, junk), "least model")
    # a nonlinear conclusion cannot be fitted against states
    nl = program(text="cnf(a,axiom,q(c)). cnf(b,axiom,( p(f(X,X)) | ~q(X) )).")
    nlc = {"states": ["a", "b"], "delta": [["c", [], "a"], ["f", ["a", "a"], "b"], ["f", ["a", "b"], "b"], ["f", ["b", "a"], "b"], ["f", ["b", "b"], "b"]],
           "accept": {"q": [["a"]], "p": [["b"]]}, "reps": {"a": "c", "b": "f(c,c)"}, "rank": {"q": 0, "p": 1}, "depth": 1}
    expect("a nonlinear conclusion", verdict(nl, nlc), "invalid: justification")
    # an upper condition with a variable outside the conclusion
    up = program(text="cnf(a,axiom,r(c)). cnf(b,axiom,( u(X) | ~u(Y) | ~r(X) )).")
    upc = {"states": ["a"], "delta": [["c", [], "a"]], "accept": {"r": [["a"]]}, "reps": {"a": "c"}, "rank": {"r": 0, "u": 1}, "upper": ["u"]}
    expect("an upper condition with an extra variable", verdict(up, upc), "outside")
    # ranks that do not order: every comparison with NaN is false, so p <- r <- q <- p would pass as a descent, although
    # nothing is a fact
    cycle = program(text="cnf(a,axiom,( p(X) | ~r(Y) )). cnf(b,axiom,( r(f(X)) | ~q(X) )). cnf(d,axiom,( q(f(X)) | ~p(X) )). cnf(e,axiom,( p(c) | ~p(c) )).")
    cyclec = {"states": ["0", "1", "2"], "delta": [["c", [], "0"], ["f", ["0"], "1"], ["f", ["1"], "2"], ["f", ["2"], "2"]],
              "accept": {"p": [["0"], ["1"], ["2"]], "q": [["1"], ["2"]], "r": [["2"]]}, "reps": {"0": "c", "1": "f(c)", "2": "f(f(c))"},
              "rank": {"p": 1, "q": float("nan"), "r": 0}, "depth": 2}
    expect("a rank that is not a number", verdict(cycle, cyclec), "invalid: a rank that is not an integer")

    def outside(text):
        try:
            program(text=text)
            return False
        except Outside:
            return True
    expect("a symbol with two uses, a symbol with a fixed meaning",
           [outside(t) for t in ("cnf(a,axiom, p(f(a))). cnf(b,axiom, p(f(a,a))).", "cnf(a,axiom, a(a)).", "cnf(a,axiom,( p(a) | ~ $true )).",
                                 "cnf(a,axiom,( p(a) | ~ p(f(a)) )).")], [True, True, True, False])
    # the first literal was read, without its sign: ~fire was answered as fire
    def refused(text):
        try:
            parse_atom(text)
            return False
        except Invalid:
            return True
    expect("a question that is not one atom", [refused(q) for q in ("~fire", "fire | even(z)", "z = z", "fire, x", "", "$true", "fire")], [True] * 6 + [False])
    expect("a representative that is not one term", verdict(orig, mutate(po, lambda d: d["reps"].update(e="z, s(z)"))), "invalid: 'z, s(z)' is not a term")
    # equality is outside the automaton layer
    try:
        program(text="cnf(a,axiom, s(z) = z).")
        expect("equality", "accepted", "outside")
    except Outside:
        expect("equality", "outside", "outside")
    # a goal that fails in the least model
    gl = program(text="cnf(a,axiom,even(z)). cnf(b,axiom,( even(s(s(X))) | ~even(X) )). cnf(g,negated_conjecture, ~even(s(s(z)))).")
    glc = {"states": ["e", "o"], "delta": [["z", [], "e"], ["s", ["e"], "o"], ["s", ["o"], "e"]], "accept": {"even": [["e"]]},
           "reps": {"e": "z", "o": "s(z)"}, "rank": {"even": 0}, "depth": 2}
    expect("a goal refuted in the least model", verdict(gl, glc), "inconsistent")
    # evaluation
    c = Certificate(pr, rev)
    c.check()
    for bad in ("pair", "pair(z)", "pair(z,z,z)", "pair(X,z)", "pair(k,k)",
                "pair(s(z,z),z)", "even", "unlisted(z)"):
        try:
            c.holds(parse_atom(bad))
            expect(f"ill-formed query {bad}", "answered", "invalid")
        except Invalid:
            expect(f"ill-formed query {bad}", "invalid", "invalid")
    expect("conflicting transitions", verdict(rev, mutate(pr, lambda d: d["delta"].insert(0, ["z", [], "odd"]))),
           lambda v: v.startswith("invalid: duplicate transition"))
    expect("pair on the diagonal", [c.holds(parse_atom(f"pair({a},{b})")) for a, b in
           [("z", "z"), ("s(z)", "s(z)"), ("s(z)", "z"), ("s(s(s(z)))", "s(s(s(z)))"), ("s(s(z))", "s(z)")]],
           [True, True, False, True, False])
    print("failures:", len(FAILS))
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
