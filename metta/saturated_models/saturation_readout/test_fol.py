"""Controls for the finite-model evaluator fol.py. No prover.

  python3 -I -B test_fol.py
"""
import random, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fol

failures = 0


def expect(name, got, want):
    global failures
    ok = got == want
    failures += not ok
    print(("ok   " if ok else "FAIL ") + name + ("" if ok else f"  got {got!r}, want {want!r}"))


def formulas(text):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "p.p"
        p.write_text(text)
        return fol.read_formulas(p, d)


# a two-element model: c = e0, f swaps, p holds of e0 only
M = (["e0", "e1"], {"c": "e0"}, {("f", ("e0",)): "e1", ("f", ("e1",)): "e0"}, {("p", ("e0",)): True})

expect("an axiom true in the model", fol.check(formulas("fof(a,axiom, ! [X] : (p(X) | p(f(X))))."), M), None)
expect("an axiom false in the model", fol.check(formulas("fof(a,axiom, ! [X] : p(X))."), M), "a")
expect("a conjecture is asserted negated", fol.check(formulas("fof(g,conjecture, ! [X] : p(X))."), M), None)
expect("a true conjecture is false as asserted", fol.check(formulas("fof(g,conjecture, p(c))."), M), "g")
expect("a quantifier error flips the verdict (exists holds, for all fails)",
       [fol.check(formulas("fof(a,axiom, ? [X] : ~ p(X))."), M), fol.check(formulas("fof(a,axiom, ! [X] : ~ p(X))."), M)],
       [None, "a"])
expect("typed variables", fol.check(formulas("fof(a,axiom, ! [X:$i] : (p(X) <=> ~ p(f(X))))."), M), None)
expect("cnf clauses are closed universally", fol.check(formulas("cnf(a,axiom, p(X) | p(f(X)))."), M), None)
expect("a long conjunction does not nest deeply",
       fol.check(formulas("fof(a,axiom, " + " & ".join(["p(c)"] * 3000) + ")."), M), None)
try:
    fol.check(formulas("fof(a,axiom, q(c))."), (["e0"], {"c": "e0"}, {}, {}))
    expect("an atom with no listed value is false (closed world)", True, True)
except KeyError:
    expect("an atom with no listed value is false (closed world)", False, True)
try:
    fol.check(formulas("fof(a,axiom, p(g(c)))."), M)
    expect("a function without a table is an error, not a value", False, True)
except KeyError:
    expect("a function without a table is an error, not a value", True, True)

try:
    fol.check([], M)
    expect("an empty problem is not true in a model", False, True)
except ValueError:
    expect("an empty problem is not true in a model", True, True)

# TPTP: different distinct objects, and different numbers, denote different elements. A finite table does not say so.
for name, text in (("distinct objects", 'fof(a,axiom, "Apple" = "Pear").'), ("numbers", "fof(a,axiom, p(2)).")):
    try:
        formulas(text)
        expect(f"{name} are refused", "read", "refused")
    except ValueError:
        expect(f"{name} are refused", "refused", "refused")

# miniscoping is equivalent on random formulas over random small models
random.seed(3)
V = ["X", "Y", "Z"]


def rterm(d):
    if d == 0 or random.random() < 0.4:
        return random.choice(V) if random.random() < 0.8 else ("c",)
    return ("f", rterm(d - 1))


def rform(d):
    if d == 0:
        r = random.random()
        if r < 0.5:
            return ("atom", "p", (rterm(1),))
        if r < 0.8:
            return ("atom", "q", (rterm(1), rterm(1)))
        return ("eq", rterm(1), rterm(1))
    k = random.choice(["and", "or", "imp", "iff", "not", "all", "ex", "xor", "nand", "nor"])
    if k == "not":
        return ("not", rform(d - 1))
    if k in ("all", "ex"):
        return (k, random.sample(V, random.randint(1, 2)), rform(d - 1))
    return (k, rform(d - 1), rform(d - 1))


bad = 0
for _ in range(2000):
    dom = [f"e{i}" for i in range(random.randint(1, 3))]
    pred = {}
    for a in dom:
        pred[("p", (a,))] = random.random() < 0.5
        for b in dom:
            pred[("q", (a, b))] = random.random() < 0.5
    model = (dom, {"c": dom[0]}, {("f", (a,)): random.choice(dom) for a in dom}, pred)
    f = ("all", V, rform(4))
    reference = fol.true(f, {}, model, plain=True)
    bad += reference != fol.true(fol.miniscope(f), {}, model) or reference != fol.true(f, {}, model)
expect("quantifier scoping and witness search agree with plain evaluation on 2000 random formulas", bad, 0)

# an existential over a conjunction with many shared variables: the witness search finds it at once
chain = " & ".join(f"q(X{i},X{i + 1})" for i in range(60))
big = (["e0", "e1"], {"c": "e0"}, {}, {("q", ("e0", "e1")): True, ("q", ("e1", "e0")): True})
expect("a witness for an existential over 61 variables", fol.check(formulas(
    "fof(a,axiom, ? [" + ",".join(f"X{i}" for i in range(61)) + "] : (" + chain + "))."), big), None)
expect("no witness: a chain that must alternate and close on itself", fol.check(formulas(
    "fof(a,axiom, ? [X0,X1,X2] : (q(X0,X1) & q(X1,X2) & q(X2,X0)))."), big), "a")

# the listing is not trusted: over an empty domain every "for all" is true, and a value outside the domain escapes them
D = "fof(finite_domain,axiom, ! [X] : (X = d1 | X = d2)).\n"


def listing(text):
    return fol.read_fmb("% SZS output start FiniteModel for x\n" + text + "% SZS output end FiniteModel for x\n")


def refused(f):
    try:
        f()
        return False
    except ValueError:
        return True


expect("a listing without a domain, or with something outside it, is refused",
       [refused(lambda: listing(t)) for t in ("fof(p,axiom, ~ p(d1)).\n", D + "fof(c,axiom, c = d3).\n", D + "fof(f,axiom, f(d1) = d3).\n",
                                              D + "fof(p,axiom, p(d3)).\n", D + "fof(c,axiom, c = d2).\n")], [True] * 4 + [False])
expect("a negative equation of the listing gives no value", listing(D + "fof(distinct_domain,axiom, d1 != d2).\n")[1], {})
expect("'c' and c are one name", fol.check(formulas("fof(a,axiom, p(c)). fof(b,axiom, ~ p('c'))."), M), "b")
expect("another sort or a defined predicate is refused",
       [refused(lambda: formulas(t)) for t in ("tff(a,axiom, ? [X: animal] : p(X)).", "fof(a,axiom, $less(c,c)).", "tff(a,axiom, ? [X: $i] : p(X)).")],
       [True, True, False])
# E refuses a | b & c, Vampire reads a | (b & c), and this reader took the connectives from left to right
expect("two connectives without parentheses, or a quantifier over a constant, is refused",
       [refused(lambda: formulas(f"fof(a,axiom, {t}).")) for t in
        ("p(c) | p(c) & p(c)", "p(c) & p(c) => p(c)", "p(c) => p(c) => p(c)", "! [c] : p(c)", "= ", "p(c) & p(c) & ~ p(c)")], [True] * 5 + [False])

print("failures:", failures)
sys.exit(1 if failures else 0)
