"""Controls for the second reader. No prover; small texts written to a temporary directory.

  python3 -I -B test_second_reader.py
"""
import json, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import second_reader as sr

failures = 0


def expect(name, got, want):
    global failures
    ok = got == want
    failures += not ok
    print(("ok   " if ok else "FAIL ") + name + ("" if ok else f"  got {got!r}, want {want!r}"))


def run(problem, output, order, after=""):
    with tempfile.TemporaryDirectory() as d:
        p, o = Path(d) / "p.p", Path(d) / "o.out"
        p.write_text(problem)
        o.write_text("# SZS output start Saturation\n" + output + "\n# SZS output end Saturation\n" + after)
        return sr.check(p, o, {"order": order}, d, 3000)


LPO = {"order": "lpo", "precedence": ["f", "g", "p", "q", "a", "b", "c"]}

# a model that holds: q(a), f(a) = b; the clause p(X) | ~q(X) needs p(a)
good = run("cnf(c1,axiom, p(X) | ~q(X)).\ncnf(c2,axiom, f(a) = b).",
           "cnf(u1,plain, q(a)).\ncnf(u2,plain, p(a)).\ncnf(u3,plain, f(a) = b).", LPO)
expect("a model of both clauses", good["result"], "no counterexample")

# a needed unit removed: the instance X = a is false, exactly (no rule overlaps the facts)
bad = run("cnf(c1,axiom, p(X) | ~q(X)).\ncnf(c2,axiom, f(a) = b).",
          "cnf(u1,plain, q(a)).\ncnf(u3,plain, f(a) = b).", LPO)
expect("a removed unit is found false", (bad["result"], bad["false clauses"]), ("false", ["c1"]))
expect("with the instance", bad["clauses"][0]["false"][:1], [{"X": "a"}])

# the clause holds through the equation: q(f(a)) is q(b)
eq = run("cnf(c1,axiom, p(X) | ~q(X)).", "cnf(u1,plain, q(f(a))).\ncnf(u2,plain, p(b)).\ncnf(u3,plain, f(a) = b).", LPO)
expect("an instance through an equation", eq["result"], "no counterexample")

# a fact added after the marked saturation counts like the others
fact = "cnf(c1,axiom, r(X)).", "cnf(u1,plain, q(a)).", LPO
expect("a clause that needs an added fact", run(*fact)["result"], "false")
expect("the same with the fact added after the saturation", run(*fact, after="cnf(definition_0, plain, (r(X0))).\n")["result"], "no counterexample")

# renamed variables, reordered clauses, other clause names: same verdict
ren = run("cnf(z2,axiom, f(a) = b).\ncnf(z1,axiom, ~q(Y) | p(Y)).",
          "cnf(u3,plain, f(a) = b).\ncnf(u1,plain, q(a)).", LPO)
expect("renamed and reordered", (ren["result"], ren["false clauses"]), ("false", ["z1"]))

# an order that does not orient a unit equation is refused
rev = run("cnf(c2,axiom, f(a) = b).", "cnf(u3,plain, f(X) = g(X)).", {"order": "lpo", "precedence": ["a", "b"]})
expect("an unorientable equation", rev["result"], "invalid")

# two rules a -> b and a -> c do not join
cp = run("cnf(c1,axiom, a = b).", "cnf(u1,plain, a = b).\ncnf(u2,plain, a = c).", LPO)
expect("a critical pair that does not join", (cp["result"], cp["reason"][:14]), ("invalid", "critical pair "))

# KBO weights below the variable weight are refused
try:
    run("cnf(c1,axiom, f(a) = b).", "cnf(u1,plain, f(a) = b).",
        {"order": "kbo", "weights": {"f": 0}, "variable weight": 1, "precedence": ["f", "a", "b"]})
    expect("KBO weight zero refused", False, True)
except ValueError:
    expect("KBO weight zero refused", True, True)

# a problem without clauses is refused
expect("an empty problem", run("% nothing here", "cnf(u1,plain, q(a)).", LPO)["result"], "invalid")

# a polarity error in the problem is found false
pol = run("cnf(c1,axiom, ~p(X) | ~q(X)).", "cnf(u1,plain, q(a)).\ncnf(u2,plain, p(a)).", LPO)
expect("a polarity error", pol["result"], "false")

# collapsed distinct constants: a model with a = b refutes a != b
col = run("cnf(c1,axiom, a != b).", "cnf(u1,plain, a = b).", LPO)
expect("collapsed constants", col["result"], "false")

# a fact overlapped by a rule: the bounded search marks a needed false atom as unconfirmed, never false
ovl = run("cnf(c1,axiom, r(X) | ~q(X)).", "cnf(u1,plain, q(g(X))).\ncnf(u2,plain, g(a) = b).", LPO)
expect("an overlapped fact is unconfirmed or false, never silently true", ovl["result"] in ("false", "unconfirmed"), True)

# one name for a predicate and a function: the atom f(b) is not the term f(b)
two = run("cnf(c1,axiom, f(b) = a).\ncnf(c2,axiom, ~ f(b)).", "cnf(u1,plain, f(b) = a).\ncnf(u2,plain, f(b)).", LPO)
expect("a name that is a predicate and a function", two["false clauses"], ["c2"])
quo = run("cnf(c1,axiom, p(abc)).\ncnf(c2,axiom, ~ p('abc')).", "cnf(u1,plain, p(abc)).", {"order": "lpo", "precedence": ["abc"]})
expect("'abc' and abc are one name", quo["false clauses"], ["c2"])

print("failures:", failures)
sys.exit(1 if failures else 0)
