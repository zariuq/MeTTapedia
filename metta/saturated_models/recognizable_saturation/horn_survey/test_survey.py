"""Controls for survey.py and bottom_up.py. No prover is needed.

  python3 -I -B test_survey.py
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bottom_up import NotCovered, explicit_model, false_clauses, instance, joins, least_model, normal, unify
from survey import judge, lpo, missing, read_clause
from negative_selection import orient, summary, unit_model

CLOCKED = HERE.parent / "clocked_machine"
checks, wrong = 0, 0


def expect(name, got, wanted):
    global checks, wrong
    checks += 1
    if got != wanted:
        wrong += 1
        print(f"WRONG {name}: {got!r}, expected {wanted!r}")


def rank(names):
    return {n: i for i, n in enumerate(names.split())}


atom = lambda t: read_clause(t)[0][1]
set_of = lambda *cs: [read_clause(c) for c in cs]

# reading and orienting
expect("signs", [s for s, _ in read_clause("p(X0) | ~q(X0,a) | f(X0) != b | g = X1")], [True, False, False, True])
expect("a larger symbol", lpo(atom("f(X0)"), atom("g(X0,X0)"), rank("g f")), True)
expect("a smaller symbol", lpo(atom("g(X0,X0)"), atom("f(X0)"), rank("g f")), False)
expect("an argument", lpo(atom("g(f(X0),a)"), atom("f(X0)"), rank("a g f")), True)
expect("a variable that does not occur", lpo(atom("f(X0)"), "X1", rank("f")), False)

# variables that have to be searched for
for text, names, order, wanted in (
        ("p(f(X0)) | ~q(X0)", "f p q", "lpo", []),
        ("p(X0) | ~q(X0,X1)", "p q", "lpo", ["X1"]),
        ("p(X0) | ~q(X0,X1)", "p q", "kbo", ["X1"]),
        ("f(X0,X1) = g(X0) | ~q(X1)", "g f", "lpo", []),
        ("g(X0) = f(X0,X1) | ~q(X1)", "g f", "lpo", []),
        ("f(X0,X1) = g(X0) | ~q(X1)", "f g", "lpo", ["X1"]),        # not oriented: both sides count
        ("f(X0,X1) = g(X0) | ~q(X2)", "g f", "lpo", ["X2"]),
        ("f(X0,X1) = f(X1,X0) | ~q(X1)", "f", "lpo", []),
        ("f(X0,X1) = g(X0) | ~q(X1)", "f g", "kbo", [])):
    expect(f"{text}, {order}", missing(read_clause(text), order, rank(names)), wanted)

# the recorded runs on the clocked problems: always one clause, sep(X1) with an unknown time
runs = [(CLOCKED / "vampire_universal.tptp", CLOCKED / "vampire_universal_active.txt")]
runs += [(f, f.with_name(f.stem + "_active.txt")) for f in sorted((CLOCKED / "family" / "runs").glob("*.tptp"))]
expect("recorded runs", len(runs), 8)
for report, active in runs:
    r = judge(active.read_text() + report.read_text(), "lpo")
    expect(report.stem, [(len(b["missing"]), "sep" in b["clause"]) for b in r["with missing variables"]], [(1, True)])
r = judge((runs[0][1].read_text() + runs[0][0].read_text()), "lpo")
expect("number of final clauses", r["final"], 38)

# collecting facts upwards
expect("two conditions", least_model(set_of("p(a,b)", "p(b,c)", "p(X0,X2) | ~p(X0,X1) | ~p(X1,X2)"), 50).__len__(), 3)
expect("facts with variables", least_model(set_of("q(X0)", "p(X0,f(X1)) | ~q(X0)"), 50).__len__(), 2)
expect("an instance is not new", least_model(set_of("p(X0)", "p(f(X0)) | ~p(X0)"), 50).__len__(), 1)
expect("a more general fact replaces", least_model(set_of("p(a)", "q(b)", "p(X0) | ~q(b)"), 50).__len__(), 2)
expect("no end", least_model(set_of("p(a)", "p(f(X0)) | ~p(X0)"), 50), None)
expect("a contradiction", least_model(set_of("p(a)", "p(f(X0)) | ~p(X0)", "~p(f(f(a)))"), 50), "contradiction")
expect("no contradiction", least_model(set_of("p(a)", "~p(f(X0))"), 50).__len__(), 1)
expect("occurs check", unify(atom("p(X0,X0)"), atom("p(X1,f(X1))"), {}), None)
expect("instance", [instance(atom("p(a,a)"), atom("p(X0,X0)")), instance(atom("p(a,b)"), atom("p(X0,X0)"))], [True, False])
facts = least_model(set_of("p(a)", "q(X0)"), 9)
expect("clauses that hold", false_clauses(set_of("p(a)", "q(f(X0))", "p(X0) | ~p(X0)", "~p(b)"), facts), [])
expect("clauses that do not", len(false_clauses(set_of("p(b)", "p(X0) | ~q(X0)", "~q(a)"), facts)), 3)


def reason(action):
    try:
        return action()
    except NotCovered as e:
        return str(e)


# with equations
t = lambda text: atom(f"p({text})")[1]
rule = lambda a, b: (t(a), t(b))
expect("normal form", normal(t("f(f(g(a)))"), [rule("f(f(X0))", "X0"), rule("g(X0)", "f(X0)")]), t("f(a)"))
expect("pairs that join", joins([rule("f(f(X0))", "X0"), rule("g(f(X0))", "g(X0)")]), True)
expect("pairs that do not", joins([rule("f(f(X0))", "X0"), rule("f(a)", "b")]), False)
fa = [rule("f(a)", "b")]
expect("facts modulo equations", least_model(set_of("p(f(a))", "q(X0) | ~p(X0)"), 9, fa), [atom("p(b)"), atom("q(b)")])
expect("a condition in normal form", len(least_model(set_of("p(b)", "q(X0) | ~p(f(a))"), 9, fa)), 2)
expect("a condition that would need narrowing", reason(lambda: least_model(set_of("p(b)", "q(X0) | ~p(f(X0))"), 9, fa)),
       "narrowing needed")
expect("an equation with a condition", reason(lambda: least_model(set_of("p(a)", "X0 = b | ~p(X0)"), 9)), "equation with a condition")
expect("the same, already true", len(least_model(set_of("p(b)", "X0 = b | ~p(X0)"), 9)), 1)
expect("an equation as a condition", reason(lambda: least_model(set_of("p(a) | X0 != b"), 9)), "equation as a condition")
expect("an equation that does not hold", len(false_clauses(set_of("f(a) = b", "f(b) = b", "f(X0) = X0"), [], fa)), 2)

# the universal machine: the clause with the clock is exactly what the method cannot do
r = reason(lambda: explicit_model(runs[0][1].read_text() + runs[0][0].read_text(), [], "lpo", 200))
expect("the clocked problem", r, "equation as a condition")

# a run that always selects a negative literal: the positive units are the model
def reason2(f):
    try:
        return f()
    except NotCovered as e:
        return str(e)

eq = lambda t: tuple(atom(t)[1:])
expect("an equation that shrinks", orient([eq("f(a) = a")]), [eq("f(a) = a")])
expect("turned around", orient([eq("a = f(a)")]), [eq("f(a) = a")])
expect("commutativity", reason2(lambda: orient([eq("f(X0,X1) = f(X1,X0)")])), "no order found")
units = set_of("f(a) = a", "p(a)", "q(b)")
expect("true input clauses", unit_model(units, set_of("p(f(a))", "~q(a)"))["false input clauses"], 0)
expect("a false one", unit_model(units, set_of("~p(f(f(a)))"))["false input clauses"], 1)
expect("a false implication", unit_model(units, set_of("q(X0) | ~p(X0)"))["false input clauses"], 1)
expect("a fact with a variable", unit_model(set_of("p(X0)"), set_of("p(f(b))"))["false input clauses"], 0)
expect("a ground equation as a condition", unit_model(units, set_of("q(a) | f(a) != a"))["false input clauses"], 1)
expect("an equation with variables as a condition",
       reason2(lambda: unit_model(units, set_of("q(X0) | f(X0) != a"))), "equation as a condition")
expect("a critical pair", reason2(lambda: unit_model(set_of("f(g(X0)) = a", "g(b) = c"), [])), "critical pair")

# counting: the last line of the table for four attempts on three problems
row = lambda problem, strategy, status, **more: {"problem": problem, "strategy": strategy, "order": "LPO4", "status": status, **more}
expect("summary", summary([row("A-1", "SelectSmallestNegLit", "Satisfiable", checked={"false input clauses": 0}),
                           row("A-1", "NoSelection", "Satisfiable"), row("B-1", "NoSelection", "Satisfiable"),
                           row("C-1", "SelectSmallestNegLit", "ResourceOut")]).splitlines()[-1],
       "with a negative literal selected: 1; without selection: 2; either: 2")

print(f"{checks} checks, {wrong} wrong")
sys.exit(1 if wrong else 0)
