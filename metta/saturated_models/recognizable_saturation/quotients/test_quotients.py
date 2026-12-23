"""Change a case and compare the outcome with the expected one. Also run with python3 -O."""
import copy
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import quotients
from quotients import HERE, Refused, examine

CASES = json.loads((HERE / "cases.json").read_text())
done, wrong = 0, []


def expect(name, case, change, **want):
    global done
    done += 1
    c = copy.deepcopy(CASES[case])
    change(c)
    try:
        got = examine(c)
    except Refused as e:
        got = {"refused": str(e)}
    for k, v in want.items():
        g = got.get(k.replace("_", " "))
        if not (g is v if type(v) is bool else g == v if type(v) is int else type(g) is str and v in g):
            wrong.append(f"{name}: {got}, expected {k} = {v!r}")


def cell(f, *place, to):
    def change(c):
        row = c["table"]["fns"]
        for p in (f, *place[:-1]):
            row = row[p]
        row[place[-1]] = to
    return change


def put(key, value):
    return lambda c: c.__setitem__(key, value)


A, F, E = "1279_203", "1110_1629", "exchange, b(a(c))"
for name in (A, F, "2497_1832", "1486_3862", "2126_3456"):
    n, op = CASES[name]["table"]["size"], CASES[name]["terms"][1][0]
    old = CASES[name]["table"]["fns"][op][0][0]
    expect(f"{name}: one entry changed", name, cell(op, 0, 0, to=(old + 1) % n), source_model=False, quotient="no: ")
expect("no longer a table", A, cell("f", 0, 0, to=11), refused="bad value")
expect("an entry True", A, cell("f", 0, 0, to=True), refused="bad value")
expect("a row too short", A, lambda c: c["table"]["fns"]["f"][3].pop(), refused="wrong shape")
expect("a rule that does not follow", A, lambda c: c["rules"].append("f(X,X) = X"), source_model=True, quotient="no: ")
expect("a rule that commutes", A, lambda c: c["rules"].append("f(X,Y) = f(Y,X)"), quotient="no: ", apart_in_normal_forms="open: ")
expect("only the source as a rule", A, put("rules", ["f(X,f(f(f(Y,Y),X),X)) = Y"]), apart_in_normal_forms="does not join", quotient=True)
expect("another pair of terms, equal in the table", "third power", put("terms", ["c", "f(f(f(c)))"]), apart_in_the_table=False, apart_in_normal_forms=False)
expect("equal in the table, apart in normal forms", E, lambda c: c["table"]["fns"].update(b=[0, 0]), apart_in_the_table=False, apart_in_normal_forms=True)
expect("terms with a variable", A, put("terms", ["c", "X"]), refused="not ground")
expect("a new symbol in the terms", E, put("terms", ["c", "g(c)"]), refused="do not match")
expect("the new symbol with a wrong table", "third power", cell("g", 0, to=0), source_model=True, quotient="no: ")
expect("without the larger weight", "third power", lambda c: c.pop("weights"), apart_in_normal_forms="does not join", quotient=True)
expect("a weight of zero", "third power", put("weights", {"g": 0}), apart_in_normal_forms="positive")
expect("the constant in a smaller part", "third power, one element too many", lambda c: c["table"]["fns"].update(c=3), generated=1, apart_in_the_table=False)
expect("exchange without the new rule", E, lambda c: c["rules"].pop(0), quotient=True)
expect("a source equation that the rules do not give", E, lambda c: c["source"].append("a(X) = a(c)"), source_follows=False, source_model=True)
expect("a second new symbol", E, lambda c: c["rules"].append("h(X,h(Y,Z)) = X"), quotient="0 ways to add")
expect("more ways to add a symbol than are tried", "third power, g missing", lambda c: c["rules"].append("h(X,h(Y,Z)) = X"), quotient="open: too many")
print(f"{done} checks, {len(wrong)} wrong" + (", without assert" if not __debug__ else ""))
for w in wrong:
    print("  ", w)
sys.exit(1 if wrong else 0)
