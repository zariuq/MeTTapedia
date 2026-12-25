"""Alter the problem, the clauses, the answers and the proofs; each change must be refused for its own reason.

    test_exact.py [ANSWERS]        (also with python3 -O)

ANSWERS has the task directories written by `search.py`; the default is `out/search`, made by `../../make_runs.py`.
"""
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import exact
from exact import Refused
from replay import SERVICES, Task

HERE = Path(__file__).resolve().parent
ANSWERS = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "out" / "search"
if not ANSWERS.is_dir():
    sys.exit(f"no answers in {ANSWERS}; ../../make_runs.py asks the solvers")
done, wrong = 0, []


def refused(name, reason, act):
    """`act` must raise `Refused`, and the reason must contain `reason`."""
    global done
    done += 1
    try:
        act()
        wrong.append(f"{name}: accepted")
    except Refused as e:
        if reason not in str(e):
            wrong.append(f"{name}: refused with {str(e)!r}, expected {reason!r}")
    except Exception as e:
        wrong.append(f"{name}: crashed with {type(e).__name__}: {e}")


def accepted(name, value, act):
    global done
    done += 1
    try:
        got = act()
        if got != value:
            wrong.append(f"{name}: {got!r}, expected {value!r}")
    except Exception as e:
        wrong.append(f"{name}: {type(e).__name__}: {e}")


class Copy:
    """The answers for one task with one file rewritten."""

    def __init__(self, task, problem=None):
        self.task, self.problem = task, problem
        self.edits = []

    def edit(self, file, change):
        self.edits.append((file, change))
        return self

    def check(self, service):
        with tempfile.TemporaryDirectory() as t:
            d = Path(t) / self.task
            shutil.copytree(ANSWERS / self.task, d)
            for file, change in self.edits:
                f = d / file
                old = f.read_text()
                new = change(old)
                if new == old:
                    raise AssertionError(f"{file}: the change does nothing")
                f.write_text(new)
            problem = None
            if self.problem:
                source, change = self.problem
                old = (HERE / "problems" / source).read_text()
                new = change(old)
                if new == old:
                    raise AssertionError("the change of the problem does nothing")
                problem = Path(t) / source
                problem.write_text(new)
            return SERVICES[service](Task(d, problem))


def line(i, change):
    """Rewrite line i of a file; `None` removes it."""
    def act(text):
        lines = text.splitlines()
        new = change(lines[i])
        lines[i:i + 1 or None] = [] if new is None else [new]
        return "\n".join(lines) + "\n"
    return act


def swap(old, new, count=1):
    def act(text):
        if old not in text:
            raise AssertionError(f"{old!r} does not occur")
        return text.replace(old, new, count)
    return act


def fewer(text):
    """Drop the last clause and correct the count in the header."""
    head, *lines = text.splitlines()
    w = head.split()
    return "\n".join([f"p cnf {w[2]} {int(w[3]) - 1}", *lines[:-1]]) + "\n"


def more(text):
    head, *lines = text.splitlines()
    w = head.split()
    return "\n".join([f"p cnf {w[2]} {int(w[3]) + 1}", *lines, "-1 0"]) + "\n"


# ------------------------------------------------------------ problems
def case(**change):
    j = json.loads((HERE / "problems" / "squares.json").read_text())
    for k, v in change.items():
        if v is None:
            del j[k]
        else:
            j[k] = v
    return lambda: exact.read_case(json.dumps(j))


def model(**change):
    m = json.loads((HERE / "problems" / "squares.json").read_text())["model"]
    return case(model=m | change)


good = json.loads((HERE / "problems" / "squares.json").read_text())["model"]["table"]
accepted("case", "square-swap-four", lambda: case()()[0])
refused("case: unknown field", "unknown field extra", case(extra=1))
refused("case: no query", "missing field query", case(query=None))
refused("case: other schema", "unknown schema", case(schema="one-law-case/2"))
refused("case: k = 0", "must be positive", case(k=0))
refused("case: k is true", "not a natural number", case(k=True))
refused("case: name out of range", "name out of range", case(k=1))
refused("case: variable index true", "not a natural number", case(law=[["v", True], ["v", 0]]))
refused("case: negative index", "not a natural number", case(law=[["v", -1], ["v", 0]]))
refused("case: law with one side", "ordered pair", case(law=[["v", 0]]))
refused("case: malformed tree", "expected ['*'", case(law=[["v", 0], ["*", ["v", 0]]]))
refused("case: empty tree", "nonempty list", case(law=[["v", 0], []]))
refused("case: field twice", "field given twice", lambda: exact.read_case('{"k": 1, "k": 2}'))
refused("case: NaN", "not JSON data", lambda: exact.read_case('{"k": NaN}'))
refused("model: entry true", "not a natural number", model(table=[[False, 0, 1, 1], *good[1:]]))
refused("model: entry out of range", "out of range", model(table=[[4, 0, 1, 1], *good[1:]]))
refused("model: short row", "not square", model(table=[[0, 0, 1], *good[1:]]))
refused("model: assignment too short", "wrong length", model(assignment=[0]))
refused("model: size 0", "must be positive", model(size=0, table=[]))
refused("clauses: symbol with two arities", "two arities",
        lambda: exact.signature(exact.read_clauses("cnf(a, axiom, f(X) = f(X,X)).")))
refused("clauses: function and relation", "both a function and a relation",
        lambda: exact.signature(exact.read_clauses("cnf(a, axiom, p(p(X))).")))

# ------------------------------------------------------------ the answers, unchanged
for d in sorted(ANSWERS.iterdir()):
    if d.is_dir():
        want = "model" if (d / "minisat.model").read_text().startswith("SAT") else "excluded"
        for s in SERVICES:
            accepted(f"{d.name} {s}", "no proof" if want == "excluded" and s in ("minisat", "clingo") else want,
                     lambda: Copy(d.name).check(s))

# ------------------------------------------------------------ clauses and dictionary
E, F = "exchange-bac.p-2", "exchange-bc.p-2"
C = lambda file, change, task=E: Copy(task).edit(file, change)
refused("a clause removed", "clauses of the problem are missing", lambda: C("clauses.cnf", fewer).check("cadical"))
refused("a clause added", "clauses are not from the problem", lambda: C("clauses.cnf", more).check("cadical"))
refused("the count wrong", "wrong number of clauses", lambda: C("clauses.cnf", line(-1, lambda _: None)).check("cadical"))
refused("a final 0 missing", "bad line", lambda: C("clauses.cnf", line(1, lambda l: l[:-2])).check("cadical"))
refused("two names exchanged", "clauses of the problem are missing",
        lambda: C("clauses.cnf.map", lambda t: swap("1 " + t.splitlines()[0].split()[1], "1 @")(t)
                  .replace(t.splitlines()[-1].split()[1], t.splitlines()[0].split()[1]).replace("@", t.splitlines()[-1].split()[1])).check("cadical"))
refused("a name used twice", "a name is used twice",
        lambda: C("clauses.cnf.map", lambda t: line(1, lambda l: "2 " + t.splitlines()[0].split()[1])(t)).check("cadical"))
refused("a name missing", "does not cover the variables", lambda: C("clauses.cnf.map", line(-1, lambda _: None)).check("cadical"))

# ------------------------------------------------------------ another problem of the same type
for name, reason, change in (
        ("the query changed", "clauses of the problem are missing", swap("b(a(c)) != c", "b(c) != c")),
        ("one sign changed", "clauses of the problem are missing", swap("b(a(c)) != c", "b(a(c)) = c")),
        ("one law removed", "clauses are not from the problem", swap("cnf(ab, axiom, a(b(f(X))) = f(X)).", "")),
        ("one law and its symbol removed", "wrong set of atoms", swap("cnf(gf, axiom, g(f(X)) = X).", ""))):
    refused(name, reason, lambda: Copy(E, ("exchange-bac.p", change)).check("cadical"))
accepted("clauses reordered, variables renamed", "excluded", lambda: Copy(E, ("exchange-bac.p", lambda t: "\n".join(
    reversed(t.replace("X", "Y").strip().splitlines())))).check("cadical"))

# ------------------------------------------------------------ proofs
steps = [l for l in (ANSWERS / E / "cadical.lrat").read_text().splitlines() if l.split()[1] != "d"]
last = steps[-1]
refused("the last step missing", "does not end with the empty clause",
        lambda: C("cadical.lrat", lambda t: "\n".join(l for l in t.splitlines() if l != last) + "\n").check("cadical"))
refused("an empty proof", "does not end with the empty clause", lambda: C("cadical.lrat", lambda t: "").check("cadical"))
refused("a premise missing", "does not follow from its premises",
        lambda: C("cadical.lrat", lambda t: t.replace(last, " ".join(last.split()[:-2] + ["0"]))).check("cadical"))
refused("an unknown premise", "unknown premise 99999",
        lambda: C("cadical.lrat", lambda t: t.replace(last, " ".join(last.split()[:-2] + ["99999", "0"]))).check("cadical"))
refused("the same conclusion from another parent", "does not follow from its premises",
        lambda: C("cadical.lrat", lambda t: t.replace(last, " ".join([*last.split()[:2], *["1"] * (len(last.split()) - 3), "0"]))).check("cadical"))
refused("a proof of another problem", "step", lambda: C("cadical.lrat", lambda t: (ANSWERS / "squares.json-2" / "cadical.lrat").read_text()).check("cadical"))
refused("a step without premises", "does not follow from its premises", lambda: C("cadical.lrat", lambda t: "9999 0 0\n").check("cadical"))
refused("a step cut before its premises", "no hints", lambda: C("cadical.lrat", lambda t: "9999 0\n").check("cadical"))

# ------------------------------------------------------------ answers from MeTTa
sat, asp = "cetta-sat.txt", "cetta-asp.txt"
refused("the question changed", "other input", lambda: C("cetta-sat.metta", swap("(clause ", "(clause  ")).check("cetta-sat"))
refused("neither answer", "neither model nor refutation", lambda: C(sat, swap("(unsat ", "(maybe ")).check("cetta-sat"))
refused("no certificate", "no certificate", lambda: C(sat, swap("(certificate", "(certificates")).check("cetta-sat"))
refused("an unknown step", "unknown step", lambda: C(sat, swap("(rup ", "(rap ")).check("cetta-sat"))
refused("a loop step in a clause proof", "not accepted here", lambda: C(sat, swap("(rup ", "(loop ")).check("cetta-sat"))


def without_first(text):
    i = text.index("(rup ")
    j = text.index("(rup ", i + 1)
    return text[:i] + text[j:]


refused("the first step missing", "unknown premise", lambda: C(sat, without_first).check("cetta-sat"))
refused("the first step missing, stable models", "unknown premise", lambda: C(asp, without_first).check("cetta-asp"))
refused("an unproved clause in a loop step", "loop clause", lambda: C(asp, lambda t: t[:t.index("(rup ")] + "(loop "
        + t[t.index("(rup ") + 5:].split(")", 1)[0] + ") (0) 0)" + t[t.index(")", t.index(") (", t.index("(rup ")) + 2) + 2:]).check("cetta-asp"))
refused("one cell of the model removed", "0 values", lambda: C(sat, lambda t: t.replace(t[t.index("(cell"):t.index(")", t.index(")", t.index("(cell")) + 1) + 1], "", 1), F).check("cetta-sat"))
refused("one cell with two values", "2 values", lambda: C(sat, lambda t: t.replace("(cell c () 0)", "(cell c () 0) (cell c () 1)").replace(
    "(cell c () 1)", "(cell c () 1) (cell c () 0)", 1) if "(cell c () 0)" not in t else t.replace("(cell c () 0)", "(cell c () 0) (cell c () 1)"), F).check("cetta-sat"))
refused("a value outside the domain", "unknown atom", lambda: C(sat, lambda t: t.replace("(cell c () 0)", "(cell c () 2)").replace("(cell c () 1)", "(cell c () 2)"), F).check("cetta-sat"))
refused("a wrong value", "the tables fail", lambda: C(sat, lambda t: t.replace("(cell g (0) 0)", "(cell g (0) @)").replace("(cell g (0) 1)", "(cell g (0) 0)").replace("@", "1"), F).check("cetta-sat"))
refused("an answer cut short", "answer", lambda: C(sat, lambda t: t.rstrip()[:-1] + "\n", F).check("cetta-sat"))

# ------------------------------------------------------------ answers from other solvers
refused("minisat: a variable missing", "not a complete assignment", lambda: C("minisat.model", lambda t: t.replace(" 0\n", "\n").rsplit(" ", 1)[0] + " 0\n", F).check("minisat"))
refused("minisat: all variables false", "0 values", lambda: C("minisat.model", lambda t: "SAT\n" + " ".join("-" + w.lstrip("-") if w != "0" else w for w in t.split()[1:]) + "\n", F).check("minisat"))
refused("clingo: the question changed", "other input", lambda: C("clingo.lp", lambda t: t + "x(1).\n", F).check("clingo"))

# ------------------------------------------------------------ ground programs
both = [("rule", "a", ("b",), ()), ("rule", "b", ("a",), ()), ("constraint", (), ("a", "b"))]
comp = exact.Completion(exact.normal_rules(both))
loop = [("loop", 7, [-1], ((0, 1), 0)), ("loop", 8, [-2], ((0, 1), 1)), ("rup", 9, [], [7, 8, 3])]
accepted("a loop", None, lambda: comp.check(loop))
refused("a loop with a false clause", "not the loop clause", lambda: comp.check([("loop", 7, [-2], ((0, 1), 0)), *loop[1:]]))
refused("a set that is no loop", "not the loop clause", lambda: comp.check([("loop", 7, [-1], ((0,), 0)), *loop[1:]]))
refused("a loop atom out of range", "bad atom", lambda: comp.check([("loop", 7, [-1], ((0, 9), 0)), *loop[1:]]))
refused("the head of a constraint in a loop", "constraint head in a loop", lambda: comp.check([("loop", 7, [-3], ((2,), 2)), *loop[1:]]))


def pigeons(p, h, skip=None):
    at = [("in", i, j) for i in range(p) for j in range(h)]
    st = [("choice", a, (), ()) for a in at] + [("constraint", (), tuple(("in", i, j) for j in range(h))) for i in range(p)]
    st += [("constraint", (("in", i, j), ("in", k, j)), ()) for j in range(h) for k in range(p) for i in range(k) if (i, k, j) != skip]
    c = exact.Completion(exact.normal_rules(st))
    return c, [2 * p * h + i for i in range(p)], [[c.number["in", i, j] - 1 for i in range(p)] for j in range(h)]


def hall(c, groups, cliques, clause=()):
    return lambda: c.check([("hall", 9999, list(clause), (tuple(groups), tuple(map(tuple, cliques))))])


c, g, q = pigeons(3, 2)
accepted("three pigeons in two holes", None, hall(c, g, q))
refused("only two of the groups", "too many cliques", hall(c, g[:2], q))
refused("one clique missing", "group atom outside the cliques", hall(c, g, q[:1]))
refused("a group twice", "bad group", hall(c, [g[0], *g[:2]], q))
refused("a pair that is not excluded", "pair not excluded", hall(pigeons(3, 2, skip=(0, 1, 0))[0], g, q))
refused("cliques that overlap", "empty or overlap", hall(c, g, [q[0], q[0] + q[1]]))

print(f"{done} checks, {len(wrong)} wrong" + (", without assert" if not __debug__ else ""))
for w in wrong:
    print("  ", w)
sys.exit(1 if wrong else 0)
