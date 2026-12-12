"""Use the curriculum's coefficient checker on the two sides published by HOL."""

from lesson import HERE, display, parse
from hol_basis import LIB
from sources import run
from lesson import CETTA


def check(l, r, clauses, work):
    def symbol(name):
        return "k" + "".join(str(ord(x)) + "_" for x in name)

    plus = symbol("arithmetic.+")

    def app(f, *args):
        for a in args:
            f = ("ap", f, a)
        return f

    doubles = set()
    for _, lhs, rhs in clauses:
        if (
            isinstance(lhs, tuple)
            and len(lhs) == 3
            and isinstance(lhs[1], str)
            and isinstance(lhs[2], str)
            and lhs[2].startswith("$")
            and rhs == app(plus, lhs[2], lhs[2])
        ):
            doubles.add(lhs[1])
    strict = (
        isinstance(l, tuple)
        and isinstance(l[1], tuple)
        and l[1][1] == symbol("prim_rec.<")
        and r == symbol("bool.T")
    )
    if not strict and not doubles:
        return False
    if strict:
        l, r = l[1][2], l[2]
    subs = set()
    coords = set()

    def expr(t):
        if t == "zero":
            u = "0"
        elif isinstance(t, str) and t.startswith("rigid"):
            u = t
            coords.add(t)
        elif isinstance(t, tuple) and t[1] == "suc":
            u = ("+", expr(t[2]), "1")
            subs.add("1")
        elif isinstance(t, tuple) and t[1] in doubles:
            a = expr(t[2])
            subs.add(("+", a, a))
            u = (t[1], a)
        elif isinstance(t, tuple) and isinstance(t[1], tuple) and t[1][1] == plus:
            u = ("+", expr(t[1][2]), expr(t[2]))
        else:
            raise ValueError("outside the additive fragment")
        subs.add(u)
        return u

    try:
        a, b = expr(l), expr(r)
    except ValueError:
        return False
    vs = ["unit", *sorted(coords)]
    basis = "end"
    for v in reversed(vs):
        basis = ("more", v, basis)
    facts = [("sum-variable", "hol", v) for v in coords]
    facts.extend(
        ("equation", ("apply", h, ("var", "x")), ("add", ("var", "x"), ("var", "x")))
        for h in doubles
    )
    if strict:
        facts.append(("less-claim", "hol", a, b, basis))
        a = ("+", a, "1")
        subs.update((a, "1"))
    facts.append(("sum-claim", "hol", a, b, basis))

    def ceiling(t):
        if isinstance(t, str):
            return int(t) if t.isdecimal() else 1
        if t[0] == "+":
            return ceiling(t[1]) + ceiling(t[2])
        return 2 * ceiling(t[1])

    # Supply a finite domain of candidate coefficients. The native addition
    # and coordinate rules choose, check and compare the actual coefficients.
    for t in subs:
        for v in vs:
            facts.extend(
                ("coefficient", "hol", t, v, str(k)) for k in range(ceiling(t) + 1)
            )
    path = work / "coefficients.tcalc"
    path.write_text(
        "(step every)\n(store set)\n(observe outcomes)\n"
        + (HERE / "nat-sums.tcalc").read_text()
        + "\n"
        + (LIB / "hol-sums.tcalc").read_text()
        + "\n"
        + "\n".join(map(display, facts))
        + "\n"
    )
    output = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", path],
        work,
    ).splitlines()
    (store,) = (parse(s) for s in output if s.startswith("(outcome "))
    want = ("strict-successor", "hol") if strict else ("sum-equal", "hol", a, b, basis)
    if want not in store or "(finished true)" not in output[-1]:
        raise ValueError("arithmetic certificate refused")
    return True
