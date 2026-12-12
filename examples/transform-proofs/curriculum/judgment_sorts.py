"""Formation for the first-order judgment fragment used in the curriculum."""
import re


def check_tokens(t):
    if isinstance(t, tuple):
        for x in t:
            check_tokens(x)
    elif not re.fullmatch(r"\??[A-Za-z][A-Za-z0-9_.-]*", t):
        raise ValueError(f"invalid author symbol {t!r}")


def check_sorts(terms, symbols, context=None, expected="Prop"):
    known = dict(context or {})
    equalities = []
    bound, outside = set(), set()

    def check(t, expected, scope):
        if isinstance(t, str) and t.startswith("?"):
            if t not in scope:
                outside.add(t)
            old = known.get(t)
            if old and expected and old != expected:
                raise ValueError(f"{t}: expected {expected}, found {old}")
            if expected:
                known[t] = expected
            return known.get(t)
        name, *args = t if isinstance(t, tuple) else (t,)
        if name == "exists":
            x, body = args
            if not isinstance(x, str) or not x.startswith("?") or x in bound:
                raise ValueError("use distinct bound variables")
            bound.add(x)
            check(body, "Prop", scope | {x})
            result = "Prop"
        elif name == "eq":
            a, b = args
            sa, sb = check(a, None, scope), check(b, None, scope)
            if sa:
                check(b, sa, scope)
            if sb:
                check(a, sb, scope)
            if not sa and not sb:
                equalities.append((a, b))
            result = "Prop"
        else:
            if name not in symbols:
                raise ValueError(f"undeclared constructor or operation {name}")
            result, *inputs = symbols[name]
            if len(inputs) != len(args):
                raise ValueError(f"{name} expects {len(inputs)} arguments")
            for x, s in zip(args, inputs):
                check(x, s, scope)
        if expected and result != expected:
            raise ValueError(f"{t}: expected {expected}, found {result}")
        return result

    for j in terms:
        check(j, expected, set())
    if outside & bound:
        raise ValueError("a bound variable also occurs free")
    for _ in range(len(equalities) + 1):
        for a, b in equalities:
            sa, sb = known.get(a), known.get(b)
            if sa and sb and sa != sb:
                raise ValueError("equality endpoints have different sorts")
            if sa or sb:
                known[a] = known[b] = sa or sb
    if (outside | bound) - known.keys():
        raise ValueError("an equality variable needs a sort from its context")
    return known, bound


def ground_formation(signature, requests, work):
    """Ask Transform to reconstruct the sorts of ground syntax, including malformed inputs."""
    from lesson import native
    program = []
    for declaration in signature:
        if declaration[0] != "symbol":
            continue
        _, head, result, *inputs = declaration
        args = tuple(f"$a{i}" for i in range(len(inputs)))
        term = (head, *args) if args else head
        demand = ("syntax-query", term)
        if args:
            program.append(("rule", f"inspect-{head}", ("read", demand),
                            ("make", *(("syntax-query", a) for a in args))))
        premises = tuple(("formed", a, sort) for a, sort in zip(args, inputs))
        program.append(("rule", f"form-{head}", ("read", demand, *premises), ("make", ("formed", term, result))))
    facts, _ = native([*program, *(("syntax-query", t) for t, _ in requests)], work)
    return [("formed", t, sort) in facts for t, sort in requests]
