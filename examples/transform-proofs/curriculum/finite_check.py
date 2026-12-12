from lesson import HERE, source_forms, native, roots, display
from sources import COURSE, run


def proof(g):
    if g == "leaf":
        return "reflexivity"
    _, p, left, right = g
    # Use the actual chosen variable and both children of the emitted tree.
    k = {"P": 0, "Q": 1}[p]
    return f"destruct (v {k}); [ {proof(right)} | {proof(left)} ]"


def formula(f):
    if f == "P":
        return "(FVar 0)"
    if f == "Q":
        return "(FVar 1)"
    if f[0] == "not":
        return f"(Neg {formula(f[1])})"
    head = {"and": "And", "or": "Or", "implies": "Imp"}[f[0]]
    return f"({head} {formula(f[1])} {formula(f[2])})"


def check(path, work):
    fs = source_forms(path)
    props = [x[1] for x in fs if x[0] == "prop"]
    vs = "nil"
    for p in reversed(props):
        vs = ("cell", p, vs)
    _, name, goal, how = next(f for f in fs if f[0] == "show")

    def trial(g, w):
        f, k = native(
            [*(f for f in fs if f[0] == "prop"), ("show", name, g, w), ("catalog", vs)],
            work,
            [HERE / "valuations.tcalc"],
            True,
        )
        return roots(f), k, [x for x in f if x[0] == "countermodel"]

    good, k, _ = trial(goal, how)
    g, cert = good[name]
    assert g == goal
    same, j, _ = trial(g, cert)
    assert good == same
    bad = (goal[0], props[0])
    negative, _, counter = trial(bad, how)
    if name in negative or not counter:
        raise ValueError("missing valuation counterexample")
    original = (COURSE / "Coq/ICL11_tableau.v").read_text()
    for target, ok in [(goal, True), (bad, False)]:
        kind, f = target
        p = work / "Valuation.v"
        p.write_text(
            original
            + f"\nLemma returned : forall v, eval v {formula(f)} = {'true' if kind == 'valid' else 'false'}.\nProof. intro v; simpl; {proof(cert)}. Qed.\n"
        )
        run(["rocq", "c", p], work, expect=ok, errors=("unify", "expected", "type"))
    return [
        f"{name}: {display(cert)}; {len(display(how))}/{len(display(cert))} chars, {k}/{j} firings; countermodel {display(counter[0][2])}"
    ]


def gentzen(path, work):
    fs = source_forms(path)
    _, name, goal, w = fs[-1]

    def attempt(g):
        f, k = native([*fs[:-1], ("show", name, g, w)], work, [HERE / "sequents.tcalc"], True)
        return roots(f), k

    good, k = attempt(goal)
    g, cert = good[name]
    assert g == goal
    _, context, form = g
    assert form == ("implies", ("and", "P", "Q"), ("and", "Q", "P"))
    bad = ("sequent", context, ("implies", form[1], "Bot"))
    assert name not in attempt(bad)[0]

    def member(i):
        if i == "zero":
            return "(or_introl eq_refl)"
        return "(or_intror " + member(i[1]) + ")"

    def obj(f):
        if isinstance(f, str):
            return {"P": "a", "Q": "b", "Bot": "Bot"}[f]
        return (
            "("
            + {"and": "And", "or": "Or", "implies": "Imp"}[f[0]]
            + " "
            + obj(f[1])
            + " "
            + obj(f[2])
            + ")"
        )

    def context(xs):
        return "nil" if not xs else f"({obj(xs[0])} :: {context(xs[1:])})"

    def offset(i):
        return 0 if i == "zero" else 1 + offset(i[1])

    def tree(t, env, g):
        G = context(env)
        match t:
            case ("impR", p):
                _, a, b = g
                return f"(s_impR {G} {obj(a)} {obj(b)} {tree(p, [a, *env], b)})"
            case ("andL", i, p):
                _, a, b = env[offset(i)]
                return f"(s_andL {G} {obj(a)} {obj(b)} {obj(g)} {member(i)} {tree(p, [a, b, *env], g)})"
            case ("andR", p, q):
                _, a, b = g
                return f"(s_andR {G} {obj(a)} {obj(b)} {tree(p, env, a)} {tree(q, env, b)})"
            case ("ax", i):
                return f"(s_ax {G} {obj(g)} {member(i)})"
            case _:
                raise ValueError(t)

    base = (COURSE / "Coq/ICL12_gentzen.v").read_text()
    for right, ok in [("(And b a)", True), ("Bot", False)]:
        f = work / "Gentzen.v"
        f.write_text(
            base
            + f"\nDefinition returned (a b:form) : seq nil (Imp (And a b) {right}) := {tree(cert, [], form)}.\n"
        )
        run(["rocq", "c", f], work, expect=ok, errors=("expected", "type", "infer"))
    return [f"{name}: {display(cert)}; {len(display(w))} proof chars, {k} firings"]
