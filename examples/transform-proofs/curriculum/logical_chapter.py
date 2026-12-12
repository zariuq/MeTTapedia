"""Read named propositional and quantified proofs through the binder lane."""

from lesson import HERE, native, roots, source_forms

BINDERS = HERE.parent / "binders/lessons"
RULES = [
    BINDERS / "nameless.tcalc",
    HERE / "logic.tcalc",
    BINDERS / "quantifiers.tcalc",
    BINDERS / "names.tcalc",
    HERE / "chapters/logical-laws.tcalc",
]


def check_logic(form, work, grants=()):
    _, name, params, goal, proof = form
    theory = [
        ("prop", "bottom"),
        ("allows", "false-elimination", ("const", "bottom")),
        ("allows", "false-elimination", "bottom"),
        *grants,
    ]
    for key, typ in params:
        theory.append(("prop", key) if typ == "Prop" else ("given", key, typ))
    from binder_admission import admit

    admit(
        [*(t for t in theory if t[0] in ("prop", "given")), ("claim", name, goal, proof)],
        work,
        RULES,
    )
    fs, _ = native([*theory, ("claim", name, goal, proof)], work, RULES)
    if ("shown", name, goal) not in fs or not any(
        a[:2] == ("proved-nameless", name)
        and a[3] == proof
        and ("nameless-claim", name, a[2], proof) in fs
        for a in fs
    ):
        raise ValueError(f"{name}: no checked nameless receipt")
    return proof


def coq(t):
    if isinstance(t, str):
        return {"bottom": "False", "refl": "eq_refl"}.get(t, t)
    h, *args = t
    a = list(map(coq, args))
    if h in ("implies", "and", "or", "="):
        sym = {"implies": "->", "and": "/\\", "or": "\\/", "=": "="}[h]
        return "(" + f" {sym} ".join(a) + ")"
    if h in ("exists", "forall"):
        return f"({h} {a[0]} : nat, {a[1]})"
    if h == "intro":
        return f"(fun {a[0]} => {a[1]})"
    if h == "either":
        return f"(match {a[0]} with or_introl {a[1]} => {a[2]} | or_intror {a[3]} => {a[4]} end)"
    if h == "open":
        return f"(match {a[0]} with ex_intro _ {a[1]} {a[2]} => {a[3]} end)"
    prim = {
        "apply": "",
        "abort": "False_rect _",
        "pair": "conj",
        "inl": "or_introl _",
        "inr": "or_intror _",
        "fst": "proj1",
        "snd": "proj2",
        "witness": "ex_intro _",
        "em": "XM",
    }
    return "(" + " ".join(x for x in [prim.get(h, h), *a] if x) + ")"


def logical_readback(ch, form, work):
    _, name, params, goal, how = form
    grants = [("em-law", ("const", "bottom"))] if "Axiom XM " in ch.source else []
    proof = check_logic(form, work, grants)
    bind = " ".join(
        f"({v} : " + {"Predicate": "nat -> Prop", "Prop": "Prop", "Nat": "nat"}[t] + ")"
        for v, t in params
    )
    stmt = (f"forall {bind}, " if bind else "") + coq(goal)
    names = " ".join(v for v, _ in params)
    pf = (f"intros {names}. " if names else "") + "exact " + coq(proof) + "."
    uses = {"imp_refl": "P", "modus_ponens": "P Q f p"}
    ch.add(name, stmt, pf, f"exact (native_{name} {uses[name]})." if name in uses else None)
    if "(em " in str_form(how):
        try:
            check_logic(form, work)
        except ValueError as ex:
            if "no checked nameless receipt" not in str(ex):
                raise
        else:
            raise ValueError("the classical proof survived removal of its licence")


def str_form(t):
    from lesson import display

    return display(t)


def transport_readback(ch, form, work):
    _, name, params, goal, proof = form
    dep = work / "transport-rules.tcalc"
    from lesson import display

    dep.write_text(
        "\n".join(
            display(t)
            for t in source_forms(HERE.parent / "dependent-proofs.tcalc")
            if t[0] == "rule"
        )
    )
    fs, _ = native(
        [*(("given", k, v) for k, v in params), ("prove", name, goal, proof)], work, [dep]
    )
    if roots(fs).get(name) != (goal, proof):
        raise ValueError("dependent transport refused")
    ((_, _, _, (_, a, f, x, y)),) = [
        t for t in fs if t[:3] == ("typed", proof, goal) and t[3][0] == "move"
    ]
    _, e, q = proof
    stmt = (
        f"forall ({a}:Type) ({x} {y}:{a}), {x}={y} -> forall {f}:{a}->Prop, {f} {x} -> {coq(goal)}"
    )
    ch.add(name, stmt, f"intros {a} {x} {y} {e} {f} {q}. exact (@eq_rect {a} {x} {f} {q} {y} {e}).")


def even_readback(ch, form, work, base, step):
    _, name, n, how = form
    facts, _ = native([("prove", name, ("even", n), how)], work, [HERE / "structural.tcalc"])
    _, p = roots(facts)[name]

    def term(x):
        if x == "ev0":
            return base
        tag, sub = x
        if tag != "evSS":
            raise ValueError(x)
        return f"({step} _ {term(sub)})"

    ch.add(name, "even " + n, "exact " + term(p) + ".")
