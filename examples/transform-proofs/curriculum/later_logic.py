"""Reify source-level derivations from the ordered premises of native logic receipts."""

from lesson import HERE, native, roots
from chapter_decisions import finite


def transform(t, table):
    if isinstance(t, str):
        return table.get(t, t)
    return tuple(transform(x, table) for x in t)


def formula(t):
    if isinstance(t, str):
        return t
    return "(" + " ".join(formula(x) for x in t) + ")"


FORMS = {"Imp": "implies", "Or": "or", "And": "and", "Bot": "bottom"}


def logic_proof(ch, f, work):
    tag, name, params, *rest = f
    if tag == "seq":
        assumptions, g, method = rest
        ctx = "nil"
        for a in reversed(assumptions):
            ctx = ("cell", transform(a, FORMS), ctx)
        claim = ("sequent", ctx, transform(g, FORMS))
        fs, _ = native(
            [("show", name, claim, transform(method, FORMS))],
            work,
            [HERE / "sequents.tcalc", HERE / "sequent-premises.tcalc"],
        )
        target, p = roots(fs)[name]
        if target != claim:
            raise ValueError(name)

        def mem(i):
            return "left; reflexivity" if i == "zero" else "right; " + mem(i[1])

        def read(p):
            op, *args = p
            if op == "ax":
                return "apply s_ax. " + mem(args[0]) + "."
            if op == "impR":
                return "apply s_impR. " + read(args[0])
            if op == "andR":
                return (
                    "apply s_andR. { " + read(args[0]) + " } { " + read(args[1]) + " }"
                )
            if op in ("andL", "impL"):
                return (
                    "eapply s_"
                    + op
                    + ". { "
                    + mem(args[0])
                    + ". } "
                    + " ".join("{ " + read(q) + " }" for q in args[1:])
                )
            raise ValueError(p)

        gamma = "(" + " :: ".join([*(formula(a) for a in assumptions), "nil"]) + ")"
        stmt = f"forall {' '.join(params)} : form, seq {gamma} {formula(g)}"
        ch.add(name, stmt, "intros. " + read(p))
    elif tag == "nd":
        g, method = rest
        goal = transform(g, FORMS)
        fs, _ = native(
            [("claim", name, goal, method), *(("prop", a) for a in params)],
            work,
            [HERE / "logic.tcalc"],
        )
        if roots(fs).get(name) != (goal, method):
            raise ValueError(name)
        # Reconstruct the original object-level nd constructors. Synthesized
        # input types select the intermediate formula of implication elimination.
        synth = {(a[1], a[2]): a[3] for a in fs if a[0] == "synth"}

        def go(p, expected, env="empty", labels=()):
            if isinstance(p, str):
                i = labels.index(p)
                return "apply nd_ax. " + "right; " * i + "left; reflexivity."
            op, *a = p
            if op == "intro":
                return "apply nd_impI. " + go(
                    a[1], expected[2], ("bind", a[0], expected[1], env), (a[0], *labels)
                )
            if op == "pair":
                return (
                    "apply nd_andI. { "
                    + go(a[0], expected[1], env, labels)
                    + " } { "
                    + go(a[1], expected[2], env, labels)
                    + " }"
                )
            if op in ("fst", "snd"):
                return (
                    "eapply "
                    + {"fst": "nd_andE1", "snd": "nd_andE2"}[op]
                    + ". "
                    + go(a[0], synth[env, a[0]], env, labels)
                )
            if op in ("inl", "inr"):
                return (
                    "apply "
                    + {"inl": "nd_orI1", "inr": "nd_orI2"}[op]
                    + ". "
                    + go(a[0], expected[1 if op == "inl" else 2], env, labels)
                )
            if op == "apply":
                ft = synth[env, a[0]]
                typ = formula(transform(ft[1], {v: k for k, v in FORMS.items()}))
                return (
                    f"apply nd_impE with {typ}. {{ "
                    + go(a[0], ft, env, labels)
                    + " } { "
                    + go(a[1], ft[1], env, labels)
                    + " }"
                )
            raise ValueError(p)

        ch.add(
            name,
            "forall " + " ".join(params) + " : form, nd nil " + formula(g),
            "intros. " + go(method, goal),
        )
    else:
        raise ValueError(tag)


def valuation(ch, f, work):
    tag, name, params, g, *rest = f
    variables = []

    def abstract(t):
        if isinstance(t, str) and t == "Bot":
            return "false"
        if isinstance(t, str) or t[0] in ("FVar", "Var"):
            if t not in variables:
                variables.append(t)
            return "bit" + str(variables.index(t))
        return (
            {"Imp": "implies", "And": "and", "Or": "or", "Neg": "not"}[t[0]],
            *map(abstract, t[1:]),
        )

    if tag == "decision":
        q = abstract(g)
        vs = "nil"
        for i in reversed(range(len(variables))):
            vs = ("cell", "bit" + str(i), vs)
        fs, _ = native(
            [
                ("show", name, ("valid", q), "decide"),
                ("catalog", vs),
                *(("prop", "bit" + str(i)) for i in range(len(variables))),
            ],
            work,
            [HERE / "valuations.tcalc"],
        )
        if rest[0] == "true":
            if name not in roots(fs):
                raise ValueError("unclosed valuation tree")
        elif not any(a[:2] == ("countermodel", name) for a in fs):
            raise ValueError("missing countervaluation")
        ch.add(name, f"decide_valid {formula(g)} = {rest[0]}", "reflexivity.")
        return
    if tag == "incompatible":
        q = ("not", ("and", abstract(g), abstract(rest[0])))
    else:
        q = abstract(g)
        if rest[0] == "false":
            q = ("not", q)
    keys = ["bit" + str(i) for i in range(len(variables))]
    (witness,) = finite(q, keys, work)
    ns = [x for x, _ in params] if tag != "decision" else []
    binders = " ".join(f"({x} : {dict(Form='form', N='nat')[s]})" for x, s in params)

    def split(t):
        if t == "holds":
            return "simpl in *; intuition discriminate."
        _, k, l, r = t
        var = variables[keys.index(k)]
        expr = "(eval v " + var + ")" if isinstance(var, str) else "(v " + var[1] + ")"
        return f"destruct {expr}; [ {split(r).rstrip('.')} | {split(l).rstrip('.')} ]."

    if tag == "incompatible":
        stmt = f"forall {binders} v, eval v {formula(g)} = true -> eval v {formula(rest[0])} = true -> False"
        body = "intros " + " ".join(ns) + " v hf hn. simpl in *. " + split(witness)
    elif tag == "decision":
        stmt = f"decide_valid {formula(g)} = {rest[0]}"
        body = "reflexivity."
    else:
        stmt = f"forall {binders} v, eval v {formula(g)} = {rest[0]}"
        body = "intros " + " ".join(ns) + " v. simpl. " + split(witness)
    ch.add(name, stmt, body)


def existing(ch, tag, work):
    # The existing gates build source proofs from the checked native witnesses.
    # Reuse the returned proof directly at the pinned declaration.
    if tag == "sound":
        from meta_check import check

        check(HERE / "14-soundness.tcalc", work)
        prefix = (work / "Sound.v").read_text()
        start = prefix.index("Lemma cons_models")
        block = prefix[start : prefix.rindex("Qed.") + 4]
        # The context-extension proof comes from the same native run.
        base = prefix[:start]
        begin = base.index("From Stdlib Require Import Arith.")
        ch.helpers += base[begin:] + block + "\n"
        name = "nd_sound"
        stmt = "forall G a, nd G a -> forall v, models v G -> eval v a = true"
    else:
        from classical_check import check

        check(
            HERE
            / ("15-completeness.tcalc" if tag == "complete" else "16-decision.tcalc"),
            work,
        )
        s = (work / "Composition.v").read_text()
        start = (
            s.index("Lemma incl_lits_dedup")
            if tag == "complete"
            else s.index("Theorem returned")
        )
        ch.helpers += s[start : s.index("Fail Definition wrong", start)] + "\n"
        name, stmt = (
            ("nd_complete", "forall a, (forall v, eval v a=true) -> nd nil a")
            if tag == "complete"
            else (
                "decide_valid_correct",
                "forall a, decide_valid a=true <-> (forall v, eval v a=true)",
            )
        )
    ch.add(name, stmt, "exact returned.")


def signed_step(form, work):
    _, op, *branches = form
    if op != "implication":
        raise ValueError(op)

    def sign(v, a):
        return a if v == "true" else ("implies", a, "bottom")

    def formtext(t):
        return formula(transform(t, {"implies": "Imp", "bottom": "Bot"}))

    arms = {}
    for x, y, p in branches:
        if (x, y) in arms or x not in ("true", "false") or y not in ("true", "false"):
            raise ValueError("invalid or repeated truth case")
        a, b = sign(x, "a"), sign(y, "b")
        goal = sign(
            "false" if x == "true" and y == "false" else "true", ("implies", "a", "b")
        )
        proof = ("intro", "leftIH", ("intro", "rightIH", p))
        f = ("claim", "branch", ("implies", a, ("implies", b, goal)), proof)
        fs, _ = native(
            [
                f,
                ("prop", "a"),
                ("prop", "b"),
                ("allows", "false-elimination", "bottom"),
            ],
            work,
            [HERE / "logic.tcalc"],
        )
        if roots(fs).get("branch") != (f[2], proof):
            raise ValueError(f"open signed case {x} {y}")
        types = {(r[1], r[2]): r[3] for r in fs if r[0] == "synth"}

        def go(t, e, ctx, local):
            if isinstance(t, str):
                if t in ("leftIH", "rightIH"):
                    return "apply nd_weak. " * len(local) + "exact " + t + "."
                return (
                    "apply nd_ax. " + "right; " * local.index(t) + "left;reflexivity."
                )
            h, *xs = t
            if h == "intro":
                return "apply nd_impI. " + go(
                    xs[1], e[2], ("bind", xs[0], e[1], ctx), (xs[0], *local)
                )
            if h == "abort":
                return "apply nd_botE. " + go(xs[0], "bottom", ctx, local)
            if h == "apply":
                ft = types[ctx, xs[0]]
                return (
                    f"apply nd_impE with {formtext(ft[1])}. {{ "
                    + go(xs[0], ft, ctx, local)
                    + " } { "
                    + go(xs[1], ft[1], ctx, local)
                    + " }"
                )
            raise ValueError(h)

        # Native nd_botE and nd_weak are lemmas of this same classical system.
        arms[x, y] = go(
            p, goal, ("bind", "rightIH", b, ("bind", "leftIH", a, "empty")), ()
        )
    if set(arms) != {(x, y) for x in ("true", "false") for y in ("true", "false")}:
        raise ValueError("incomplete truth cases")
    return (
        """Definition cf_signed (x:bool) a := if x then a else Neg a.
Lemma cf_signed_step g a b x y : nd g (cf_signed x a) -> nd g (cf_signed y b) -> nd g (cf_signed (implb x y) (Imp a b)).
Proof. destruct x,y; simpl; intros leftIH rightIH.
"""
        + "\n".join(
            "{ " + arms[x, y] + " }"
            for x in ("true", "false")
            for y in ("true", "false")
        )
        + """
Qed.
Lemma cf_weaken_left v xs ys a : nd (map (signLit v) xs) a -> nd (map (signLit v) (xs++ys)) a.
Proof. rewrite map_app. intro h; eapply nd_mono; [exact h|apply incl_appl,incl_refl]. Qed.
Lemma cf_weaken_right v xs ys a : nd (map (signLit v) ys) a -> nd (map (signLit v) (xs++ys)) a.
Proof. rewrite map_app. intro h; eapply nd_mono; [exact h|apply incl_appr,incl_refl]. Qed.
"""
    )
