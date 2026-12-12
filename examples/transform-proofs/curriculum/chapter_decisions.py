from itertools import product
from judgment_check import chain
from lesson import HERE, native, source_forms


def finite(goal, keys, work):
    b = lambda x: "true" if x else "false"
    theory = [("fd-constant", b(x), b(x)) for x in (False, True)]
    for x in (False, True):
        theory.extend(
            [
                ("fd-unary", "not", b(x), b(not x)),
                ("fd-unary", "negb", b(x), b(not x)),
                ("fd-unary", "is-true", b(x), b(x)),
            ]
        )
    for x, y in product((False, True), repeat=2):
        for op, z in (
            ("=", x == y),
            ("eqb", x == y),
            ("iff", x == y),
            ("implies", not x or y),
            ("and", x and y),
            ("or", x or y),
        ):
            theory.append(("fd-binary", op, b(x), b(y), b(z)))
    facts, _ = native(
        [
            *theory,
            ("fd-state", "root", chain(keys), "nil"),
            ("fd-goal", goal),
            ("fd-result", "data" if goal[0] == "decision" else "prop"),
            *(("fd-variable", x) for x in keys),
        ],
        work,
        [HERE / "finite-decisions.tcalc"],
    )
    return [f[2] for f in facts if f[:2] == ("fd-proof", "root")]


def finite_readback(ch, form, work):
    _, name, keys, goal, method = form
    if method != "cases":
        raise ValueError(method)
    (witness,) = finite(goal, keys, work)

    def term(t):
        if isinstance(t, str):
            return t
        op, *xs = t
        vs = list(map(term, xs))
        if op == "decision":
            return "{" + vs[0] + "} + {" + vs[1] + "}"
        if op in ("=", "iff"):
            return "(" + vs[0] + (" = " if op == "=" else " <-> ") + vs[1] + ")"
        if op == "not":
            return "(~ " + vs[0] + ")"
        return (
            "("
            + {"is-true": "is_true", "eqb": "eqb", "negb": "negb"}.get(op, op)
            + " "
            + " ".join(vs)
            + ")"
        )

    def body(t):
        if isinstance(t, str):
            choose = {"left": "left. ", "right": "right. ", "holds": ""}[t]
            return (
                choose + "unfold is_true in *; simpl in *; intuition congruence."
                if "Definition is_true " in ch.source
                else choose + "simpl in *; intuition congruence."
            )
        _, k, low, high = t
        return f"destruct {k}. {{ {body(high)} }} {{ {body(low)} }}"

    ch.add(
        name,
        "forall " + " ".join(keys) + " : bool, " + term(goal),
        "intros " + " ".join(keys) + ". " + body(witness),
    )


def structural_decider(ch, form, work):
    _, name, sort = form
    from equational_chapter import Algebra

    algebra = Algebra(source_forms(HERE / "chapters/elementary-equations.tcalc"))
    cs = algebra.data[sort]
    facts, _ = native(
        [
            ("decide-family", sort, chain([c for c, _ in cs])),
            *(("constructor-shape", sort, c, chain(xs)) for c, xs in cs),
        ],
        work,
        [HERE / "structural-decision.tcalc"],
    )
    (p,) = (r[2] for r in facts if r[:2] == ("decider", sort))

    def seq(xs):
        while xs != "end":
            _, h, xs = xs
            yield h

    arms = []
    for row in seq(p):
        for case in seq(row):
            if case == "equal":
                s = "left; reflexivity."
            elif case == "unequal":
                s = "right; discriminate."
            elif case == ("compare-child", "congruence", "injectivity"):
                s = "destruct (ih m) as [e|ne]. left; now f_equal. right; intro e; apply ne; now injection e."
            else:
                raise ValueError(case)
            arms.append("{ " + s + " }")
    ch.add(
        name,
        "forall n m : nat, {n = m} + {n <> m}",
        "induction n as [| n ih]; intros [| m]. " + " ".join(arms),
    )
    ch.compare_decisions(
        name,
        """Lemma decision_nat_agrees n m :
      (if nat_eq_dec n m then true else false) = (if reference_nat_eq_dec n m then true else false).
    Proof. destruct (nat_eq_dec n m), (reference_nat_eq_dec n m); congruence. Qed.""",
    )


def combine(ch, f, work):
    from logical_chapter import coq

    _, name, keys, (_, yes, no), plan = f
    inputs = [("decision-input", "d" + k, k, ("implies", k, "bottom")) for k in keys]

    def trial(proof):
        fs, _ = native(
            [*inputs, ("decide-by", name, yes, no, proof)],
            work,
            [HERE / "logic.tcalc", HERE / "informative-cases.tcalc"],
        )
        return ("decision-proof", name, proof) in fs

    if not trial(plan):
        raise ValueError("the decision branches did not check")
    if trial(("right", ("intro", "h", "h"))):
        raise ValueError("an unsupported refutation checked")

    def render(t):
        op, *xs = t
        if op == "cases":
            d, h, left, k, right = xs
            return f"(match {d} with left {h} => {render(left)} | right {k} => {render(right)} end)"
        return f"({op} _ {coq(xs[0])})"

    stmt = "forall P Q : Prop, {P}+{~P} -> {Q}+{~Q} -> {P /\\ Q}+{~(P /\\ Q)}"
    ch.add(
        name,
        stmt,
        "intros P Q dP dQ. exact " + render(plan) + ".",
        "exact (native_sumbool_and A B da db).",
    )
    ch.compare_decisions(
        name,
        r"""Lemma decision_and_agrees A B (a:{A}+{~A}) (b:{B}+{~B}) :
      (if sumbool_and a b then true else false) = (if reference_sumbool_and a b then true else false).
    Proof. destruct a,b; reflexivity. Qed.
    Lemma decision_and_short_circuits A B (na:~A) (b:{B}+{~B}) :
      (if sumbool_and (right na) b then true else false) = false.
    Proof. reflexivity. Qed.""",
    )


def pointwise_readback(ch, form, work):
    from hotg_chapter import Derivation, arrow, bind, expression, named
    from logical_chapter import RULES
    from hotg_objects import code, signature

    _, name, params, goal, proof = form
    symbols = {
        "same-function": arrow(arrow("nat", "bit"), arrow("nat", "bit"), "prop"),
        "same-bit": arrow("bit", "bit", "prop"),
        "neg": arrow("bit", "bit"),
        "absurdity": "prop",
    }
    schemas = {
        "at-point": expression(
            (
                "all",
                (("a", arrow("nat", "bit")), ("b", arrow("nat", "bit")), ("i", "nat")),
                ("=>", ("same-function", "a", "b"), ("same-bit", ("a", "i"), ("b", "i"))),
            )
        ),
        "no-fixed": expression(
            ("all", (("b", "bit"),), ("=>", ("same-bit", "b", ("neg", "b")), "absurdity"))
        ),
    }
    theorem = bind("all", params, expression(goal))

    class AtPoint(Derivation):
        def synth(self, p, objects, hyps):
            if isinstance(p, tuple) and p[0] == "at":
                _, i, e = p
                t, _, _ = super().synth(e, objects, hyps)
                if t[0] != "app" or t[1][:2] != ("app", "same-function"):
                    raise ValueError("pointwise congruence requires an equality of functions")

                # The two endpoints are hypotheses' terms in core syntax.
                def surface(term):
                    if isinstance(term, str):
                        return term
                    if term[0] == "app":
                        return (surface(term[1]), surface(term[2]))
                    if term[0] == "fn":
                        return ("fn", ((term[1], term[2]),), surface(term[3]))
                    raise ValueError(term)

                p = ("call", "at-point", surface(t[1][2]), surface(t[2]), i, e)
            return super().synth(p, objects, hyps)

    d = AtPoint(schemas)
    term, _ = d.check(("intro", tuple(v for v, _ in params), proof), theorem, symbols, {})
    (nofix,) = finite(("not", ("=", "b", ("negb", "b"))), ["b"], work)
    if nofix != ("split", "b", "holds", "holds"):
        raise ValueError("fixed-point countercase")
    facts = [
        *(("constant", k) for k in symbols),
        *(("source-grant", k, named(v)) for k, v in schemas.items()),
    ]
    typed = [("at", "end", code(t), "prop") for t in (theorem, *schemas.values())]
    facts.extend(
        [
            *signature(symbols),
            ("object-sort", "bit"),
            ("object-sort", "nat"),
            ("sort-obligations", name, chain([*typed, *d.obligations])),
        ]
    )
    from binder_admission import admit

    admit(
        [("claim", name, named(theorem), term)],
        work,
        [*RULES, HERE / "hotg-conversion.tcalc", HERE / "object-types.tcalc"],
        reserved=(*symbols, *schemas),
    )
    fs, _ = native(
        [*facts, ("claim", name, named(theorem), term)],
        work,
        [*RULES, HERE / "hotg-conversion.tcalc", HERE / "object-types.tcalc"],
    )
    if ("shown", name, named(theorem)) not in fs or not any(
        f[:2] == ("sorted-proof", name) for f in fs
    ):
        raise ValueError("no scoped separation proof")

    def coq(t):
        if isinstance(t, str):
            return {
                "bit": "bool",
                "prop": "Prop",
                "absurdity": "False",
                "neg": "negb",
                "same-function": "(@eq (nat->bool))",
                "same-bit": "(@eq bool)",
            }.get(t, t)
        op, *xs = t
        if op in ("some", "all"):
            v, s, b = xs
            return f"({'exists' if op == 'some' else 'forall'} {v}:{coq(s)}, {coq(b)})"
        if op in ("to", "implies"):
            return f"({coq(xs[0])} -> {coq(xs[1])})"
        if op in ("intro", "fn"):
            return f"(fun {xs[0]} => {coq(xs[1])})"
        if op == "cite":
            return {"at-point": "equal_at_point", "no-fixed": "negb_has_no_fixed_point"}[xs[0]]
        if op in ("apply", "app", "witness"):
            return "(" + ("ex_intro _ " if op == "witness" else "") + " ".join(map(coq, xs)) + ")"
        raise ValueError(t)

    ch.helpers += """Definition equal_at_point (a b:nat->bool) (i:nat) (H:a=b) := f_equal (fun g => g i) H.
Lemma negb_has_no_fixed_point (b:bool) : b = negb b -> False.
Proof. destruct b; discriminate. Qed.
"""

    def read(t):
        if isinstance(t, tuple) and t[0] == "intro":
            return "intro " + t[1] + ". " + read(t[2])
        if isinstance(t, tuple) and t[0] == "witness":
            return "exists " + coq(t[1]) + ". " + read(t[2])
        return "exact " + coq(t) + "."

    ch.add(name, coq(theorem), read(term))
