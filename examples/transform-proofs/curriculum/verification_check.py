from sources import COURSE, run
from lesson import HERE, source_forms, native, roots, display

PV = COURSE / "ProgramVerification/CoqPLF"


def cells(xs):
    result = "nil"
    for x in reversed(xs):
        result = ("cell", x, result)
    return result


def check(path, work):
    n = int(path.name.removeprefix("first-")[:2])
    (req,) = source_forms(path)
    _, name, goal, tactic = req
    if n == 39:
        source = "PV02_hoare.v"
        stop = "Example hoare_asgn_example"
        given = [
            ("assertion-head", "="),
            ("assertion-head", "+"),
            ("licensed", "hoare-asgn"),
            ("licensed", "consequence-pre"),
            ("decimal", "0"),
        ]
    elif n in (40, 41):
        source, stop = (
            ("PV03_types_safety.v", "Lemma bool_canonical")
            if n == 40
            else ("PV04_stlc.v", "Lemma canonical_arrow")
        )
        vs = (
            [
                ("true", "Bool", "bvalue"),
                ("false", "Bool", "bvalue"),
                ("zero", "Nat", "nvalue"),
                ("succ", "Nat", "nvalue"),
            ]
            if n == 40
            else [("lambda", "Arrow", "abs-value")]
        )
        given = [("value-signature", cells([x[0] for x in vs])), *(("value-ctor", *x) for x in vs)]
        if n == 40:
            given.append(("apart-types", "Bool", "Nat"))
    else:
        source, stop = "PV05_stlc_preservation.v", "Theorem preservation"
        given = [
            ("steps", cells(["beta", "app1", "app2"])),
            ("licensed", "substitute-typed"),
            ("typing-constructor", "app", "T-App"),
            ("typing-constructor", "abs", "T-Abs"),
            (
                "reduction",
                "beta",
                ("app", ("abs", "x", "body"), "value"),
                ("subst", "x", "value", "body"),
            ),
            ("reduction", "app1", ("app", "before", "other"), ("app", "after", "other")),
            ("reduction", "app2", ("app", "other", "before"), ("app", "other", "after")),
            ("recursive-premise", "app1", "before", "after"),
            ("recursive-premise", "app2", "before", "after"),
        ]

    def trial(input, signature):
        f, k = native([*signature, input], work, [HERE / "verification.tcalc"], True)
        return roots(f), k

    good, k = trial(req, given)
    g, p = good[name]
    assert goal == g
    spelled, j = trial((*req[:-1], p), given)
    if spelled != good:
        raise ValueError("the explicitly supplied proof disagrees with inference")

    base = (PV / source).read_text().split(stop)[0]
    if n == 39:
        pre, cmd, post = g[1:]
        _, refl, (_, q, x, a) = p
        assert q == post and cmd == ("assign", x, a) and refl == "refl"

        def assertion(t):
            if isinstance(t, str):
                return t
            h, *args = t
            if h == "get":
                return f"(st {args[0]})"
            return "(" + (" " + h + " ").join(map(assertion, args)) + ")"

        def expression(t):
            if isinstance(t, str):
                return f"(ANum {t})"
            if t[0] == "get":
                return f"(AVar {t[1]})"
            return f"(APlus {expression(t[1])} {expression(t[2])})"

        base += f"\nLemma returned : hoare (fun st => {assertion(pre)}) (CAsgn {x} {expression(a)}) (fun st => {assertion(post)}).\nProof. eapply hoare_consequence_pre; [ | apply hoare_asgn ]. intros st HP. simpl. exact HP. Qed.\n"
        bad = (*req[:2], ("triple", ("=", ("get", "1"), "3"), cmd, post), tactic)
        assert name not in trial(bad, given)[0]
        base += "Fail Definition wrong : hoare (fun st => st 1 = 3) (CAsgn 1 (APlus (AVar 0) (ANum 1))) (fun st => st 1 = 3) := returned.\n"
    elif n in (40, 41):
        tree = p[2]
        branches = []
        while tree != "end":
            how, c, tree = tree
            branches.append((how, c))
        if n == 40:
            assert branches == [
                ("keep", "true"),
                ("keep", "false"),
                ("impossible", "zero"),
                ("impossible", "succ"),
            ]
            base += "\nLemma returned : forall t, value t -> has_type t TBool -> bvalue t.\nProof. intros t [B | N] H. exact B. destruct N; inversion H. Qed.\n"
            base += "Fail Definition wrong (V : value tzero) (H : has_type tzero TNat) : bvalue tzero := returned tzero V H.\n"
        else:
            assert branches == [("keep", "lambda")]
            base += "\nLemma returned : forall t A B, value t -> has_type empty t (TArrow A B) -> exists x b, t = Abs x A b.\nProof. intros t A B V H. destruct V. inversion H; subst. eauto. Qed.\n"
            base += "Fail Definition wrong (t:tm) : value t -> exists x b, t = Abs x TBase b := returned t TBase TBase.\n"
        wrong = [
            x if x[0] != "value-ctor" or x[1] != branches[0][1] else (*x[:3], "foreign")
            for x in given
        ]
        assert name not in trial(req, wrong)[0]
    else:
        b = p[2]
        arms = []
        while b != "end":
            code, rule, b = b
            arms.append(
                {
                    "use-substitution": "match goal with H : has_type _ (Abs _ _ _) _ |- _ => inversion H; subst end. eapply subst_preserves_typing; eassumption.",
                    "rebuild-left": "eapply T_App. apply IHHstep; eassumption. eassumption.",
                    "rebuild-right": "eapply T_App. eassumption. apply IHHstep; eassumption.",
                }[code]
            )
        base += (
            "\nTheorem returned : forall t t' T, has_type empty t T -> step t t' -> has_type empty t' T.\nProof. intros t t' T HT Hstep. generalize dependent T. induction Hstep; intros S HT; inversion HT; subst.\n"
            + "\n".join("- " + arm for arm in arms)
            + "\nQed.\n"
        )
        base += "Fail Definition wrong t t' T (H : has_type empty t T) : has_type empty t' T := returned t t' T H.\n"
        assert name not in trial(req, [x for x in given if x[0] != "licensed"])[0]
    f = work / "Verification.v"
    f.write_text(base)
    run(["rocq", "c", f], work)
    return [
        f"{name}: {display(p)}; {len(display(tactic))}/{len(display(p))} proof chars, {k}/{j} firings"
    ]
