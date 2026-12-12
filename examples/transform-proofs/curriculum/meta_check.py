from lesson import HERE, display, native, roots, source_forms
from sources import COURSE, run


def unpack(t):
    xs = []
    while t != "nil":
        if t[0] != "cell":
            raise ValueError(t)
        xs.append(t[1])
        t = t[2]
    return xs


def boolterm(t):
    if t == "bottom":
        return "false"
    if isinstance(t, str):
        return t.lower()
    op, *args = t
    return (
        "("
        + {"and": "andb", "or": "orb", "implies": "implb"}[op]
        + " "
        + " ".join(map(boolterm, args))
        + ")"
    )


def predicate(t):
    return f"({boolterm(t)} = true)"


def coq(certificate, signature, work):
    cases = []
    _, _, node = certificate
    while node != "end":
        _, name, tree, node = node
        cases.append((name, tree))
    indexed = {s[1]: (unpack(s[2]), unpack(s[3]), s[4]) for s in signature if s[0] == "inference"}
    from judgment_lessons import exercise
    prefix, _ = exercise("14", None, work)
    source = [prefix, """Lemma cons_models G a v : models v G -> eval v a = true -> models v (a :: G).
Proof. intros. eapply native_extend_model; eassumption. Qed."""]
    arms = []
    patterns = []
    for name, tree in cases:
        args, ps, out = indexed[name]
        args = [p.lower() for p in args]
        effects = []
        for prem in ps:
            effects.append(
                predicate(prem[1])
                if prem[0] != "under"
                else f"({predicate(prem[1])} -> {predicate(prem[2])})"
            )

        def close(tree):
            if tree == "leaf":
                return "simpl in *; intuition discriminate"
            _, v, left, right = tree
            return f"destruct {v.lower()}; [ {close(right)} | {close(left)} ]"

        source.append(
            f"Lemma bridge_{name} ({' '.join(args)}:bool) : "
            + " -> ".join(effects + [predicate(out)])
            + ".\nProof. "
            + close(tree)
            + ". Qed."
        )
        bind = []
        applications = []
        for i, p in enumerate(ps):
            if p[0] == "member":
                bind.append(f"H{i}")
                applications.append(f"(Hm _ H{i})")
            elif p[0] == "same":
                bind.extend([f"D{i}", f"IH{i}"])
                applications.append(f"(IH{i} v Hm)")
            else:
                bind.extend([f"D{i}", f"IH{i}"])
                applications.append(f"(fun e => IH{i} v (cons_models _ _ _ Hm e))")
        patterns.append(" ".join(["G", *args, *bind]))
        arms.append(
            f"- exact (bridge_{name} "
            + " ".join([*(f"(eval v {v})" for v in args), *applications])
            + ")."
        )
    source.append(
        "Theorem returned : forall G a, nd G a -> forall v, models v G -> eval v a = true.\n"
        "Proof. intros G a D; induction D as ["
        + " | ".join(patterns)
        + "]; intros v Hm.\n"
        + "\n".join(arms)
        + "\nQed."
    )
    p = work / "Sound.v"
    p.write_text("\n".join(source))
    run(["rocq", "c", p], work)


def check(path, work):
    forms = source_forms(path)
    sig = source_forms(HERE / "nd-signature.tcalc")
    libs = [HERE / "valuations.tcalc", HERE / "metatheory.tcalc"]
    facts, _ = native([*forms, *sig], work, libs)
    _, proof = roots(facts)["sound"]
    _, _, goal, _ = forms[0]
    written, _ = native([("prove", "sound", goal, proof), *sig], work, libs)
    if roots(written) != roots(facts):
        raise ValueError("written induction differs")
    altered = [(*e[:-1], "P") if e[0:2] == ("inference", "orI2") else e for e in sig]
    bad, _ = native([*forms, *altered], work, libs)
    assert "sound" not in roots(bad) and any(
        x[:2] == ("countermodel", ("case", "sound", "orI2")) for x in bad
    )
    coq(proof, sig, work)
    return [
        f"soundness for the ten constructors, {len(display(forms[0][3]))}/{len(display(proof))} proof characters; invalid disjunction rule has a countermodel"
    ]
