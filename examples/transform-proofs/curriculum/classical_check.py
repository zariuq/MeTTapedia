from lesson import HERE, display, native, roots, source_forms
from sources import COURSE, run


def check(path, work):
    (f,) = [t for t in source_forms(path) if t[0] == "prove"]
    _, id, g, p = f
    comp = id == "complete"
    licenses = (
        ("kalmar", "nd-mono", "nodup-In", "NoDup-nodup", "remove-atoms")
        if comp
        else ("allAssign-complete", "eval-ext", "forallb-forall")
    )

    def trial(goal, pf, ls):
        f, k = native(
            [("prove", id, goal, pf), *(("licensed", s) for s in ls)],
            work,
            [HERE / "classical.tcalc"],
            True,
        )
        return roots(f), k

    good, k = trial(g, p, licenses)
    target, recipe = good[id]
    assert target == g
    for omit in licenses:
        if id in trial(g, p, [s for s in licenses if s != omit])[0]:
            raise ValueError(f"ignored {omit}")
    if comp:
        other = ("eliminate-atoms", ("kalmar", "A"))
        assert trial(g, other, licenses)[0] == good
        wrong = ("from", ("valid", "B"), g[2])
        assert id not in trial(wrong, p, licenses)[0]
        if recipe != (
            "remove-atoms",
            ("dedup", ("vars", "A")),
            ("forall", ("fresh", id), ("weaken", ("use-validity", ("kalmar", "A", ("fresh", id))))),
        ):
            raise ValueError(f"unexpected composition {recipe}")
        s = (COURSE / "Coq/ICL14_nd_completeness.v").read_text().split("Theorem nd_complete")[0]
        from judgment_lessons import exercise
        prefix, _ = exercise("15", None, work)
        s = prefix + "\n" + s[s.index("Lemma nd_cases"):]
        s += """
Lemma incl_lits_dedup (v:nat->bool) L : incl (map (signLit v) L) (map (signLit v) (nodup Nat.eq_dec L)).
Proof. intros x Hx. apply in_map_iff in Hx. destruct Hx as [m [H M]].
 apply in_map_iff. exists m. split. exact H. apply nodup_In. exact M. Qed.
Theorem returned : forall a, (forall v, eval v a = true) -> nd [] a.
Proof.
 intros a positive. apply (remove_atoms (nodup Nat.eq_dec (vars a)) a (NoDup_nodup _ _)).
 intro v. refine (nd_mono _ _ _ _ (incl_lits_dedup v (vars a))).
 pose proof (kalmar a v) as d. unfold signF in d. rewrite (positive v) in d. exact d.
Qed.
Fail Definition wrong (a b:form) (h:forall v, eval v b=true) : nd [] a := returned a h.
"""
    else:
        if recipe != (
            "iff",
            ("allAssign-complete", "eval-ext", "forallb-forall"),
            "forallb-forall",
        ):
            raise ValueError(recipe)
        if id in trial(g, ("cover", ("vars", "unrelated")), licenses)[0]:
            raise ValueError("coverage of wrong variables")
        s = (
            (COURSE / "Coq/ICL15_tableau_decision.v")
            .read_text()
            .split("Theorem decide_valid_correct")[0]
        )
        s += """
Theorem returned : forall a, decide_valid a = true <-> (forall v, eval v a = true).
Proof.
 intro a. unfold decide_valid. rewrite forallb_forall. split.
 - intros h v. destruct (allAssign_complete (vars a) (fun _ => false) v) as [w [mem agree]].
   rewrite (eval_ext a v w). exact (h w mem). intros n hn. symmetry. exact (agree n hn).
 - intros h w mem. exact (h w).
Qed.
Fail Definition wrong (a:form) (h:decide_valid a=false) : forall v, eval v a=true := (proj1 (returned a)) h.
"""
    file = work / "Composition.v"
    file.write_text(s)
    run(["rocq", "c", file], work)
    return [
        f"{id}: {display(recipe)}; {len(display(p))} proof chars, {k} firings; every listed lemma dependency exercised"
    ]
