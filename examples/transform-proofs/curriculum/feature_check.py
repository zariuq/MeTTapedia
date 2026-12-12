"""Small theory- and elaborator-specific lessons, with qualified library readback."""

from lesson import HERE, native, roots, source_forms, display
from sources import COURSE, LEAN_ROOT, AGDA, run
from structural_source import term


def lean(work, n, text, ok, library=""):
    p = work / "Feature.lean"
    source = (COURSE / "Lean" / library).read_text() + "\n" if library else ""
    p.write_text(source + text + "\n")
    run(["lean", p], LEAN_ROOT, expect=ok, errors=("expected", "type", "failed", "error"))


def readback_recursion(work, value):
    for rhs, ok in [(value, True), (("s", "m"), False)]:
        lean(
            work,
            17,
            f"example (m:Nat) : L07.addRec m 0 = {term(rhs, 'lean', {'m'})} := rfl",
            ok,
            "07_universes_recursors.lean",
        )
        p = work / "Rec.v"
        p.write_text(
            f"Definition ret (m:nat) : nat_rec (fun _ => nat) m (fun _ r => S r) 0 = {term(rhs, 'rocq', {'m'})} := eq_refl."
        )
        run(["rocq", "c", p], work, expect=ok, errors=("expected", "type"))


def readback_option(work, cases):
    lean_proofs = {"refl": "rfl"}
    rocq_proofs = {"refl": "reflexivity"}
    none, some = cases
    for rhs, ok in [("m", True), ("none", False)]:
        lean(
            work,
            19,
            f"example {{A : Type}} (m : Option A) : (m >>= pure) = {rhs} := by\n"
            f"  cases m with\n  | none => {lean_proofs[none]}\n  | some x => {lean_proofs[some]}",
            ok,
        )
        f = work / "Opt.v"
        val = "None" if rhs == "none" else "m"
        f.write_text(
            "Definition bind {A B : Type} (m:option A) (f:A->option B) := "
            "match m with None => None | Some x => f x end.\n"
            f"Lemma ret (A:Type)(m:option A): bind m (@Some A) = {val}.\n"
            f"Proof. destruct m as [x |].\n- {rocq_proofs[some]}.\n- {rocq_proofs[none]}.\nQed.\n"
        )
        run(["rocq", "c", f], work, expect=ok, errors=("unify", "expected", "type"))


def readback_focus(work, cert):
    for rhs, ok in [("b", True), ("a", False)]:
        lean(
            work,
            21,
            f"example (a b:Nat)(h:a=b) : a+1 = {rhs}+1 := congrArg Nat.succ {cert[2]}",
            ok,
        )
        p = work / "Focus.v"
        p.write_text(f"Definition ret (a b:nat)(h:a=b) : S a = S {rhs} := f_equal S {cert[2]}.")
        run(["rocq", "c", p], work, expect=ok, errors=("expected", "type"))


def check(path, work):
    n = int(path.name[:2])
    forms = source_forms(path)
    rulelibs = [HERE / "structural.tcalc", HERE / "features.tcalc"]
    if n == 26:
        return binders(forms, work)
    if n == 24:
        return profile(forms, work)
    (req,) = [f for f in forms if f[0] in ("prove", "form")]
    assumptions = [f for f in forms if f[0] not in ("prove", "form")]
    named = req[1]
    authority = {
        18: [
            ("instance", "CommutativeOp", "Nat", "nat-add"),
            ("field", "nat-add", "comm", "Nat.add_comm"),
        ],
        23: [("allows", "Quot.sound")],
        25: [("proposition", "True")],
    }.get(n, [])

    def trial(f, ctx=assumptions, grants=authority):
        f, k = native([*ctx, *grants, f], work, rulelibs, True)
        return roots(f), k

    good, k = trial(req)
    goal, cert = good[named]
    g = req[2]
    if n != 25 and goal != g:
        raise ValueError("foreign goal")
    for grant in authority:
        assert named not in trial(req, grants=[x for x in authority if x != grant])[0]
    detail = ""
    if n == 17:
        assert cert == ("compute", ("rigid", "ambient", "m"))
        assert trial(("prove", named, goal, "compute"))[0] == good
        bad = ("=", g[1], ("s", "m"))
        assert named not in trial(("prove", named, bad, req[3]))[0]
        readback_recursion(work, g[2])
    elif n == 18:
        assert cert[0:3] == ("project", "nat-add", "Nat.add_comm")
        a, b = cert[3:]
        yes = f"L08.CommutativeOp.comm {a} {b}"
        lean(
            work,
            n,
            f"example (a b:Nat) : L08.CommutativeOp.op a b = L08.CommutativeOp.op b a := {yes}",
            True,
            "08_typeclasses.lean",
        )
        lean(
            work,
            n,
            f"example (a b:Nat) : L08.CommutativeOp.op a b = L08.CommutativeOp.op a a := {yes}",
            False,
            "08_typeclasses.lean",
        )
        wrong = ("=", g[1], ("op", "a", "a"))
        assert named not in trial(("prove", named, wrong, req[3]))[0]
        assert trial(("prove", named, goal, cert))[0] == good
        detail = "; implicit and explicit dictionary projections agree"
    elif n == 19:
        if cert != ("option-cases", "m", "refl", "refl"):
            raise ValueError(cert)
        wrong = ("=", g[1], "none")
        assert named not in trial(("prove", named, wrong, req[3]))[0]
        readback_option(work, cert[2:])
    elif n == 21:
        if cert != ("cong", "s", "h"):
            raise ValueError(cert)
        assert trial(("prove", named, g, cert))[0] == good
        wrong = ("=", g[1], g[1])
        assert named not in trial(("prove", named, wrong, req[3]))[0]
        readback_focus(work, cert)
    elif n == 22:
        _, (macro, arg), result = g
        if cert != ("expanded", ("+", arg, arg), "refl"):
            raise ValueError(cert)
        wrong = str(int(result) + 1)
        assert named not in trial(("prove", named, ("=", g[1], wrong), "expand"))[0]
        assert named not in trial(req, ctx=[])[0]
        for value, ok in [(result, True), (wrong, False)]:
            lean(
                work,
                n,
                f"example : ({macro} {arg}) = {value} := rfl",
                ok,
                "12_metaprogramming.lean",
            )
    elif n == 23:
        assert cert == ("Quot.sound", "even", "refl")
        wrong = ("=", g[1], ("class", "parity", "1"))
        assert named not in trial(("prove", named, wrong, req[3]))[0]
        for right, ok in [(g[2][-1], True), ("1", False)]:
            lean(
                work,
                n,
                f"example : Quot.mk L13.sameParity {g[1][-1]} = Quot.mk L13.sameParity {right} := Quot.sound rfl",
                ok,
                "13_quotients.lean",
            )
    elif n == 25:
        assert cert == ("imax", "u", "zero")
        assert named not in trial(req, ctx=[q for q in assumptions if q[0] != "allows"])[0]
        altered = (*req[:-1], "Type")
        assert named not in trial(altered)[0]
        lean(work, n, "universe u\ndef ret (A : Type u) : Prop := ∀ _ : A, True", True)
        lean(work, n, "universe u\ndef ret (A : Type u) : Prop := ∀ _ : A, Nat", False)
        p = work / "Impred.v"
        p.write_text(
            "Universe u. Definition ret (A:Type@{u}) : Prop := forall _:A, True.\nFail Definition bad (A:Type@{u}) : Prop := forall _:A, nat."
        )
        run(["rocq", "c", p], work)
    else:
        raise ValueError(n)
    return [f"{named}: {display(cert)}, {k} firings{detail}"]


def profile(fs, work):
    rules = HERE.parent / "theory-computation/profile-rules.tcalc"

    def trial(forms):
        tags, steps = native(forms, work, [rules], True)
        return [t for t in tags if t[0] == "checked"], steps

    passed, k = trial(fs)
    signatures = {t[1:6] for t in passed}
    assert signatures == {
        ("lean-prop", "exercise", "irrelevance", ("=", "p", "q"), ("refl", "p")),
        ("agda", "loop", "loop-case", ("fiber", "F", "x", "p"), ("case-refl", "p", "base")),
    }
    for law in [t for t in fs if t[0] == "allows"]:
        remaining, _ = trial([t for t in fs if t != law])
        assert {t[1:6] for t in remaining} == {q for q in signatures if q[0] != law[1]}
    import shutil

    src = HERE.parent / "theory-computation/source"
    for filename in ("KBase.agda", "KCases.agda"):
        shutil.copyfile(src / filename, work / filename)
    run([AGDA, "--no-libraries", "-i", work, work / "KCases.agda"], work)
    run(
        [AGDA, "--no-libraries", "--without-K", "-i", work, work / "KCases.agda"],
        work,
        expect=False,
        errors=("Cannot eliminate reflexive equation",),
    )
    lean(
        work,
        24,
        "example (P:Prop)(p q:P) : p=q := Eq.refl p",
        True,
        "14_proof_irrelevance_eta.lean",
    )
    p = work / "Irrel.v"
    p.write_text("Definition ret (P:Prop)(p q:P) : p=q := @eq_refl P p.")
    run(["rocq", "c", p], work, expect=False, errors=("expected", "has type"))
    return [
        f"proof irrelevance and fixed-index K: {k} firings; removing either declaration loses precisely its own proof"
    ]


def binders(fs, work):
    root = HERE.parent / "binders"
    lessons = root / "lessons"
    lines = []
    for _, style, lesson, expected in fs:
        libs = [lessons / "nameless.tcalc"]
        head = "proved"
        if style == "names":
            libs.extend(
                [HERE / "logic.tcalc", lessons / "quantifiers.tcalc", lessons / "names.tcalc"]
            )
            head = "shown"
        data = source_forms(lessons / (lesson + ".tcalc"))
        from binder_admission import admit
        admit(data,work,libs)
        f, k = native(data, work, libs, True)
        requests = {t[1] for t in data if t[0] in ("prove", "claim")}
        got = {t[1] for t in f if t[0] == head}
        if not requests or got != (requests if expected == "accept" else set()):
            raise ValueError(f"{lesson}: got {got} for {requests}")
        lines.append(f"{lesson}: {len(got)}/{len(requests)} named roots")
    return lines
