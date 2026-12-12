"""Reify the checked witness or constructor tree in the three DTT source systems."""

from lesson import HERE, display, native, roots, source_forms
from sources import COURSE, LEAN_ROOT, AGDA, run


def readback(work, goal, certificate, ok):
    les = {"agda": "DataReturn.agda", "lean": "Return.lean", "rocq": "Return.v"}
    for lang, filename in les.items():
        p = work / filename
        if goal[0] == "sigma":
            _, binder, sort, (_, expr, dest) = goal
            if sort != "Nat" or expr != ("+", binder, binder) or not dest.isdecimal():
                raise ValueError(goal)
            tag, w, how = certificate
            if tag != "witness" or how != "refl" or not w.isdecimal():
                raise ValueError(certificate)
            text = {
                "rocq": f"Definition ret : {{n : nat | n + n = {dest}}} := exist _ {w} eq_refl.",
                "lean": f"def ret : {{n : Nat // n + n = {dest}}} := ⟨{w}, rfl⟩",
                "agda": f"""{{-# OPTIONS --safe --without-K #-}}
module DataReturn where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
ret : Σ Nat (λ n → n + n ≡ {dest})
ret = {w} , refl""",
            }[lang]
        else:
            assert goal[0] == "even"

            def term(p):
                if p == "ev0":
                    return {"lean": "Even.base", "rocq": "ev0", "agda": "ev0"}[lang]
                if p[0] != "evSS":
                    raise ValueError("unexpected evidence")
                return (
                    "("
                    + {"lean": "Even.next", "rocq": "evSS _", "agda": "evSS"}[lang]
                    + " "
                    + term(p[1])
                    + ")"
                )

            n = goal[1]
            ret = term(certificate)
            # Rocq is checked using the actual indexed definition from the lesson.
            coq = (COURSE / "Coq/ICL07_inductive_predicates.v").read_text().split("Lemma even_4")[0]
            text = {
                "rocq": coq + f"\nDefinition ret : even {n} := {ret}.",
                "lean": f"inductive Even : Nat → Prop where\n | base : Even 0\n | next {{n}} : Even n → Even (n+2)\ntheorem ret : Even {n} := {ret}",
                "agda": f"""{{-# OPTIONS --safe --without-K #-}}
module DataReturn where
open import Agda.Builtin.Nat
data Even : Nat → Set where
 ev0 : Even 0
 evSS : {{n : Nat}} → Even n → Even (suc (suc n))
ret : Even {n}
ret = {ret}""",
            }[lang]
        p.write_text(text + "\n")
        cmd = {
            "lean": ["lean"],
            "rocq": ["rocq", "c"],
            "agda": [AGDA, "--no-libraries", "-i", work],
        }[lang]
        run(
            [*cmd, p],
            LEAN_ROOT if lang == "lean" else work,
            expect=ok,
            errors=("expected", "type", "!="),
        )


def check(path, work):
    (f,) = source_forms(path)
    _, name, goal, proof = f

    def verify(g, p):
        facts, k = native([("prove", name, g, p)], work, [HERE / "structural.tcalc"], True)
        return roots(facts), k

    good, k = verify(goal, proof)
    g, cert = good[name]
    if g != goal:
        raise ValueError(g)
    written, other = verify(goal, cert)
    if written != good:
        raise ValueError("expanded and inferred witnesses differ")
    bad = ("even", "5") if g[0] == "even" else ("sigma", g[1], g[2], ("=", g[3][1], "5"))
    if name in verify(bad, proof)[0]:
        raise ValueError("incorrectly indexed evidence accepted")
    readback(work, goal, cert, True)
    readback(work, bad, cert, False)
    return [
        f"{name}: {display(cert)}; author {len(display(proof))}/{len(display(cert))} chars, {k}/{other} firings"
    ]


def elimination_restriction(fs, work):
    data = [t for t in fs if t[0] in ("input", "pick")]
    _, _, _, _, left, right = data[-1]
    signature = [("allows", "sumbool", "eliminate-to-data"), ("decimal", "0")]
    libs = [HERE / "structural.tcalc", HERE / "features.tcalc"]
    facts, _ = native([*data, *signature], work, libs)
    _, proof = roots(facts)["side"]
    assert proof == ("case-sumbool", "h", left, right)
    changed = [("input", "h", ("or", "P", "Q")), data[-1]]
    assert "side" not in roots(native([*changed, *signature], work, libs)[0])
    path = work / "Restriction.v"
    path.write_text(f"""Definition ret (P Q : Prop) (h : {{P}}+{{Q}}) : nat :=
 match h with left _ => {left} | right _ => {right} end.
Fail Definition bad (P Q:Prop) (h:P \\/ Q) : nat :=
 match h with or_introl _ => {left} | or_intror _ => {right} end.
""")
    run(["rocq", "c", path], work)
