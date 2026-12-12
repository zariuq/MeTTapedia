from lesson import HERE, source_forms, native, roots, display
from sources import COURSE, LEAN_ROOT, AGDA, run


def check(path, work):
    fs = source_forms(path)
    _, name, goal, short = next(f for f in fs if f[0] == "prove")
    ctx = [f for f in fs if f[0] == "given"]

    def trial(witness):
        facts, steps = native(
            [*ctx, ("prove", name, goal, witness)], work, [HERE / "structural.tcalc"], True
        )
        return roots(facts), steps

    table, k = trial(short)
    g, cert = table[name]
    if g != goal or cert != (
        "induct",
        "t",
        "refl",
        "refl",
        ("cong2", "Node", "ih-left", "ih-right"),
    ):
        raise ValueError("invalid tree induction receipt")
    more, j = trial(cert)
    assert more == table
    bad = (*cert[:-1], ("cong2", "Node", "ih-left", "ih-left"))
    assert name not in trial(bad)[0]
    # The source constructor is used at the two *different* recursive fields.
    source = (COURSE / "Coq/ICL09_unification.v").read_text().split("Lemma ap_id")[0]
    for witness, ok in [(cert, True), (bad, False)]:
        a, b = [{"ih-left": "hl", "ih-right": "hr"}[h] for h in witness[-1][2:]]
        path = work / "Tree.v"
        path.write_text(
            source
            + f"\nLemma returned : forall t, ap idsub t = t.\nProof. induction t as [n|n|l hl r hr]; simpl. exact eq_refl. exact eq_refl. exact (f_equal2 Node {a} {b}). Qed.\n"
        )
        run(["rocq", "c", path], work, expect=ok, errors=("expected", "type"))
        path = work / "Tree.lean"
        path.write_text(f"""inductive T where
 | var : Nat → T
 | const : Nat → T
 | node : T → T → T
def ap (s : Nat → T) : T → T
 | .var n => s n
 | .const n => .const n
 | .node l r => .node (ap s l) (ap s r)
private theorem nodeCong {{a b c d : T}} (h : a = b) (j : c = d) : T.node a c = T.node b d := by
 cases h; cases j; rfl
theorem returned (t : T) : ap T.var t = t := by
 induction t with
 | var => rfl
 | const => rfl
 | node l r hl hr => exact nodeCong {a} {b}
""")
        run(["lean", path], LEAN_ROOT, expect=ok, errors=("expected", "type"))
        path = work / "Tree.agda"
        path.write_text(f"""{{-# OPTIONS --safe --without-K #-}}
module Tree where
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
data T : Set where
 var con : Nat → T
 node : T → T → T
ap : (Nat → T) → T → T
ap f (var n) = f n
ap f (con n) = con n
ap f (node l r) = node (ap f l) (ap f r)
cong₂ : {{a b c d : T}} → a ≡ b → c ≡ d → node a c ≡ node b d
cong₂ refl refl = refl
ret : (t : T) → ap var t ≡ t
ret (var _) = refl
ret (con _) = refl
ret (node l r) = cong₂ {("(" + "ret l" + ")") if a == "hl" else "(ret r)"} {("(" + "ret l" + ")") if b == "hl" else "(ret r)"}
""")
        run(
            [AGDA, "--no-libraries", "-i", work, path],
            work,
            expect=ok,
            errors=("expected", "!=", "type"),
        )
    u = next(f for f in fs if f[0] == "unify")
    program = [HERE / "unification.tcalc"]
    answers, _ = native([u], work, program)
    (solution,) = [t for t in answers if t[0] == "solved"]
    _, _, left, right, sub = solution
    assert left == right and sub == ("const", "1")
    failed, _ = native(
        [("unify", "bad", ("node", "$x", "$x"), ("node", ("const", "0"), ("const", "1")), "$x")],
        work,
        program,
    )
    assert not any(t[0] == "solved" for t in failed)
    original = (COURSE / "Coq/ICL09_unification.v").read_text()
    f = work / "Unify.v"
    f.write_text(
        original
        + f"""
Definition found : subst := fun n => if Nat.eqb n 0 then Const {sub[1]} else Var n.
Example returned_solution : unifies found (Node (Var 0) (Const 1)) (Node (Const 1) (Var 0)) := eq_refl.
Fail Definition wrong_solution : unifies idsub (Node (Var 0) (Const 1)) (Node (Const 1) (Var 0)) := eq_refl.
"""
    )
    run(["rocq", "c", f], work)
    return [
        f"{name}: {display(cert)}; {len(display(short))}/{len(display(cert))} chars, {k}/{j} firings"
    ]
