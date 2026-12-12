"""Translate a checked proof expression with its native synthesis evidence."""

from lesson import HERE, display, native, roots, source_forms
from sources import AGDA, COURSE, DK, MEG, LEAN_ROOT, run, holmake

AGDA_PRE = """{-# OPTIONS --safe --without-K #-}
module LogicReturn where
record Pair (A B : Set) : Set where
 constructor pair
 field fst : A
       snd : B
open Pair
data Either (A B : Set) : Set where
 inl : A → Either A B
 inr : B → Either A B
split : {A B C : Set} → Either A B → (A → C) → (B → C) → C
split (inl a) f g = f a
split (inr b) f g = g b
"""
DK_PRE = """o : Type.
def prf : o -> Type.
imp : o -> o -> o. and : o -> o -> o. or : o -> o -> o.
[P,Q] prf (imp P Q) --> prf P -> prf Q.
[P,Q] prf (and P Q) --> R:o -> (prf P -> prf Q -> prf R) -> prf R.
[P,Q] prf (or P Q) --> R:o -> (prf P -> prf R) -> (prf Q -> prf R) -> prf R.
"""


def formula(t, lang):
    if isinstance(t, str):
        return f"(v{t}:bool)" if lang == "hol" else "v" + t
    op, a, b = t
    x, y = formula(a, lang), formula(b, lang)
    sym = {
        "implies": {"hol": "==>", "lean": "→", "rocq": "->", "agda": "→", "mg": "->"},
        "and": {"hol": "/\\", "lean": "∧", "rocq": "/\\", "agda": "Pair", "mg": "/\\"},
        "or": {"hol": "\\/", "lean": "∨", "rocq": "\\/", "agda": "Either", "mg": "\\/"},
    }
    if lang == "dk":
        return f"({'imp' if op == 'implies' else op} {x} {y})"
    s = sym[op][lang]
    if lang == "agda" and op in ("and", "or"):
        return f"({s} {x} {y})"
    return f"({x} {s} {y})"


def code(term, goal, gamma, lang, infer):
    def F(t):
        return formula(t, lang)

    def sub(p, g, ctx=gamma):
        return code(p, g, ctx, lang, infer)

    def bind(v, t):
        return ("bind", v, t, gamma)

    def hyp(v):
        e = gamma
        while e != "empty":
            _, h, a, e = e
            if h == v:
                return a
        raise ValueError(f"{v} outside proof scope")

    def lam(h, t, body):
        if lang == "hol":
            return f"(DISCH “{F(t)}” {body})"
        if lang == "dk":
            return f"(u{h}:prf {F(t)} => {body})"
        if lang == "agda":
            return f"(λ u{h} → {body})"
        return f"(fun u{h} => {body})"

    if isinstance(term, str):
        if lang == "hol":
            return f"(ASSUME “{F(hyp(term))}”)"
        return "u" + term
    match term:
        case ("use", v):
            return sub(v, goal)
        case ("intro", h, p):
            _, a, b = goal
            return lam(h, a, sub(p, b, bind(h, a)))
        case ("apply", f, x):
            _, a, _ = infer[gamma, f]
            fn, u = sub(f, infer[gamma, f]), sub(x, a)
            return f"(MP {fn} {u})" if lang == "hol" else f"({fn} {u})"
        case ("pair", p, q):
            _, a, b = goal
            x, y = sub(p, a), sub(q, b)
            if lang == "dk":
                return f"(r:o => k:(prf {F(a)} -> prf {F(b)} -> prf r) => k {x} {y})"
            fn = {
                "lean": "And.intro",
                "agda": "pair",
                "rocq": "conj",
                "hol": "CONJ",
                "mg": f"andI {F(a)} {F(b)}",
            }[lang]
            return f"({fn} {x} {y})"
        case (("fst" | "snd") as op, p):
            t = infer[gamma, p]
            _, a, b = t
            v = sub(p, t)
            if lang == "dk":
                return f"({v} {F(goal)} (x:prf {F(a)} => y:prf {F(b)} => {'x' if op == 'fst' else 'y'}))"
            fn = {
                "lean": ("And.left", "And.right"),
                "agda": ("fst", "snd"),
                "rocq": ("proj1", "proj2"),
                "hol": ("CONJUNCT1", "CONJUNCT2"),
                "mg": (f"andEL {F(a)} {F(b)}", f"andER {F(a)} {F(b)}"),
            }[lang][op == "snd"]
            return f"({fn} {v})"
        case (("inl" | "inr") as op, p):
            _, a, b = goal
            side = op == "inr"
            v = sub(p, b if side else a)
            if lang == "dk":
                return f"(r:o => f:(prf {F(a)} -> prf r) => g:(prf {F(b)} -> prf r) => {'g' if side else 'f'} {v})"
            if lang == "hol":
                return f"(DISJ2 “{F(a)}” {v})" if side else f"(DISJ1 {v} “{F(b)}”)"
            fn = {
                "lean": ("Or.inl", "Or.inr"),
                "agda": ("inl", "inr"),
                "rocq": (f"or_introl (B:={F(b)})", f"or_intror (A:={F(a)})"),
                "mg": (f"orIL {F(a)} {F(b)}", f"orIR {F(a)} {F(b)}"),
            }[lang][side]
            return f"({fn} {v})"
        case ("either", p, h, l, k, r):
            t = infer[gamma, p]
            _, a, b = t
            v = sub(p, t)
            left, right = sub(l, goal, bind(h, a)), sub(r, goal, bind(k, b))
            if lang == "hol":
                return f"(DISJ_CASES {v} {left} {right})"
            f, g = lam(h, a, left), lam(k, b, right)
            if lang in ("mg", "dk"):
                return f"({v} {F(goal)} {f} {g})"
            if lang == "rocq":
                return f"(or_ind {f} {g} {v})"
            return f"({'Or.elim' if lang == 'lean' else 'split'} {v} {f} {g})"
    raise ValueError(f"unrecognized proof object {term!r}")


def readback(work, props, goal, proof, wrong, facts):
    infer = {(f[1], f[2]): f[3] for f in facts if f[0] == "synth"}
    for index, (target, ok) in enumerate([(goal, True), (wrong, False)]):
        folder = work / f"logic{index}"
        folder.mkdir()
        for lang, name in [
            ("lean", "Proof.lean"),
            ("rocq", "Proof.v"),
            ("agda", "LogicReturn.agda"),
            ("mg", "proof.mg"),
            ("dk", "proof.dk"),
            ("hol", "LogicReturnScript.sml"),
        ]:
            g, t = map(lambda a: formula(a, lang), (goal, target))
            p = code(proof, goal, "empty", lang, infer)
            xs = " ".join("v" + n for n in props)
            if lang == "lean":
                txt = f"theorem original ({xs}:Prop) : {g} := {p}\ntheorem ret ({xs}:Prop) : {t} := original {xs}\n"
            elif lang == "rocq":
                txt = f"Definition original ({xs}:Prop) : {g} := {p}.\nDefinition ret ({xs}:Prop) : {t} := original {xs}.\n"
            elif lang == "agda":
                txt = (
                    AGDA_PRE
                    + f"original : ({xs} : Set) → {g}\noriginal {xs} = {p}\nret : ({xs} : Set) → {t}\nret {xs} = original {xs}\n"
                )
            elif lang == "dk":
                params = "".join(f"{n}:o -> " for n in xs.split())
                lams = "".join(f"{n}:o => " for n in xs.split())
                txt = (
                    DK_PRE
                    + f"def original : {params}prf {g} := {lams}{p}.\ndef ret : {params}prf {t} := {lams}original {xs}.\n"
                )
            elif lang == "mg":
                txt = (
                    (COURSE / "Megalodon/01_basics.mg").read_text()
                    + f"\nTheorem original: forall {xs}:prop, {g}.\nlet {xs}.\nexact {p}.\nQed.\nTheorem returned : forall {xs}:prop, {t}.\nlet {xs}.\nexact (original {xs}).\nQed.\n"
                )
            else:
                txt = f'open HolKernel Parse boolLib bossLib;\nval _ = new_theory "LogicReturn";\nval result = prove (“{t}”, ACCEPT_TAC {p});\nval _ = save_thm ("returned",result);\nval _ = export_theory();\n'
            path = folder / name
            path.write_text(txt)
            if lang == "hol":
                holmake([path], folder / "hol", expect=ok, errors=("proof", "tactic", "ACCEPT_TAC"))
            else:
                cmd = {
                    "lean": ["lean"],
                    "rocq": ["rocq", "c"],
                    "agda": [AGDA, "--no-libraries", "-i", folder],
                    "mg": [MEG],
                    "dk": [DK, "check"],
                }[lang]
                run(
                    [*cmd, path],
                    LEAN_ROOT if lang == "lean" else folder,
                    expect=ok,
                    errors=("type", "expected", "claim", "error", "!="),
                )


def check(path, work):
    fs = source_forms(path)
    props = [f[1] for f in fs if f[0] == "prop"]
    (claim,) = [f for f in fs if f[0] == "claim"]
    _, name, goal, proof = claim

    def exercise(target, p):
        data = [f for f in fs if f[0] == "prop"] + [("claim", name, target, p)]
        return native(data, work, [HERE / "logic.tcalc"], True)

    facts, steps = exercise(goal, proof)
    if roots(facts).get(name) != (goal, proof):
        raise ValueError(f"native proof missing for {name}")

    # Replacing every hypothesis citation by (use h) keeps the proof tree.
    def written(t):
        if isinstance(t, str):
            return ("use", t)
        if t[0] == "intro":
            return ("intro", t[1], written(t[2]))
        if t[0] == "either":
            return ("either", written(t[1]), t[2], written(t[3]), t[4], written(t[5]))
        return (t[0], *(written(x) for x in t[1:]))

    other = written(proof)
    explicit, more = exercise(goal, other)
    if roots(explicit).get(name) != (goal, other):
        raise ValueError("written hypothesis lookup disagrees")
    wrong = ("implies", goal[1], "Other")
    props.append("Other")
    bad, _ = exercise(wrong, proof)
    if name in roots(bad):
        raise ValueError("wrong conclusion accepted")
    readback(work, props, goal, proof, wrong, facts)
    if name == "swap-or":
        from data_check import elimination_restriction

        elimination_restriction(fs, work)
    if name == "identity":
        # In ICL10, the *object* judgment is nd [] (Imp a a), rather
        # than the host proposition P -> P.
        if proof != ("intro", "h", "h"):
            raise ValueError("unexpected ND proof")
        base = (
            (COURSE / "Coq/ICL10_propositional_entailment.v").read_text().split("Lemma nd_mono")[0]
        )
        r = work / "ObjectND.v"
        r.write_text(
            base
            + "\nDefinition returned (a:form) : nd nil (Imp a a) := nd_impI nil a a (nd_ax (a::nil) a (or_introl eq_refl)).\nFail Definition wrong (a b:form) : nd nil (Imp a b) := returned a.\n"
        )
        run(["rocq", "c", r], work)
    return [
        f"{name}: {len(display(proof))}/{len(display(other))} proof characters; {steps}/{more} firings"
    ]
