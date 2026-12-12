"""Read back the checked induction/case proof, preserving its motive and children."""

from sources import AGDA, LEAN_ROOT, run

LANG = {
    "lean": dict(
        Nat="Nat",
        Bool="Bool",
        List="List A",
        zero="0",
        nil="([] : List A)",
        s="Nat.succ",
        cons="List.cons",
        append="List.append",
        not_="Bool.not",
        true="true",
        false="false",
        add="Nat.add",
    ),
    "rocq": dict(
        Nat="nat",
        Bool="bool",
        List="list A",
        zero="O",
        nil="(@nil A)",
        s="S",
        cons="(@cons A)",
        append="(@app A)",
        not_="negb",
        true="true",
        false="false",
        add="Nat.add",
    ),
    "agda": dict(
        Nat="Nat",
        Bool="Bool",
        List="List A",
        zero="zero",
        nil="[]",
        s="suc",
        cons="_∷_",
        append="append",
        not_="neg",
        true="true",
        false="false",
        add="_+_",
    ),
}
for language, fn in [("lean", "double"), ("rocq", "double"), ("agda", "double")]:
    LANG[language]["double"] = fn
AGDA_PRE = """{-# OPTIONS --safe --without-K #-}
module Return where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Equality
double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))
length : {A : Set} → List A → Nat
length [] = zero
length (_ ∷ xs) = suc (length xs)
neg : Bool → Bool
neg false = true
neg true = false
append : {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys
cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl
"""


def term(t, lang, context):
    table = LANG[lang]
    if t in context:
        return t
    if isinstance(t, str) and t.isdecimal():
        return t
    if isinstance(t, str):
        return table[t]
    f, *args = t
    if lang == "lean" and f in ("+", "append"):
        left, right = (term(v, lang, context) for v in args)
        return f"({left} {'+' if f == '+' else '++'} {right})"
    if f == "len":
        fn = {"lean": "List.length", "rocq": "@length A", "agda": "length"}[lang]
        return f"({fn} {term(args[0], lang, context)})"
    fn = table[{"+": "add", "not": "not_"}.get(f, f)]
    return "(" + fn + " " + " ".join(term(a, lang, context) for a in args) + ")"


def step_proof(p, lang, cons):
    refl = {"lean": "rfl", "rocq": "eq_refl", "agda": "refl"}[lang]
    if p == "refl":
        return refl
    if p == "ih":
        return "ih"
    cg = {"lean": "congrArg", "rocq": "f_equal", "agda": "cong"}[lang]
    if p[:2] == ("cong2", "cons") and p[2] == "refl":
        func = {"lean": "(List.cons hd)", "rocq": "(@cons A hd)", "agda": "(hd ∷_)"}[lang]
        return f"({cg} {func} {step_proof(p[3], lang, cons)})"
    if p[0] == "cong" and p[1] == "s":
        return f"({cg} {LANG[lang]['s']} {step_proof(p[2], lang, cons)})"
    raise ValueError(f"unrecognized induction evidence {p!r}")


def source(lang, goal, proof, ctx):
    _, left, right = goal
    eq = {"lean": "=", "rocq": "=", "agda": "≡"}[lang]
    typ = f"{term(left, lang, ctx)} {eq} {term(right, lang, ctx)}"
    args = " ".join(f"({v} : {LANG[lang][s]})" for v, s in ctx.items())
    if "List" in ctx.values():
        args = {"lean": "{A : Type} ", "rocq": "{A : Type} ", "agda": "{A : Set} "}[lang] + args
    if proof[0] == "compute":
        how = {"lean": "rfl", "rocq": "eq_refl", "agda": "refl"}[lang]
    else:
        kind, v, base, step = proof
        if base != "refl":
            raise ValueError("base branch is not reflexivity")
        ty = ctx[v]
        islist = ty == "List"
        step = step_proof(step, lang, islist)
        if lang == "lean":
            if kind == "cases":
                how = f"by cases {v} <;> rfl"
            else:
                pat = "cons hd k ih" if islist else "succ k ih"
                if islist and ("len" in repr(left) or "len" in repr(right)):
                    how = f"by\n  induction {v} with\n  | nil => simp\n  | {pat} => simpa [Nat.succ_add] using {step}"
                else:
                    how = f"by\n  induction {v} with\n  | {'nil' if islist else 'zero'} => rfl\n  | {pat} => exact {step}"
        elif lang == "rocq":
            if kind == "cases":
                how = f"destruct {v}; reflexivity."
            else:
                how = f"induction {v} as [|{'hd ' if islist else ''}k ih].\n- exact eq_refl.\n- exact {step}."
        else:

            def pattern(val):
                return " ".join(val if p == v else p for p in ctx)

            if kind == "cases":
                how = f"ret {pattern('false')} = refl\nret {pattern('true')} = refl"
            else:
                k = pattern("k")
                how = f"ret {pattern('[]' if islist else 'zero')} = refl\nret {pattern('(hd ∷ k)' if islist else '(suc k)')} = {step.replace('ih', f'(ret {k})')}"
    if lang == "lean":
        return (
            "def double : Nat → Nat | 0 => 0 | Nat.succ k => Nat.succ (Nat.succ (double k))\n"
            + f"theorem ret {args} : {typ} := {how}\n"
        )
    if lang == "rocq":
        header = "From Stdlib Require Import List Bool.\nFixpoint double (n:nat) := match n with O => O | S k => S (S (double k)) end.\n"
        return header + (
            f"Definition ret {args} : {typ} := {how}.\n"
            if proof[0] == "compute"
            else f"Lemma ret {args} : {typ}.\nProof. {how} Qed.\n"
        )
    return (
        AGDA_PRE
        + f"ret : {args + ' → ' if args else ''}{typ}\n"
        + (f"ret {' '.join(ctx)} = {how}" if proof[0] == "compute" else how)
        + "\n"
    )


def replay(work, goal, receipt, ctx, ok=True):
    for lang, name in [("lean", "Return.lean"), ("rocq", "Return.v"), ("agda", "Return.agda")]:
        p = work / name
        p.write_text(source(lang, goal, receipt, ctx))
        cmd = {
            "lean": ["lean"],
            "rocq": ["rocq", "c"],
            "agda": [AGDA, "--no-libraries", "-i", work],
        }[lang]
        run(
            [*cmd, p],
            LEAN_ROOT if lang == "lean" else work,
            expect=ok,
            errors=("expected", "type", "unify", "unequal", "failed"),
        )
