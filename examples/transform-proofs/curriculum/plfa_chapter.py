"""Reify the native equational receipts at the original PLFA signatures."""

import os
import re
from lesson import HERE, source_forms
from sources import AGDA, WORKSPACE, run
from equational_chapter import Leaf, inside, load

SOURCE = WORKSPACE / "repos/itp-curriculum-sources/agda_plfa/src/plfa/part1/Induction.lagda.md"


def signatures():
    code = False
    for line, text in enumerate(SOURCE.read_text().splitlines(), 1):
        if text.startswith("```"):
            code = not code and text.startswith("```agda")
        elif code:
            m = re.match(r"^(\S+) : (.*)$", text)
            if m:
                yield line, m[1], m[2]


def term(t):
    if isinstance(t, str):
        return t
    if t[0] == "s":
        return "(suc " + term(t[1]) + ")"
    op = {"plus": "+", "=": "≡"}[t[0]]
    return f"({term(t[1])} {op} {term(t[2])})"


def path(steps, ih):
    ps = []
    for move in steps:
        if move.rule.kind == "def":
            continue
        if move.rule.kind == "ih":
            p = ih
        else:
            p = "(" + " ".join(["native-" + move.rule.name, *map(term, move.args)]) + ")"
        if move.reversed:
            p = f"(sym {p})"
        if move.position:
            ctx = inside(move.before, move.position, "hole")
            p = f"(cong (λ hole → {term(ctx)}) {p})"
        ps.append(p)
    out = "refl"
    for p in reversed(ps):
        out = f"(trans {p} {out})"
    return out


def check(work):
    forms = source_forms(HERE / "chapters/plfa-induction.tcalc")
    c = load(forms, work)
    sigs = {("closed-example" if k == "_" else k): s for _, k, s in signatures()}
    if sigs.keys() != c.trees.keys():
        raise ValueError("the PLFA declaration inventory changed")
    lines = [
        "{-# OPTIONS --safe --without-K #-}",
        "module ReturnInduction where",
        "open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)",
        "open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; trans)",
    ]
    for _, name, params, goal, _ in forms:
        fn = "native-" + name
        vs = [k for k, _ in params]
        stmt = ("∀ (" + " ".join(vs) + " : ℕ) → " if vs else "") + term(goal)
        lines.append(fn + " : " + stmt)

        def clauses(t, env, ih):
            if isinstance(t, Leaf):
                proof = f"trans {path(t.left, ih)} (sym {path(t.right, ih)})"
                lines.append(" ".join([fn, *(env.get(x, x) for x in vs)]) + " = " + proof)
                return
            for head, fields, child in t.arms:
                pat = "zero" if head == "zero" else f"(suc {fields[0]})"
                smaller = (
                    "refl"
                    if not fields
                    else "("
                    + " ".join([fn, *(fields[0] if x == t.var else env.get(x, x) for x in vs)])
                    + ")"
                )
                clauses(child, {**env, t.var: pat}, smaller)

        clauses(c.trees[name], {}, "refl")
        lines.extend(["returned-" + name + " : " + sigs[name], "returned-" + name + " = " + fn])
    f = work / "ReturnInduction.agda"
    f.write_text("\n".join(lines) + "\n")
    std = os.environ.get("AGDA_STDLIB", str(WORKSPACE / "repos/agda-stdlib-2.4/src"))
    run([AGDA, "--no-libraries", "-i", work, "-i", std, f], work)
    return ["(anonymous)" if name == "closed-example" else name for name in c.trees]
