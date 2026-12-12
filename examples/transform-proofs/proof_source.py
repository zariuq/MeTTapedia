"""Read the example's closed, binary fragment and emit ordinary prover source.

Input to the Transform engine is the author's original applications. This
reader pins their declarations and the independent receivers' requested goals.
"""

from dataclasses import dataclass
from pathlib import Path
import re
from runpy import run_path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
read_sexpr = run_path(str(PROJECT / "MettaKernel/Curriculum/HOL/hol_sequent_identity.py"))[
    "read_sexpr"
]


def frozen(x):
    return tuple(map(frozen, x)) if isinstance(x, list) else x


def name(x):
    if not isinstance(x, str) or not re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]*", x):
        raise ValueError(f"expected a name, got {x!r}")
    return x


def compile_term(t, binders, ops):
    if t in binders:
        return ("first", "second")[binders.index(t)]
    if not isinstance(t, tuple) or len(t) != 3 or t[0] not in ops:
        raise ValueError(f"expected a bound name or declared binary application, got {t!r}")
    return ("compose", t[0], *(compile_term(u, binders, ops) for u in t[1:]))


def read_source(text):
    text = "\n".join(line.partition(";")[0] for line in text.splitlines())
    if '"' in text:
        raise ValueError("the proof notation uses bare names")
    forms = frozen(read_sexpr("(" + text + ")"))
    if forms[:1] == (("theory", "dependent-transport"),):
        from dependent import Families

        return Families.read(forms[1:])
    if forms[:1] == (("theory", "binary-operations"),):
        return Source.read(forms[1:])
    raise ValueError("expected (theory binary-operations) or (theory dependent-transport)")


@dataclass
class Source:
    opaque: list
    definitions: dict
    claims: dict
    forms: tuple

    @classmethod
    def read(cls, forms):
        opaque, definitions, claims = [], {}, {}
        reserved = {"first", "second"}
        for form in forms:
            ops = set(opaque) | definitions.keys()
            match form:
                case ("binary", n):
                    name(n)
                    if n in reserved | ops | claims.keys():
                        raise ValueError(f"duplicate or reserved name {n}")
                    opaque.append(n)
                    continue
                case ("define", (n, x, y), body):
                    terms = (body,)
                case ("prove", n, (x, y), ("=", a, b), how):
                    terms = (a, b)
                    match how:
                        case "refl":
                            pass
                        case ("symm", q) if q in claims:
                            pass
                        case ("trans", q, r) if q in claims and r in claims:
                            pass
                        case _:
                            raise ValueError(f"invalid proof or unknown citation {how!r}")
                case _:
                    raise ValueError(f"unknown author declaration {form!r}")
            for atom in (n, x, y):
                name(atom)
            if x == y or n in reserved | ops | claims.keys():
                raise ValueError(f"duplicate binders or duplicate/reserved declaration in {form!r}")
            compiled = tuple(compile_term(t, (x, y), ops) for t in terms)
            if form[0] == "define":
                definitions[n] = compiled[0]
            else:
                claims[n] = (*compiled, how)
        return cls(opaque, definitions, claims, forms)


def render(source, language):
    def ident(n, prefix):
        return prefix + "_" + n.replace("_", "_u").replace("-", "_h")

    ids = {n: ident(n, "op") for n in source.opaque}
    assumptions = list(ids.values())
    if language == "lean":
        lines = ["namespace TransformProofs"]
        params = " ".join(["(D : Type)", *(f"({n} : D → D → D)" for n in assumptions)])
        actuals = " ".join(["D", *assumptions])
    elif language == "rocq":
        lines = ["Section Proofs.", "Variable D : Type."]
        lines.extend(f"Variable {n} : D -> D -> D." for n in assumptions)
    else:
        params = " ".join(f"({n} : D → D → D)" for n in assumptions)
        lines = [
            "{-# OPTIONS --safe --without-K #-}",
            f"module Proofs (D : Set) {params} where",
            "open import Agda.Builtin.Equality",
            "sym : {x y : D} → x ≡ y → y ≡ x",
            "sym refl = refl",
            "chain : {x y z : D} → x ≡ y → y ≡ z → x ≡ z",
            "chain refl h = h",
        ]

    for form in source.forms:
        if form[0] == "binary":
            continue
        if form[0] == "define":
            _, (n, a, b), body = form
        else:
            _, n, (a, b), (_, left, right), how = form
        target = ident(n, "op" if form[0] == "define" else "proof")

        def term(t):
            if t == a:
                return "x"
            if t == b:
                return "y"
            f, left, r = t
            return f"({ids[f]} {term(left)} {term(r)})"

        if form[0] == "define":
            body = term(body)
            if language == "lean":
                lines.append(f"def {target} {params} (x y : D) : D := {body}")
            elif language == "rocq":
                lines.append(f"Definition {target} (x y : D) : D := {body}.")
            else:
                lines += [f"{target} : D → D → D", f"{target} x y = {body}"]
        else:
            eq = "≡" if language == "agda" else "="
            goal = f"{term(left)} {eq} {term(right)}"
            if how == "refl":
                proof = {"lean": "Eq.refl _", "rocq": "eq_refl", "agda": "refl"}[language]
            else:
                ctor, *args = how
                fn = {
                    "lean": {"symm": "Eq.symm", "trans": "Eq.trans"},
                    "rocq": {"symm": "eq_sym", "trans": "eq_trans"},
                    "agda": {"symm": "sym", "trans": "chain"},
                }[language][ctor]
                proof = fn + " " + " ".join(f"({ids[q]} x y)" for q in args)
            if language == "lean":
                lines.append(f"theorem {target} {params} (x y : D) : {goal} := {proof}")
            elif language == "rocq":
                lines.append(f"Definition {target} (x y : D) : {goal} := {proof}.")
            else:
                lines.extend([f"{target} : (x y : D) → {goal}", f"{target} x y = {proof}"])
        ids[n] = f"({target} {actuals})" if language == "lean" else target
    if language == "lean":
        lines.append("end TransformProofs")
    if language == "rocq":
        lines.append("End Proofs.")
    return "\n".join(lines) + "\n"
