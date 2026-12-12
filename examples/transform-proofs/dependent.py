"""Dependent-family fragment. Each transport term retains its inferred motive."""

from dataclasses import dataclass
from proof_source import name

RESERVED = {"Type", "family", "transport", "transport-at", "theory", "given", "prove"}


@dataclass
class Families:
    forms: tuple
    params: dict
    claims: dict

    @classmethod
    def read(cls, forms):
        params, claims = {}, {}

        def scope(term):
            if isinstance(term, str):
                if term not in params and term not in claims:
                    raise ValueError(f"name out of scope: {term}")
                return
            match term:
                case ("transport", h, u):
                    scope(h)
                    scope(u)
                case ("transport-at", a, f, x, y, h, u):
                    for ref in (a, f, x, y):
                        scope(name(ref))
                    scope(h)
                    scope(u)
                case _:
                    raise ValueError(f"unknown operand {term!r}")

        def typ(term):
            match term:
                case "Type":
                    pass
                case ("family", a):
                    scope(name(a))
                case ("=", x, y):
                    scope(name(x))
                    scope(name(y))
                case (f, x):
                    scope(name(f))
                    scope(name(x))
                case _:
                    scope(term)

        for form in forms:
            match form:
                case ("given", n, t):
                    if claims:
                        raise ValueError("put the parameter telescope before its proofs")
                    typ(t)
                case ("prove", n, t, p):
                    typ(t)
                    scope(p)
                case _:
                    raise ValueError(f"unexpected declaration {form!r}")
            if name(n) in RESERVED or n in params or n in claims:
                raise ValueError(f"reserved or duplicate name {n}")
            if form[0] == "given":
                params[n] = t
            else:
                claims[n] = (t, p)
        return cls(forms, params, claims)

    def render(self, language, facts):
        moves, roots = {}, {}
        for atom in facts:
            match atom:
                case ("typed", t, _, ("move", a, f, x, y)):
                    moves[t] = a, f, x, y
                case ("proved", n, t, p):
                    roots[n] = t, p
        for n, t in self.params.items():
            if t == "Type":
                required = ("sort", n)
            elif isinstance(t, tuple) and t[0] == "family":
                required = ("over", n, t[1])
            else:
                required = ("typed", n, t, "given")
            if required not in facts:
                raise ValueError(f"unformed parameter {n}")
        names = {n: "v_" + n.replace("_", "_u").replace("-", "_h") for n in self.params}
        names.update({n: "proof_" + n.replace("_", "_u").replace("-", "_h") for n in self.claims})
        params = []

        def tcode(t):
            match t:
                case "Type":
                    return "Set" if language == "agda" else "Type"
                case ("family", a):
                    return (
                        names[a] + " → " + tcode("Type")
                        if language != "rocq"
                        else names[a] + " -> Type"
                    )
                case ("=", x, y):
                    return f"{names[x]} {'≡' if language == 'agda' else '='} {names[y]}"
                case (f, x):
                    return f"({names[f]} {names[x]})"
                case _:
                    return names[t]

        def pcode(p):
            if isinstance(p, str):
                if language == "lean" and p in self.claims:
                    return "(" + " ".join([names[p], *map(names.get, self.params)]) + ")"
                return names[p]
            h, u = p[-2:]
            a, f, x, y = moves[p]
            if language == "lean":
                return f"(Eq.ndrec (motive := {names[f]}) {pcode(u)} {pcode(h)})"
            if language == "rocq":
                return (
                    f"(@eq_rect {names[a]} {names[x]} {names[f]} {pcode(u)} {names[y]} {pcode(h)})"
                )
            return f"(subst {names[f]} {pcode(h)} {pcode(u)})"

        if language == "agda":
            lines = [
                "{-# OPTIONS --safe --without-K #-}",
                "module Proofs where",
                "open import Agda.Builtin.Equality",
                "subst : {A : Set} (B : A → Set) {x y : A} → x ≡ y → B x → B y",
                "subst B refl u = u",
                "module In where",
            ]
        elif language == "rocq":
            lines = ["Section Proofs."]
        else:
            lines = ["namespace TransformProofs"]
        # Parameters form one telescope for the whole file.
        for n, t in self.params.items():
            params.append(f"({names[n]} : {tcode(t)})")
            if language == "rocq":
                lines.append(f"Variable {names[n]} : {tcode(t)}.")
        if language == "agda":
            lines[-1] = "module In " + " ".join(params) + " where"
        for n, (t, p) in self.claims.items():
            if roots.get(n) != (t, p):
                raise ValueError(f"Transform produced no proof of {n}")
            goal, body = tcode(t), pcode(p)
            if language == "agda":
                lines.extend([f"  {names[n]} : {goal}", f"  {names[n]} = {body}"])
            elif language == "rocq":
                lines.append(f"Definition {names[n]} : {goal} := {body}.")
            else:
                lines.append(f"def {names[n]} {' '.join(params)} : {goal} := {body}")
        if language == "rocq":
            lines.append("End Proofs.")
        if language == "lean":
            lines.append("end TransformProofs")
        return "\n".join(lines) + "\n"
