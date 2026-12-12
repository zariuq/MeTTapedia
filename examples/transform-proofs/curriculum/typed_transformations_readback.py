"""Recheck scoped typing and step witnesses in the original Rocq STLC."""

from itertools import count
from pathlib import Path
import sys

from lesson import source_forms
from sources import COURSE, run


def type_text(ty):
    match ty:
        case "unit":
            return "TBase"
        case ("arrow", domain, codomain):
            return f"(TArrow {type_text(domain)} {type_text(codomain)})"
    raise ValueError(f"Unknown type: {ty!r}")


def variable(atom, free, scope):
    if isinstance(atom, str) and atom.startswith("^"):
        return scope[int(atom[1:])]
    match atom:
        case ("var", name):
            return free[name]
    raise ValueError(f"Expected a variable, got {atom!r}")


def named(term, free, supply, scope=()):
    match term:
        case ("abs", ty, ("lam", body)):
            name = next(supply)
            return "Abs", name, ty, named(body, free, supply, (name, *scope))
        case ("ap", function, argument):
            return "App", named(function, free, supply, scope), named(argument, free, supply, scope)
        case _:
            return "Var", variable(term, free, scope)


def anonymous(term, scope=()):
    match term:
        case ("Var", name):
            return f"^{scope.index(name)}"
        case ("Abs", name, ty, body):
            return "abs", ty, ("lam", anonymous(body, (name, *scope)))
        case ("App", function, argument):
            return "ap", anonymous(function, scope), anonymous(argument, scope)
    raise ValueError(f"Unknown named term: {term!r}")


def term_text(term):
    match term:
        case ("Var", name):
            return f"(Var {name})"
        case ("Abs", name, ty, body):
            return f"(Abs {name} {type_text(ty)} {term_text(body)})"
        case ("App", function, argument):
            return f"(App {term_text(function)} {term_text(argument)})"
    raise ValueError(f"Unknown named term: {term!r}")


def typing(term, evidence, free, scope=()):
    match term, evidence:
        case ("Var", name), ("T_Var", cited) if name == variable(cited, free, scope):
            return "apply T_Var. reflexivity."
        case ("Abs", name, _, body), ("T_Abs", ("lam", proof)):
            return "apply T_Abs. " + typing(body, proof, free, (name, *scope))
        case ("App", fn, arg), ("T_App", left, right):
            return "eapply T_App. { " + typing(fn, left, free, scope) + " } { " + typing(arg, right, free, scope) + " }"
    raise ValueError(f"Typing witness {evidence!r} does not match {term!r}")


def substitute(term, name, value):
    match term:
        case ("Var", x):
            return value if x == name else term
        case ("Abs", x, ty, body):
            return term if x == name else ("Abs", x, ty, substitute(body, name, value))
        case ("App", fn, arg):
            return "App", substitute(fn, name, value), substitute(arg, name, value)
    raise ValueError(f"Unknown named term: {term!r}")


def value(term):
    match term:
        case ("Abs", name, ty, body):
            return f"(v_abs {name} {type_text(ty)} {term_text(body)})"
    raise ValueError(f"Expected a value: {term!r}")


def step(term, evidence):
    match term, evidence:
        case ("App", ("Abs", name, ty, body), arg), "ST_AppAbs":
            return (
                substitute(body, name, arg),
                f"(ST_AppAbs {name} {type_text(ty)} {term_text(body)} {term_text(arg)} {value(arg)})",
            )
        case ("App", fn, arg), ("ST_App1", substep):
            middle, proof = step(fn, substep)
            return ("App", middle, arg), f"(ST_App1 {term_text(fn)} {term_text(middle)} {term_text(arg)} {proof})"
        case ("App", fn, arg), ("ST_App2", substep):
            middle, proof = step(arg, substep)
            return (
                ("App", fn, middle),
                f"(ST_App2 {term_text(fn)} {term_text(arg)} {term_text(middle)} {value(fn)} {proof})",
            )
    raise ValueError(f"Step witness {evidence!r} does not match {term!r}")


def context(declarations):
    bindings = []
    while declarations != "nil":
        _, name, ty, declarations = declarations
        bindings.append((name, ty))
    return bindings


def context_text(bindings, free):
    result = "empty"
    for name, ty in reversed(bindings):
        result = f"(update {result} {free[name]} {type_text(ty)})"
    return result


def typing_lemma(label, bindings, term, ty, proof, free):
    return (
        f"Lemma {label} : has_type {context_text(bindings, free)} {term_text(term)} {type_text(ty)}.\n"
        f"Proof. {typing(term, proof, free)} Qed.\n"
    )


def readback(receipts, work):
    source = COURSE / "ProgramVerification/CoqPLF/PV05_stlc_preservation.v"
    out = [source.read_text(), "\n"]
    for i, receipt in enumerate(source_forms(receipts)):
        match receipt:
            case ("proved", _, ("certified", ("weaken", bindings, added, added_ty, term, ty), proof)):
                before = context(bindings)
                after = [(added, added_ty), *before]
                free = {name: index for index, (name, _) in enumerate(after)}
                body = named(term, free, count(len(free)))
                out.append(typing_lemma(f"before_{i}", before, body, ty, proof, free))
                out.append(typing_lemma(f"after_{i}", after, body, ty, proof, free))
            case (
                "proved", _, ("certified", ("preserve", "nil", term, result, ty),
                             ("preservation", before, traced, after))
            ):
                body = named(term, {}, count())
                target, evidence = step(body, traced)
                if anonymous(target) != result:
                    raise ValueError("The source step does not read back to the recorded result")
                out.append(typing_lemma(f"before_{i}", [], body, ty, before, {}))
                out.append(f"Definition step_{i} : step {term_text(body)} {term_text(target)} := {evidence}.\n")
                out.append(typing_lemma(f"after_{i}", [], target, ty, after, {}))
                out.append(
                    f"Definition preserved_{i} := preservation _ _ _ before_{i} step_{i}.\n"
                    f"Fail Definition wrong_{i} : has_type empty {term_text(target)} TBase := preserved_{i}.\n"
                )
            case _:
                raise ValueError(f"Unexpected typing receipt: {receipt!r}")
    path = work / "TypedTransformations.v"
    path.write_text("".join(out))
    run(["rocq", "c", path], work)


if __name__ == "__main__":
    readback(Path(sys.argv[1]), Path(sys.argv[2]))
