"""Rebuild every proof body in the original Lean equality chapter."""
import re

from lesson import HERE, display, native, roots, source_forms
from sources import COURSE, LEAN_ROOT, run


def lean_term(t):
    if isinstance(t, str):
        return f"({t} : Nat)" if t.isdecimal() else t
    head, *args = t
    if head in ("+", "="):
        return "(" + f" {head} ".join(lean_term(x) for x in args) + ")"
    if head == "family":
        return f"({lean_term(args[0])} → Prop)"
    fn = "Nat.succ" if head == "s" else head
    return "(" + " ".join([fn, *(lean_term(x) for x in args)]) + ")"


def check(work):
    exercises = source_forms(HERE / "chapters/lean-equality.tcalc")
    source = (COURSE / "Lean/04_equality.lean").read_text()
    headers = dict(re.findall(r"^theorem (\w+)(.*?) :=", source, re.M | re.S))
    if set(headers) != {example[-1][1] for example in exercises}:
        raise ValueError("the Lean equality chapter and its native exercises disagree")

    # The dependency library also runs independently with a different observer.
    # Preserve its rule bodies and select the observer of the enclosing lesson.
    dep = work / "family-rules.tcalc"
    dep.write_text("\n".join(display(t) for t in source_forms(HERE.parent / "dependent-proofs.tcalc")
                             if t[0] == "rule"))
    lines = []
    for _, *givens, claim in exercises:
        _, name, goal, how = claim
        method = how if isinstance(how, str) else how[0]
        if method == "transport":
            context, libs = [("given", "Nat", "Type"), *givens], [dep]
        else:
            context = [("premise", k, t) if isinstance(t, tuple) and t[0] == "=" else ("given", k, t)
                       for _, k, t in givens]
            context.append(("allows", "symmetric-equality"))
            libs = [HERE / "structural.tcalc", HERE / "features.tcalc"]
        facts, _ = native([*context, claim], work, libs)
        target, witness = roots(facts)[name]
        if target != goal:
            raise ValueError("wrong equality target")
        op, *args = witness
        if op == "compute":
            returned = "rfl"
            wrong = ("=", goal[1], "5")
        elif op == "symm":
            returned = "Eq.symm " + args[0]
            wrong = ("=", goal[1], goal[1])
        elif op == "trans":
            returned = "Eq.trans " + " ".join(args)
            wrong = ("=", goal[2], goal[1])
        elif op == "cong":
            f, h = args
            if f != "s":
                raise ValueError(f"unmapped unary constructor {f}")
            returned = f"congrArg Nat.succ {h}"
            wrong = ("=", goal[1], "b")
        elif op == "transport":
            move, = (f[3] for f in facts if f[:3] == ("typed", witness, goal) and f[3][0] == "move")
            _, _, family, start, _ = move
            h, u = args
            returned = f"Eq.ndrec (motive := {family}) {u} {h}"
            wrong = (family, start)
        else:
            raise ValueError(f"unmapped proof constructor {op}")
        negative, _ = native([*context, ("prove", name, wrong, how)], work, libs)
        if name in roots(negative):
            raise ValueError(f"changed {name} accepted")
        parameters = " ".join(f"({k} : {lean_term(t)})" for _, k, t in givens)
        arguments = " ".join(k for _, k, _ in givens)
        lines.extend([f"theorem native_{name} {parameters} : {lean_term(goal)} := {returned}",
                      f"theorem {name}{headers[name]} := native_{name} {arguments}",
                      f"#print axioms {name}"])
    proof = work / "EqualityChapter.lean"
    proof.write_text("\n".join(lines) + "\n")
    checked = run(["lean", proof], LEAN_ROOT)
    if checked.count("does not depend on any axioms") != len(exercises):
        raise ValueError("unexpected dependencies in the reconstructed equality chapter: " + checked)
    return list(headers)
