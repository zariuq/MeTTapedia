"""Recheck the original early Lean chapters using the native arithmetic receipts."""
import re

from lesson import HERE, native, roots, source_forms
from sources import COURSE, LEAN_ROOT, run
from lean_equality import lean_term


def lower(t):
    if t == "0":
        return "zero"
    if not isinstance(t, tuple):
        return t
    op, *xs = t
    if op == "+":
        # The structural library recurses on its first operand; Lean recurses
        # on its second. The readback below uses Lean's own Nat.add.
        return ("+", lower(xs[1]), lower(xs[0]))
    return ("not" if op == "negb" else op, *map(lower, xs))


def proof(t, arity):
    if t == "refl":
        return "rfl"
    if t == "ih":
        return "ih"
    op, *xs = t
    if op == "compute":
        return "rfl"
    if op == "cite":
        return "(" + xs[0] + " " + " ".join("_" for _ in range(arity[xs[0]])) + ")"
    if op == "cong" and xs[0] == "s":
        return "(congrArg Nat.succ " + proof(xs[1], arity) + ")"
    if op in ("symm", "trans"):
        return "(Eq." + op + " " + " ".join(proof(x, arity) for x in xs) + ")"
    if op == "cases":
        return f"by\n  cases {xs[0]} with\n  | false => exact {proof(xs[1], arity)}\n  | true => exact {proof(xs[2], arity)}"
    if op == "induct":
        x, base, successor = xs
        return f"by\n  induction {x} with\n  | zero => exact {proof(base, arity)}\n  | succ k ih => exact {proof(successor, arity)}"
    raise ValueError(f"unmapped structural receipt {t}")


def check(n, work):
    early = n == "01"
    src = "01_basics.lean" if early else "02_induction.lean"
    file = "lean-basics.tcalc" if early else "lean-induction.tcalc"
    exercises = source_forms(HERE / "chapters" / file)
    original = (COURSE / "Lean" / src).read_text()
    headers = dict(re.findall(r"^theorem (\w+)(.*?) :=", original, re.M | re.S))
    if set(headers) != {f[-1][1] for f in exercises}:
        raise ValueError(f"{src}: missing native proof")
    code = [original[:re.search(r"^theorem ", original, re.M).start()]]
    libraries = [HERE / "structural.tcalc", HERE / "addition.tcalc"]
    history, arity = [], {}
    for _, *givens, (_, name, goal, how) in exercises:
        params = [k for _, k, _ in givens]
        arity[name] = len(params)
        g = lower(goal)
        if isinstance(how, tuple) and how[0] == "induct" and len(params) <= 2:
            args = (how[1], *(x for x in params if x != how[1]))
            request = ("lemma", name, ("forall", args, g), how)
        else:
            request = ("prove", name, g, how)
        atoms = [*givens, request]
        facts, _ = native([*history, *atoms], work, libraries)
        returned, witness = roots(facts)[name]
        if returned != g:
            raise ValueError(f"{name}: incorrect root")
        # A nearby goal must fail even with every earlier lemma available.
        wrong = ("=", g[1], ("s", g[2]) if name != "negb_negb" else ("not", g[2]))
        neg, _ = native([*history, *givens, ("prove",name,wrong,how)], work, libraries)
        if name in roots(neg):
            raise ValueError(f"{name}: changed right endpoint accepted")
        scope = " ".join(f"({k} : {typ})" for _, k, typ in givens)
        text = proof(witness, arity)
        code += [f"theorem native_{name} {scope} : {lean_term(goal)} := {text}",
                 f"theorem {name}{headers[name]} := native_{name} {' '.join(params)}",
                 f"#print axioms {name}"]
        history.extend(atoms)
    ns, = re.findall(r"^namespace (\w+)", original, re.M)
    output = work / "Elementary.lean"
    output.write_text("\n".join([*code, "end " + ns]) + "\n")
    checked = run(["lean", output], LEAN_ROOT)
    if checked.count("does not depend on any axioms") != len(exercises):
        raise ValueError(checked[-1000:])
    return list(headers)
