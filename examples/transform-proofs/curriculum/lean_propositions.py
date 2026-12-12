"""Read back the constructive proofs checked with the binder lane's rules."""
import re

from lesson import HERE, native, source_forms
from sources import COURSE, LEAN_ROOT, run


def render(t):
    if isinstance(t, str):
        return {"bottom":"False", "pred":"p", "refl":"rfl"}.get(t, t)
    op, *xs = t
    a = [render(x) for x in xs]
    if op in ("implies", "and", "or", "="):
        symbol = {"implies":"→", "and":"∧", "or":"∨", "=":"="}[op]
        return f"({a[0]} {symbol} {a[1]})"
    if op in ("exists", "forall"):
        return f"({'∃' if op == 'exists' else '∀'} {a[0]} : Nat, {a[1]})"
    if op == "intro":
        return f"(fun {a[0]} => {a[1]})"
    if op == "either":
        return f"(Or.elim {a[0]} (fun {a[1]} => {a[2]}) (fun {a[3]} => {a[4]}))"
    if op == "open":
        return f"(Exists.elim {a[0]} (fun {a[1]} {a[2]} => {a[3]}))"
    fn = {"pred":"p", "pair":"And.intro", "fst":"And.left", "snd":"And.right",
          "inl":"Or.inl", "inr":"Or.inr", "witness":"Exists.intro", "abort":"False.elim",
          "apply":""}[op]
    return "(" + " ".join(x for x in (fn, *a) if x) + ")"


def symbols(t):
    if isinstance(t, str):
        return {t}
    return set().union(*(symbols(x) for x in t))


def check(work):
    b = HERE.parent / "binders/lessons"
    rules = [b / "nameless.tcalc", HERE / "logic.tcalc", b / "quantifiers.tcalc", b / "names.tcalc"]
    fs = source_forms(HERE / "chapters/lean-propositions.tcalc")
    from binder_admission import admit
    admit(fs,work,rules)
    # The learner's text names the constant; the nameless rules mark it. Both readings of the law are declared.
    theory = [
        ("allows", "false-elimination", "bottom"),
        ("allows", "false-elimination", ("const", "bottom")),
        *(f for f in fs if f[0] != "claim"),
    ]
    claims = [f for f in fs if f[0] == "claim"]
    original = (COURSE / "Lean/03_propositions.lean").read_text()
    headers = dict(re.findall(r"^theorem (\w+)(.*?) :=", original, re.M | re.S))
    if set(headers) != {f[1] for f in claims}:
        raise ValueError("the Lean propositions chapter and native declarations disagree")
    facts, _ = native([*theory, *claims], work, rules)
    lines = ["namespace ICL03"]
    for _, name, goal, proof in claims:
        if ("shown", name, goal) not in facts:
            raise ValueError(f"{name}: published claim disagrees with author")
        receipt, = (x for x in facts if x[:2] == ("proved-nameless",name))
        if ("nameless-claim", name, receipt[2], proof) not in facts or receipt[3] != proof:
            raise ValueError("publication missing the author's nameless derivation")
        args = []
        free_names = []
        free = symbols(goal)
        for tag, identifier, *kind in theory:
            if identifier not in free or identifier == "bottom":
                continue
            typ = "Prop" if tag == "prop" else "Nat → Prop"
            free_names.append(render(identifier))
            args.append(f"({render(identifier)} : {typ})")
        # A predicate is spelled pred in the course, p in this Lean chapter.
        # Apply the resulting theorem to precisely the binders in the original.
        binders = re.findall(r"\(([\w ]+)\s*:", headers[name])
        args_source = " ".join([*(f"({v} := {v})" for v in free_names),
                                *(v for group in binders for v in group.split() if v not in free_names)])
        lines.extend([f"theorem native_{name} {' '.join(args)} : {render(goal)} := {render(proof)}",
                      f"theorem {name}{headers[name]} := by exact native_{name} {args_source}",
                      f"#print axioms {name}"])
    wrong = [("claim", name, goal, ("witness","1","refl") if name == "exists_zero" else
              ("intro","ex",("intro","f",("open","ex","n","h","h"))) if name == "exists_elim" else "unbound")
             for _, name, goal, _ in claims]
    admit([*(f for f in fs if f[0] != "claim"),*wrong],work,rules)
    refused, _ = native([*theory,*wrong], work, rules)
    if any(f[0] == "proved-nameless" for f in refused):
        raise ValueError("an invalid proof was published")
    out = work / "Propositions.lean"
    out.write_text("\n".join([*lines,"end ICL03"]) + "\n")
    checked = run(["lean",out], LEAN_ROOT)
    if checked.count("does not depend on any axioms") != len(claims):
        raise ValueError(checked[-1000:])
    return list(headers)
