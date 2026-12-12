"""Read the owner-pinned theory separately from the learner's chapter."""

from lesson import HERE, source_forms

ROOT = HERE / "chapters/remaining"


def authored(path):
    def proof_step(f):
        if len(f) == 4:
            tag = {"prove": "lf-proof", "define": "lf-def", "have": "lf-helper"}.get(
                f[0]
            )
            if tag:
                return (tag, *f[1:])
        return f

    return [proof_step(f) for f in source_forms(path)]


def inputs(name, allowed):
    path = ROOT / (name + ".tcalc")
    theory = ROOT / "theories" / path.name
    declarations = source_forms(theory) if theory.exists() else []
    forms = authored(path)
    for f in forms:
        if f[0] not in allowed:
            raise ValueError(f"{path.name}: unknown learner form {f[0]}")
    return declarations, forms
