from chapter_inputs import authored
from lesson import HERE
from lf_replay import C
from lf_source import Module, render


def replace(t, old, new):
    if t == old:
        return new
    return tuple(replace(x, old, new) for x in t) if isinstance(t, tuple) else t


def levels(ch, work, lang):
    fs = authored(HERE / "chapters/remaining/levels.tcalc")
    m = Module("level")
    m.checker.declare("N", "Type")
    m.words["N"] = "Nat" if lang == "lean" else "nat"
    m.words.update(
        {
            "U": "(Type course_u)" if lang == "lean" else "Type@{u}",
            "same-at-U": "@Eq" if lang == "lean" else "@eq",
            "refl-at-U": "@Eq.refl" if lang == "lean" else "@eq_refl",
        }
    )
    if lang == "lean":
        ch.code.append("universe course_u")
    for f in fs:
        op, n, *args = f
        if op == "signature":
            m.setup([f])
            continue
        if op == "at-level":
            original, level = args
            ty, body = m.forms[original]
            # Replay the generalized term at the substituted type, checking all its obligations again.
            receipt = m.prove(
                ("lf-def", n, replace(ty, "U", level), replace(body, "U", level)), work
            )
            if receipt != tuple(
                replace(t, C("U"), C(level)) for t in m.results[original]
            ):
                raise ValueError("specialization changed the returned body")
            m.words[n] = m.words[original]
            continue
        term, ty = m.prove(f, work)
        a, b = render(ty, lang, m.words), render(term, lang, m.words)
        if lang == "lean" and n in ("identity", "identity-eq"):
            name = "myId" if n == "identity" else "myId_eq"
            ch.add(
                name,
                a,
                b,
                f"example : @native_{name}.{{course_u}} = @{name}.{{course_u}} := rfl",
            )
            m.words[n] = "@native_" + name
        elif lang == "rocq" and n == "identity":
            ch.compare_definition(
                "idp",
                f"Polymorphic Definition rebuilt_idp@{{u}} : {a} := {b}.",
                "rebuilt_idp",
            )
            start, end, code = ch.edits[-1]
            code += "\nPolymorphic Definition all_levels_agree@{u} : @rebuilt_idp@{u} = @idp@{u} := eq_refl.\n"
            ch.edits[-1] = (start, end, code)
            m.words[n] = "@rebuilt_idp"
        elif lang == "rocq" and n == "at-large":
            ch.compare_definition(
                "use_large",
                f"Definition rebuilt_use_large : {a} := {b}.",
                "rebuilt_use_large",
            )


def option_laws(ch, signatures, forms, work):
    m = Module("level")
    m.words["U"] = "(Type course_u)"
    ch.code.append("universe course_u")
    for f in signatures:
        if f[1] in (
            "Eq",
            "refl",
            "Opt",
            "some",
            "none",
            "bind",
            "opt-cases",
            "bind-none",
            "bind-some",
        ):
            m.setup([replace(f, "Type", "U")])
    for f in forms:
        t, ty = m.prove(replace(f, "Type", "U"), work)
        name = f[1]
        ch.add(
            name,
            render(ty, "lean", m.words),
            render(t, "lean", m.words),
            f"example : @native_{name}.{{course_u}} = @{name}.{{course_u}} := rfl",
        )
