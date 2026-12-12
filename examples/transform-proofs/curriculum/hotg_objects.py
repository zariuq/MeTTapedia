"""Reify and sort-check typed binding trees before stock Megalodon readback."""

import re
from judgment_check import chain
from lesson import HERE, native, source_forms


def code(t, env=()):
    if isinstance(t, str):
        if t not in env:
            return ("sym", t)
        k = "zero-index"
        for _ in range(env.index(t)):
            k = ("next-index", k)
        return ("bound", k)
    op, *xs = t
    if op in ("all", "fn", "some"):
        x, sort, body = xs
        return (op, sort, code(body, (x, *env)))
    return ("call" if op == "app" else op, *(code(x, env) for x in xs))


def decode(t, env=()):
    op, *xs = t
    if op == "sym":
        return xs[0]
    if op == "bound":
        pos, k = 0, xs[0]
        while k != "zero-index":
            if k[0] != "next-index":
                raise ValueError(k)
            pos += 1
            k = k[1]
        return env[pos]
    if op in ("all", "fn", "some"):
        x = "cfBound" + str(len(env))
        return (op, x, xs[0], decode(xs[1], (x, *env)))
    return ("app" if op == "call" else op, *(decode(x, env) for x in xs))


def body_expr(t):
    from hotg_chapter import bind, imp, app

    if isinstance(t, str):
        return t
    h, *args = t
    if h in ("all", "some", "fn"):
        return bind(h, args[0], body_expr(args[1]))
    a = list(map(body_expr, args))
    return imp(*a) if h == "=>" else app(h, *a)


def signature(symbols):
    return [("object-sort", x) for x in ("prop", "set", "A")] + [
        ("object-symbol", k, t) for k, t in symbols.items()
    ]


def arguments(objects, arg, ty):
    names = tuple(objects)
    return ("at", chain([objects[x] for x in names]), code(arg, names), ty)


def definitions(source, work):
    from hotg_chapter import TYPES, atoms, mg, mg_sort

    schemas = {
        k: (typ, body_expr(term))
        for _, k, typ, term in source_forms(HERE / "chapters/mega-definitions.tcalc")
    }
    original = list(re.finditer(r"^Definition (\w+)\s*:.*?\.(?=\s|$)", source, re.M | re.S))
    symbols = {}
    program = []
    names = []
    for m in original:
        k = m[1]
        typ, t = schemas[k]
        if "Parameter In:" in source[: m.start()]:
            symbols["In"] = TYPES["In"]
        tree = code(t)
        # Each chapter's definitions are independently checked in source order.
        facts, _ = native(
            [
                *signature(symbols),
                ("definition-body", k, typ, tree),
                ("object-request", "end", tree, typ),
            ],
            work,
            [HERE / "object-types.tcalc"],
        )
        (out,) = (x[3] for x in facts if x[:3] == ("checked-definition", k, typ))
        body = mg(decode(out))
        fresh = "CourseBody" + k
        text = (
            f"\nDefinition {fresh} : {mg_sort(typ)} := {body}.\n"
            f"Theorem CourseSame{k} : forall cfP:{mg_sort(typ)}->prop, cfP {fresh} -> cfP {k}.\n"
            "exact (fun cfP cfH => cfH).\nQed.\n"
        )
        # PFG cannot publish a polymorphic proposition. Stock also emits the
        # complete nameless body and content identity for polymorphic objects.
        if "A" in atoms(typ):
            text = f"\nDefinition {fresh} : {mg_sort(typ)} := {body}.\n"
        names.append(k)
        program.append((m.end(), text))
        symbols[k] = typ
    for pos, text in reversed(program):
        source = source[:pos] + text + source[pos:]
    return source, names
