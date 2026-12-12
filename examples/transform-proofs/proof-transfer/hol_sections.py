"""Abstract the actual article over its imported signature before supplying library proofs."""

import re
from hol_compression import declarations

TOKEN = re.compile(r"(?<![\w.])[A-Za-z_][\w']*(?![\w.])")


def section(text, root, interpretation, proofs):
    decl = declarations(text)
    global_names = set(decl)
    refs = {
        k: set(TOKEN.findall(t + " " + b)) & global_names
        for k, (_, t, b) in decl.items()
    }
    closure = set()
    pending = [root]
    while pending:
        k = pending.pop()
        if k not in closure:
            closure.add(k)
            pending.extend(refs[k])
    ports = {}
    indices = {}
    contexts = {}
    core = []
    image = []

    def app(h, args):
        return "(" + " ".join([h, *args]) + ")" if args else h

    def expression(s, inside):
        def sub(m):
            key = m.group()
            if key not in contexts:
                return key
            if key in ports:
                return ports[key] if inside else interpretation.get(key, key)
            args = [
                ports[p] if inside else interpretation.get(p, p) for p in contexts[key]
            ]
            return app(key if inside else "Section." + key, args)

        return TOKEN.sub(sub, s)

    def line(tag, k, t, b):
        return (
            (tag + " " if tag else "") + k + " : " + t + (" := " + b if b else "") + "."
        )

    for k, (tag, t, b) in decl.items():
        if k not in closure:
            continue
        deps = set()
        for d in refs[k]:
            if d in ports:
                deps.add(d)
            deps.update(contexts[d])
        contexts[k] = tuple(sorted(deps, key=lambda p: indices[p])) if deps else ()
        if not b and (k in interpretation or k.startswith("thm_")):
            indices[k] = len(ports)
            ports[k] = "port" + str(indices[k])
            if k not in interpretation:
                witness = expression(proofs[k], False) if k in proofs else ""
                image.append(
                    line("thm" if witness else "", k, expression(t, False), witness)
                )
            continue
        required = contexts[k]
        param = [(ports[d], expression(decl[d][1], True)) for d in required]
        typ = expression(t, True)
        body = expression(b, True)
        for v, S in reversed(param):
            typ = f"({v} : {S} -> {typ})"
            if body:
                body = f"({v} : {S} => {body})"
        core.append(line(tag, k, typ, body))
    image.append(
        line("thm", "result", expression(decl[root][1], False), expression(root, False))
    )
    grants = [p for p in contexts[root] if p.startswith("thm_")]
    return "\n".join(core) + "\n", "\n".join(image) + "\n", grants
