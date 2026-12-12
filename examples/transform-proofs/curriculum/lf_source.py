"""Language-specific printing from the type and body that Transform accepted."""

import re
import json
from lf_replay import Checker
from lesson import display


def render(t, lang, words, env=(), hints=None):
    if t[0] == "var":
        return env[int(t[1])]
    if t[0] == "const":
        word = words.get(t[1], t[1])
        return word[1:-1] if re.fullmatch(r"\(@[\w.]+\)", word) else word
    v = "cf" + str(len(env))
    go = lambda x: render(x, lang, words, env, hints)
    if t[0] == "pi":
        a = go(t[1])
        b = render(t[2][1], lang, words, (v, *env), hints)
        if lang == "rocq":
            return f"(forall ({v}:{a}), {b})"
        if lang == "lean":
            return f"(∀ ({v} : {a}), {b})"
        return f"({v}:{a} -> {b})"
    if t[0] == "lam":
        b = render(t[1], lang, words, (v, *env), hints)
        return f"(fun {v} => {b})" if lang in ("rocq", "lean") else f"({v} => {b})"
    if t[0] == "app":
        args = []
        while t[0] == "app":
            args.insert(0, go(t[2]))
            t = t[1]
        word = go(t)
        if re.fullmatch(r"\(@[\w.]+\)", word):
            word = word[1:-1]
        return "(" + " ".join([word, *args]) + ")"
    raise ValueError(t)


class Module:
    def __init__(self, profile="predicative"):
        self.checker = Checker(profile)
        self.words = {}
        self.results = {}
        self.forms = {}

    def setup(self, forms):
        for f in forms:
            op, *xs = f
            if op == "signature":
                n, ty, *alias = xs
                self.checker.declare(n, ty)
                if alias:
                    self.words[n] = (
                        json.dumps(alias[0][1])
                        if isinstance(alias[0], tuple)
                        and alias[0][0] == "string-literal"
                        else display(alias[0])
                    )
            elif op == "transparent":
                n, ty, t, *alias = xs
                self.checker.declare(n, ty, t)
                if alias:
                    self.words[n] = (
                        json.dumps(alias[0][1])
                        if isinstance(alias[0], tuple)
                        and alias[0][0] == "string-literal"
                        else display(alias[0])
                    )
            elif op == "allows":
                if xs != ["proof-irrelevance"] and xs != ["function-eta"]:
                    raise ValueError(f"unknown conversion law {xs}")
                self.checker.laws.append(("lf-allows", *xs))
            elif op == "record-eta":
                from judgment_check import chain

                ty, ctor, *fields = xs
                self.checker.laws.append(("lf-record", ty, ctor, chain(fields)))
            elif op == "notation":
                self.checker.notation[xs[0]] = tuple(xs[1:])
            elif op == "compute":
                n, a, b = xs
                self.checker.add_rewrite(n, a, b)
            else:
                raise ValueError(op)

    def prove(self, f, work):
        _, name, typ, term = f
        if term == "refl" and "refl" in self.checker.notation:
            from lf_notation import closing_refl

            term = closing_refl(typ, self.checker.notation["refl"])
        if isinstance(term, tuple) and term[0] == "assume":
            from lf_notation import assume

            term = assume(term[1], term[2], typ, self.checker.notation["assume"])
        result = self.checker.run(name, typ, term, work)
        self.results[name] = result
        self.forms[name] = (typ, term)
        if name in self.checker.types:
            raise ValueError(f"duplicate publication {name}")
        self.checker.defs[name], self.checker.types[name] = result
        return result


def add_proofs(ch, forms, module, work, helpers=None):
    for f in forms:
        if f[0] not in ("lf-proof", "lf-helper", "lf-def"):
            continue
        name = f[1]
        if helpers:
            ch.helpers += helpers.get(name, "")
        term, typ = module.prove(f, work)
        symbol = name.replace("-", "_")
        if f[0] == "lf-def":
            alias = "rebuilt_" + symbol
            ch.compare_definition(
                name,
                f"Definition {alias} : {render(typ, 'rocq', module.words)} := {render(term, 'rocq', module.words)}.",
                alias,
            )
            module.words[name] = "@" + name
        elif f[0] == "lf-helper":
            ch.helpers += f"Definition {symbol} : {render(typ, 'rocq', module.words)} := {render(term, 'rocq', module.words)}.\n"
            module.words[name] = symbol
        else:
            ch.add(
                name,
                render(typ, "rocq", module.words),
                "exact " + render(term, "rocq", module.words) + ".",
            )
    return module
