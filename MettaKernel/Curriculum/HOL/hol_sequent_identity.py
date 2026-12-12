"""Compare the native HOLR theorem readout to stock HOL Light's structured source sequent."""
import ast
import re


def read_sexpr(text):
    tokens = re.compile(r'\s*(\(|\)|"(?:\\.|[^"\\])*"|[^\s()"]+)')
    stack = [[]]
    pos = 0
    while pos < len(text):
        m = tokens.match(text, pos)
        if not m:
            raise ValueError("invalid native readout")
        tok = m[1]
        pos = m.end()
        if tok == "(":
            stack.append([])
        elif tok == ")":
            if len(stack) < 2:
                raise ValueError("unexpected closing parenthesis")
            child = stack.pop()
            stack[-1].append(child)
        else:
            stack[-1].append(ast.literal_eval(tok) if tok.startswith('"') else tok)
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError("incomplete or multiple native readouts")
    return stack[0][0]


def _ty(t, native):
    if native:
        tag, name, *args = t
        if tag == "V" and not args:
            return ("var", name)
        if tag == "T":
            return ("op", name, tuple(_ty(a, True) for a in args))
    elif t[0] == "var" and len(t) == 2:
        return ("var", t[1])
    elif t[0] == "op" and len(t) == 3:
        return ("op", t[1], tuple(_ty(a, False) for a in t[2]))
    raise ValueError("malformed type in readout")


def _term(t, native, env=()):
    if len(t) != 3:
        raise ValueError("malformed HOL term")
    tag, a, b = t
    if tag == ("v" if native else "var"):
        var = (a, _ty(b, native))
        return ("bound", env.index(var)) if var in env else ("free", *var)
    if tag == ("c" if native else "const"):
        return ("const", a, _ty(b, native))
    if tag == ("A" if native else "app"):
        return ("app", _term(a, native, env), _term(b, native, env))
    if tag == ("L" if native else "abs") and a[0] == ("v" if native else "var"):
        var = (a[1], _ty(a[2], native))
        return ("lam", var[1], _term(b, native, (var,) + env))
    raise ValueError("malformed HOL term constructor")


def matches_source(text, source):
    node = read_sexpr(text.strip())
    if not isinstance(node, list) or len(node) != 3 or node[0] != "thm":
        raise ValueError("expected a theorem readout")
    return (_term(node[2], True) == _term(source["conclusion"], False) and
            {_term(h, True) for h in node[1]} == {_term(h, False) for h in source["hypotheses"]})
