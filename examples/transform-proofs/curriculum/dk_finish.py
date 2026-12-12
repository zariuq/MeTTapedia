"""Check the theory's rewrite declarations, replay each body, then ask stock Dedukti for conversion."""

import re
from collections import Counter
from lesson import HERE
from lf_replay import raw
from lf_source import Module, render
from sources import COURSE, DK, run

LIB = HERE / "chapters/remaining"


class Expression:
    """The application, product and binder fragment used on the sides of these source rules."""

    def __init__(self, text, variables):
        self.tokens = re.findall(r"->|=>|[\w\']+|[^\s]", text)
        self.variables = set(variables)
        self.pos = 0

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def take(self, word=None):
        value = self.peek()
        if value is None or (word is not None and value != word):
            raise ValueError(f"expected {word}, got {value}")
        self.pos += 1
        return value

    def atom(self):
        if self.peek() == "(":
            self.take()
            v = self.term()
            self.take(")")
            return v
        v = self.take()
        if not re.fullmatch(r"[\w']+", v):
            raise ValueError(v)
        return "?" + v if v in self.variables else v

    def apps(self):
        v = self.atom()
        while self.peek() not in (None, ")", "->", "=>", ":"):
            v = (v, self.atom())
        return v

    def term(self):
        v = self.apps()
        if self.peek() == ":":
            self.take()
            ty = self.apps()
            kind = self.take()
            if kind not in ("->", "=>") or not isinstance(v, str):
                raise ValueError("bad source binder")
            return ("forall" if kind == "->" else "fn", ((v, ty),), self.term())
        if self.peek() == "->":
            self.take()
            return ("->", v, self.term())
        return v

    def read(self):
        v = self.term()
        if self.peek() is not None:
            raise ValueError("trailing source syntax")
        return raw(v)


def canonical_rule(left, right):
    names = {}

    def canon(t):
        if t[0] == "const" and t[1].startswith("?"):
            return ("pattern", names.setdefault(t[1], len(names)))
        if t[0] in ("var", "const"):
            return t
        return (t[0], *(canon(x) for x in t[1:]))

    return canon(left), canon(right)


def files(profile):
    return ["micromath"] if profile == "micro" else ["dk-shared", "dk-" + profile]


def check(path, work):
    src = (COURSE / path).read_text()
    profile = (
        "micro" if path.startswith("Micromath/") else "lf" if "_lf_" in path else "cc"
    )
    from chapter_inputs import inputs

    chapters = [inputs(name, {"lf-proof", "lf-def"}) for name in files(profile)]
    forms = [f for decls, _ in chapters for f in decls] + [
        f for _, body in chapters for f in body
    ]
    m = Module("cc" if profile == "cc" else "lf")
    theory = [
        ("signature", *f[1:]) if f[0] == "operation" else f
        for f in forms
        if f[0] in ("signature", "operation", "compute", "notation")
    ]
    m.setup(theory)
    clean = re.sub(r"\(;.*?;\)", "", src, flags=re.S)
    source_rules = []
    for vs, l, r in re.findall(r"\[([^\]]*)\]\s*([^.]*)\s*-->\s*([^.]*)\.", clean):
        ctx = [s.strip() for s in vs.split(",") if s.strip()]
        source_rules.append(
            canonical_rule(Expression(l, ctx).read(), Expression(r, ctx).read())
        )
    if Counter(source_rules) != Counter(
        canonical_rule(l, r) for _, l, r, _ in m.checker.rewrites
    ):
        raise ValueError(f"{path}: compiled rules differ from the source")
    lines = []
    names = []
    for tag, n, *xs in forms:
        if tag in ("signature", "operation"):
            ty = raw(xs[0])
            lines.append(f"#ASSERT {n} : {render(ty, 'dk', {})}.")
            if tag == "operation":
                # Formation of the entire operator type is also a native obligation.
                m.checker.run("formation-" + n, xs[0], n, work)
                names.append(n)
        if tag in ("lf-proof", "lf-def"):
            term, ty = m.prove((tag, n, *xs), work)
            alias = "native_" + n
            lines.append(
                f"def {alias} : {render(ty, 'dk', m.words)} := {render(term, 'dk', m.words)}."
            )
            lines.append(f"#ASSERT {alias} == {n}.")
            m.words[n] = alias
            names.append(n)
    out = work / "CourseReturn.dk"
    out.write_text(src + "\n" + "\n".join(lines) + "\n")
    run([DK, "check", *(["--coc"] if profile == "cc" else []), out], work)
    return names
