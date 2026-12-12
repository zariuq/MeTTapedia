"""Propose type instantiations for rewrite certificates; Transform checks them."""

from dataclasses import dataclass
from judgment_check import variables, chain, match_pattern
from equational_types_table import SIGNATURE, substitute


class Mismatch(ValueError):
    pass


@dataclass(frozen=True)
class Meta:
    number: int


class Inference:
    def __init__(self, scope, locals_):
        self.scope = scope
        self.locals = locals_
        self.serial = 0
        self.env = {}
        self.nodes = []

    def fresh(self):
        self.serial += 1
        return Meta(self.serial)

    def resolve(self, t):
        if isinstance(t, tuple):
            return tuple(self.resolve(x) for x in t)
        if isinstance(t, Meta) and t in self.env:
            return self.resolve(self.env[t])
        return t

    def unify(self, a, b):
        a, b = self.resolve(a), self.resolve(b)
        if a == b:
            return
        if isinstance(b, Meta) and not isinstance(a, Meta):
            a, b = b, a
        if isinstance(a, Meta):

            def contains(t):
                return t == a or isinstance(t, tuple) and any(contains(v) for v in t)

            if contains(b):
                raise Mismatch("infinite sort")
            self.env[a] = b
        elif isinstance(a, tuple) and isinstance(b, tuple) and len(a) == len(b) and a[0] == b[0]:
            for x, y in zip(a[1:], b[1:]):
                self.unify(x, y)
        else:
            raise Mismatch(f"{a} and {b} have different sorts")

    def infer(self, t):
        if isinstance(t, str) and t in self.locals:
            return self.locals[t]
        h, *xs = t if isinstance(t, tuple) else (t,)
        if h not in SIGNATURE:
            raise Mismatch(f"unknown symbol {h}")
        sig = SIGNATURE[h]
        parameters = {v: self.fresh() for v in variables(sig)}
        result, *inputs = substitute(sig, parameters)
        if len(xs) != len(inputs):
            raise Mismatch("arity")
        for x, s in zip(xs, inputs):
            self.unify(self.infer(x), s)
        self.nodes.append((t, result, tuple(inputs)))
        return result

    def close(self, t):
        t = self.resolve(t)
        if isinstance(t, Meta):
            return "unused-type"
        return tuple(self.close(x) for x in t) if isinstance(t, tuple) else t

    def annotations(self):
        out = []
        for t, s, ts in self.nodes:
            h = t[0] if isinstance(t, tuple) else t
            concrete = (self.close(s), *map(self.close, ts))
            env = match_pattern(SIGNATURE[h], concrete)
            if env is None:
                raise Mismatch("the concrete signature is not an instance")
            out.append(
                (
                    "sort-instance",
                    self.scope,
                    h,
                    t,
                    concrete[0],
                    chain(concrete[1:]),
                    chain([("bind", v, x) for v, x in sorted(env.items())]),
                )
            )
        return out

    def check_pair(self, left, right):
        self.unify(self.infer(left), self.infer(right))
        return self.annotations()

    def specialize(self, sorts, args):
        from equational_types_table import declared

        patterns = tuple(declared(t, True) for t in sorts)
        env = {v: self.fresh() for v in variables(patterns)}
        for parameter, term in zip(patterns, args, strict=True):
            self.unify(substitute(parameter, env), self.infer(term))
        return {v: self.close(t) for v, t in env.items()}, self.annotations()


def install(algebra):
    algebra.forms.extend(
        [
            ("algebra-arity", "signature", "two"),
            ("algebra-arity", "more", "two"),
            ("algebra-atom", "end"),
        ]
    )
    for h, (result, *args) in SIGNATURE.items():
        algebra.forms.append(("sort-scheme", h, ("signature", result, chain(args))))
