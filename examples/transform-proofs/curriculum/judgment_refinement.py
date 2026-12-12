"""Propose equality proofs for case inversion. Transform replays each operation."""


def install(course):
    from judgment_check import chain, replace, variables
    for family, ctors in course.families.items():
        course.atoms.append(("constructors", family, chain(ctors)))
        for ctor in ctors:
            sc = course.schemas[ctor]
            fields = variables((sc.conclusion, sc.premises))
            env = {v: ("eigen", "$c", v[1:]) for v in fields}
            route = [("split", "$s", family, "$h", "$subject", "$goal"), ("arm", "$s", ctor, "$c"),
                     ("local", "$s", "$h", "$subject"), ("board", "$s", "$goal", "$old")]
            conclusion = replace(sc.conclusion, env)
            course.rule(route, ("equation", "$c", "assumption", "$subject", conclusion))
            labels = [f"$label{i}" for i in range(len(sc.premises))]
            route = [*route, ("case-fields", "$c", ("labels", *labels))]
            before = "$old"
            for label, (_, premise) in zip(labels, sc.premises):
                before = ("binding", label, replace(premise, env), before)
                if premise[0] == family:
                    course.rule([*route, ("induct-at", "$s", "$h")], ("smaller-label", "$c", label))
            course.rule(route, ("original-frame", "$c", ("frame", "$goal", before)))
    for head, (_, *sorts) in course.symbols.items():
        a = [f"$a{i}" for i in range(len(sorts))]
        b = [f"$b{i}" for i in range(len(sorts))]
        left = (head, *a) if a else head
        right = (head, *b) if b else head
        if head in course.free or head in course.families:
            course.rule([("inspect-head", left)], ("free-head", left, head))
            for i, (x, y) in enumerate(zip(a, b)):
                course.rule([("project", "$c", "$id", "$p", head, f"field{i}"),
                             ("equation", "$c", "$p", left, right)], ("equation", "$c", "$id", x, y))
                course.rule([("descend-free", "$c", "$id", left, head, f"field{i}", "$tail")],
                            ("path-at", "$c", "$id", x, "$tail"))
        if a:
            ids = [f"$p{i}" for i in range(len(a))]
            course.rule([("congruence", "$c", "$id", head, ("kids", *ids)),
                         *(("equation", "$c", p, x, y) for p, x, y in zip(ids, a, b))],
                        ("equation", "$c", "$id", left, right))
    # Equality and existential bodies can themselves occur in a goal.
    for h, n in (("eq", 2), ("exists", 2), ("binding", 3), ("frame", 2)):
        ids = tuple(f"$p{i}" for i in range(n))
        aa = tuple(f"$a{i}" for i in range(n))
        bb = tuple(f"$b{i}" for i in range(n))
        course.rule([("congruence", "$c", "$id", h, ("kids", *ids)),
                     *(("equation", "$c", p, a, b) for p, a, b in zip(ids, aa, bb))],
                    ("equation", "$c", "$id", (h, *aa), (h, *bb)))


class Proof:
    def __init__(self, course, cid):
        self.course, self.cid = course, cid
        self.env, self.proofs = {}, {}
        self.cache = {}

    def op(self, tag, *args):
        key = (tag, *args)
        if key not in self.cache:
            p = self.course.fresh("eq")
            self.course.atoms.append((tag, self.cid, p, *args))
            self.cache[key] = p
        return self.cache[key]

    def norm(self, t):
        if isinstance(t, str):
            if t not in self.env:
                return t, self.op("same", t)
            u = self.env[t]
            v, q = self.norm(u)
            p = self.proofs[t]
            return v, p if u == v else self.op("compose", p, q)
        h, *args = t
        values, proofs = zip(*(self.norm(x) for x in args))
        result = (h, *values)
        p = self.op("same", t) if t == result else self.op("congruence", h, ("kids", *proofs))
        return result, p

    def equate(self, left, right):
        from judgment_check import variable, head, variables, Unsupported
        work = [(left, right, "assumption")]
        while work:
            l, r, p = work.pop()
            a, pa = self.norm(l)
            b, pb = self.norm(r)
            if a == b:
                continue
            if l != a:
                p = self.op("compose", self.op("flip", pa), p)
            if r != b:
                p = self.op("compose", p, pb)
            if variable(b) and not variable(a):
                a, b, p = b, a, self.op("flip", p)
            if variable(a):
                if a in variables(b):
                    path = self.free_path(b, a)
                    if path is None:
                        raise Unsupported("a fixed point through an opaque operation needs separate evidence")
                    self.course.atoms.append(("cycle-path", self.cid, p, path))
                    return False
                self.env[a], self.proofs[a] = b, p
            elif head(a) in self.course.free | self.course.families.keys() and head(b) in self.course.free | self.course.families.keys():
                if head(a) != head(b):
                    self.course.atoms.append(("clash", self.cid, p))
                    return False
                for i, (x, y) in enumerate(zip(a[1:], b[1:])):
                    work.append((x, y, self.op("project", p, head(a), f"field{i}")))
            else:
                raise Unsupported(f"an opaque equation needs a conversion certificate: {a} = {b}")
        return True

    def free_path(self, t, needle):
        if t == needle:
            return "end"
        if isinstance(t, tuple) and t[0] in self.course.free:
            for i, sub in enumerate(t[1:]):
                rest = self.free_path(sub, needle)
                if rest is not None:
                    return ("via", t[0], f"field{i}", rest)
        return None

    def align(self, before, subject, conclusion):
        _, frame = self.norm(before)
        _, l = self.norm(subject)
        _, r = self.norm(conclusion)
        self.course.atoms.append(("refinement-proof", self.cid, frame, l, r))
