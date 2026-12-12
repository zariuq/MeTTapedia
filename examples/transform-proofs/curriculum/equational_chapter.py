"""Structural proofs over a chapter's constructors and equations.

The proposer normalizes both endpoints. Transform checks each named equation,
its position, the complete constructor list, and the domain of every IH.
"""

from dataclasses import dataclass
from collections import Counter, deque
from judgment_check import chain, match_pattern, variables
from lean_data import numerals
from algebra_sorts import Inference, Mismatch, install as install_sorts
from equational_types_table import declared, substitute as subst
from lesson import HERE, native, source_forms


@dataclass
class Equation:
    name: str
    left: object
    right: object
    params: tuple = ()
    kind: str = "def"
    sorts: tuple = ()


@dataclass
class Change:
    rule: Equation
    args: tuple
    before: object
    after: object
    position: tuple
    reversed: bool = False


@dataclass
class Leaf:
    goal: tuple
    left: list
    right: list


@dataclass
class Split:
    var: str
    induct: bool
    arms: list


def inside(t, path, value):
    if not path:
        return value
    n, *rest = path
    return (*t[:n], inside(t[n], rest, value), *t[n + 1 :])


def shorter_chain(start, end, laws, limit):
    """Look for a shorter path among linear size-preserving equations.

    The known normalization proof supplies the upper bound. Reversal is
    useful for associativity when the shortest path goes away from normal form.
    """

    def shape(t):
        if isinstance(t, tuple):
            counts = Counter({"application": 1})
            for x in t:
                counts.update(shape(x))
            return counts
        return Counter({t if t.startswith("?") else "symbol": 1})

    rules = [eq for eq in laws if eq.kind == "lemma" and shape(eq.left) == shape(eq.right)]
    if not rules or limit < 2:
        return None

    def changes(t):
        locations = [((), t)]
        while locations:
            pos, u = locations.pop()
            if isinstance(u, tuple):
                locations.extend(((*pos, i), v) for i, v in enumerate(u[1:], 1))
            for rule in rules:
                for reverse in (False, True):
                    lhs, rhs = (rule.right, rule.left) if reverse else (rule.left, rule.right)
                    args = match_pattern(lhs, u)
                    if args is not None:
                        after = inside(t, pos, subst(rhs, args))
                        yield Change(
                            rule, tuple(args[k] for k in rule.params), t, after, pos, reverse
                        )

    todo = deque([(start, [])])
    seen = {start}
    while todo:
        t, steps = todo.popleft()
        if len(steps) + 1 >= limit:
            continue
        for move in changes(t):
            if move.after in seen:
                continue
            path = [*steps, move]
            if move.after == end:
                return path
            seen.add(move.after)
            todo.append((move.after, path))
    return None


class Algebra:
    def __init__(self, signature, typed=True):
        self.typed = typed
        self.data, self.heads, self.defs, self.lemmas = {}, {}, [], {}
        self.forms, self.trees = [], {}
        self.serial = 0
        self.fields = {}
        self.forms.extend(source_forms(HERE / "algebra-instances.tcalc"))
        self.forms.extend(source_forms(HERE / "algebra-induction.tcalc"))
        self.forms.extend(source_forms(HERE / "algebra-citations.tcalc"))
        self.forms.append(("check-equation-sorts",) if typed else ("family-equation-sorts",))
        self.forms.extend(
            ("algebra-arity", k, arity)
            for k, arity in (
                ("list-of", "one"),
                ("option", "one"),
                ("product", "two"),
                ("function", "two"),
            )
        )
        self.forms.extend(("algebra-atom", k) for k in ("?A", "?B", "?C", "Nat", "Bool", "Tree"))
        for tag, name, *args in signature:
            if tag == "data":
                self.data[name] = [(x, ()) if isinstance(x, str) else (x[0], x[1:]) for x in args]
                self.forms.append(("datatype", name, chain([h for h, _ in self.data[name]])))
                self.heads.update((h, len(ss)) for h, ss in self.data[name])
                for h, ss in self.data[name]:
                    self.forms.append(("algebra-constructor", name, h, ("fields", *ss)))
                    self.forms.extend(("object-sort-of", t, declared(t)) for t in (name, *ss))
            elif tag == "head":
                self.heads[name] = int(args[0])
            elif tag == "def":
                eq = Equation(name, *args)
                self.defs.append(eq)
                self.install(eq)
            else:
                raise ValueError(f"unknown declaration {tag}")
        if self.typed:
            self.forms.extend(source_forms(HERE / "algebra-sorts.tcalc"))
            install_sorts(self)
        for h, n in self.heads.items():
            self.forms.append(
                ("algebra-arity", h, ("zero", "one", "two", "three")[n])
                if n
                else ("algebra-atom", h)
            )

    def fresh(self):
        self.serial += 1
        return f"p{self.serial}"

    def install(self, eq):
        if eq.kind != "def":
            return
        names = sorted(variables(eq.left))
        if variables(eq.right) - set(names):
            raise ValueError("unbound equation argument")
        self.forms.extend(("algebra-atom", k) for k in names)
        self.forms.append(
            (
                "presented-equation",
                eq.name,
                chain([("param", k, "pattern") for k in names]),
                eq.left,
                eq.right,
            )
        )

    def prove(self, name, params, goal, how):
        if name in self.lemmas:
            raise ValueError(f"duplicate lemma {name}")
        goal = numerals(goal)
        if goal[0] != "=":
            raise ValueError("an equational proof requires an equality")
        ctx = dict(params)
        if (
            len(ctx) != len(params)
            or set(ctx) & self.heads.keys()
            or any(v.startswith(("eigenfield", "$", "?")) for v in ctx)
        ):
            raise ValueError("ambiguous variable name")
        method, *args = (how,) if isinstance(how, str) else how
        if method not in ("induct", "cases", "refl", "using"):
            raise ValueError(f"unknown equality proof {method}")
        splits = args[:1] if method == "induct" else args if method == "cases" else []
        laws = args[1:] if method == "induct" else args if method == "using" else []
        if name in laws or any(k not in self.lemmas for k in laws):
            raise ValueError("a citation must precede its use")
        selected = [self.lemmas[k] for k in laws]
        formals = chain([("param", v, t) for v, t in params])
        self.forms.append(("conjecture", name, formals, *goal[1:]))
        self.forms.extend(("algebra-atom", v) for v, _ in params)
        self.forms.extend(("object-sort-of", t, declared(t)) for _, t in params)
        self.forms.extend(("sort-pattern", t, declared(t, True)) for _, t in params)

        def branches(scope, env, remaining, ih, local_types):
            targets = subst(goal, env)
            if not remaining:
                return self.leaf(scope, targets, ih + selected, local_types)
            x, *tail = remaining
            sort = ctx[x]
            self.forms.append(("case-request", scope, x, method))
            arms = []
            for h, fields in self.data[sort]:
                child = ("child", scope, h)
                vals = tuple("eigenfield" + self.fresh() for _ in fields)
                self.fields.update(
                    (v, ("field-of", scope, h, f"at{i}")) for i, v in enumerate(vals)
                )
                value = (h, *vals) if fields else h
                new = {**env, x: value}
                hypotheses = list(ih)
                if method == "induct":
                    for i, (v, field) in enumerate(zip(vals, fields)):
                        if field == sort:
                            _, a, b = subst(goal, {**env, x: v})
                            label = f"ih{i}"
                            hypotheses.append(Equation(label, a, b, kind="ih"))
                typed = {k: v for k, v in local_types.items() if k != x}
                typed.update((v, declared(t)) for v, t in zip(vals, fields))
                arms.append((h, vals, branches(child, new, tail, hypotheses, typed)))
            return Split(x, method == "induct", arms)

        self.trees[name] = branches(
            ("root", name), {}, splits, [], {v: declared(t) for v, t in params}
        )
        env = {v: "?" + v for v in ctx}
        _, l, r = subst(goal, env)
        eq = Equation(name, l, r, tuple(env.values()), "lemma", tuple(ctx.values()))
        self.lemmas[name] = eq

    def leaf(self, scope, goal, extra, local_types=None):
        def step(t, rule):
            def find(u, path):
                env = match_pattern(rule.left, u)
                if env is not None:
                    r = subst(rule.right, env)
                    if r != u:
                        return path, env, r
                if isinstance(u, tuple):
                    for i, x in enumerate(u[1:], 1):
                        hit = find(x, (*path, i))
                        if hit is not None:
                            return hit
                return None

            hit = find(t, ())
            if hit is None:
                return None
            path, env, r = hit
            out = inside(t, path, r)
            return Change(rule, tuple(env[v] for v in rule.params), t, out, path)

        def reduce(start):
            seen = set()
            t = start
            changes = []
            while t not in seen:
                seen.add(t)
                action = next(
                    (x for rule in [*extra, *self.defs] if (x := step(t, rule)) is not None), None
                )
                if action is None:
                    return t, changes
                changes.append(action)
                t = action.after
            raise ValueError("oriented rewrites cycle; choose a direction for the citation")

        def receipt(t, changes):
            p = self.fresh()
            self.forms.append(("identity", scope, p, t))
            for move in changes:
                before, after = move.before, move.after
                contexts = []
                for i in move.position:
                    contexts.append((before, i))
                    before, after = before[i], after[i]
                q = self.fresh()
                self.forms.append(
                    ("rewrite", scope, q, move.rule.name, after, before)
                    if move.reversed
                    else ("rewrite", scope, q, move.rule.name, before, after)
                )
                if move.rule.kind != "ih":
                    redex = after if move.reversed else before
                    values = match_pattern(move.rule.left, redex)
                    if values is None:
                        raise ValueError("the proposed rewrite does not match")
                    type_env = {}
                    if move.rule.kind == "lemma":
                        inst = Inference(scope, local_types)
                        try:
                            type_env, annotations = inst.specialize(move.rule.sorts, move.args)
                            self.forms.extend(annotations)
                        except Mismatch:
                            pass
                        values = {v.removeprefix("?"): value for v, value in values.items()}
                    binding = lambda env: chain(
                        [("bind", v, value) for v, value in sorted(env.items())]
                    )
                    self.forms.append(
                        ("use-schema", scope, q, move.rule.name, binding(values), binding(type_env))
                    )
                if move.reversed:
                    k = self.fresh()
                    self.forms.append(("back", scope, k, q))
                    q = k
                for outer, i in reversed(contexts):
                    k = self.fresh()
                    self.forms.append(("under", scope, k, outer[0], f"at{i - 1}", q, outer))
                    q = k
                k = self.fresh()
                self.forms.append(("join", scope, k, p, q))
                p = k
            return p

        _, ls = reduce(goal[1])
        _, rs = reduce(goal[2])
        if ls and rs and all(m.rule.kind == "lemma" for m in [*ls, *rs]):
            shorter = shorter_chain(goal[1], goal[2], extra, len(ls) + len(rs))
            if shorter is not None:
                ls, rs = shorter, []
        if self.typed:
            if local_types is None:
                raise ValueError("the equality board needs its typed context")

            terms = [(goal[1], goal[2]), *((v.before, v.after) for v in [*ls, *rs])]
            for v in [*ls, *rs]:
                left, right = v.before, v.after
                for index in v.position:
                    left, right = left[index], right[index]
                terms.append((left, right))
            for lterm, rterm in terms:
                try:
                    self.forms.extend(Inference(scope, local_types).check_pair(lterm, rterm))
                except Mismatch:
                    # Emit the proof request. Transform will find no typing witness.
                    continue

        l = receipt(goal[1], ls)
        r = receipt(goal[2], rs)
        back, whole = self.fresh(), self.fresh()
        self.forms.extend(
            [
                ("back", scope, back, r),
                ("join", scope, whole, l, back),
                ("typed-leaf" if self.typed else "leaf", scope, whole, *goal[1:]),
            ]
        )
        return Leaf(goal, ls, rs)

    def replay(self, work):
        fs, _ = native([subst(a, self.fields) for a in self.forms], work, [HERE / "algebra.tcalc"])
        return fs

    def verify(self, work):
        fs = self.replay(work)
        return {
            scope[1]
            for atom in fs
            if atom[0] == "case-done"
            and isinstance((scope := atom[1]), tuple)
            and scope[0] == "root"
        }


def load(forms, work, extra=()):
    course = Algebra([*source_forms(HERE / "chapters/elementary-equations.tcalc"), *extra])
    for tag, name, params, g, how in forms:
        if tag != "prove":
            raise ValueError(tag)
        course.prove(name, params, g, how)
    passed = course.verify(work)
    if passed != course.trees.keys():
        raise ValueError(f"open equality obligations: {sorted(course.trees.keys() - passed)}")
    return course
