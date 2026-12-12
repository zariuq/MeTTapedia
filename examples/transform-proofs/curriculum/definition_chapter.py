"""Reconstruct structural definitions from their checked, exhaustive clauses."""

from dataclasses import dataclass
from equational_chapter import Algebra, subst
from judgment_check import variables
from lesson import HERE, native, source_forms

# Sorts of primitive operations used on the right of a defining equation.
# Recursive calls additionally require an immediate recursive constructor field.
OPERATIONS = {
    "plus": ("Nat", "Nat", "Nat"),
    "double": ("Nat", "Nat"),
    "append": ("List", "List", "List"),
    "len": ("Nat", "List"),
    "rev": ("List", "List"),
    "bit-equality": ("Prop", "Bool", "Bool"),
    "tsize": ("Nat", "Tree"),
}
PATTERNS = source_forms(HERE / "chapters/structural-definitions.tcalc")
PROGRAMS = {f[1]: f for f in PATTERNS}


@dataclass
class Case:
    var: str
    alternatives: list


def checked_program(form, work, extra=(), alter=None):
    _, name, op, params, dest, splits = form
    theory = Algebra([*source_forms(HERE / "chapters/elementary-equations.tcalc"), *extra])
    ops = dict(OPERATIONS)
    for sort, cs in theory.data.items():
        for h, fields in cs:
            ops[h] = (sort, *fields)
    ops[op] = (dest, *(ty for _, ty in params))
    # A clause supplier can propose matches. Only actual clause matching can
    # issue a candidate. Every visited case must have exactly one supplier.
    clauses = [e for e in theory.defs if isinstance(e.left, tuple) and e.left[0] == op]
    if not clauses:
        raise ValueError(f"{op}: no equations")
    atoms = [a for a in theory.forms if a[0] == "datatype"]

    def rule(tag, read, *make):
        atoms.append(("rule", tag, ("read", *read), ("make", *make)))

    for index, e in enumerate(clauses):
        vs = variables(e.left)
        if variables(e.right) - vs:
            raise ValueError("unbound definition field")
        env = {v: "$m" + str(i) for i, v in enumerate(sorted(vs))}
        rule(
            "candidate" + str(index),
            [("reduce-body", "$c", subst(e.left, env))],
            ("candidate", "$c", e.name, subst(e.right, env)),
        )
    rule("inspect-body", [("candidate", "$c", "$id", "$t")], ("inspect", "$c", "$t"))
    rule(
        "parameter",
        [("inspect", "$c", "$v"), ("field", "$c", "$v", "$t")],
        ("well-formed", "$c", "$v", "$t"),
    )
    for i, (h, (ty, *inputs)) in enumerate(ops.items()):
        xs = tuple(f"$x{n}" for n in range(len(inputs)))
        term = (h, *xs) if xs else h
        req = ("inspect", "$c", term)
        if xs:
            rule("parts" + str(i), [req], *(("inspect", "$c", x) for x in xs))
        guard = [req, *(("well-formed", "$c", x, t) for x, t in zip(xs, inputs))]
        if h == op:
            if not splits:
                continue
            induction_param = [x for x, _ in params].index(splits[0])
            guard.append(("child-field", "$c", xs[induction_param]))
        rule("sort" + str(i), guard, ("well-formed", "$c", term, ty))
    rule(
        "seal-clause",
        [("candidate", "$c", "$id", "$t"), ("well-formed", "$c", "$t", dest)],
        ("body", "$c", "$t"),
        ("case-done", "$c"),
    )
    paths = []

    def cases(scope, pending, env, locals_, smaller):
        if not pending:
            atoms.append(("reduce-body", scope, (op, *(env.get(x, x) for x, _ in params))))
            atoms.extend(("field", scope, x, s) for x, s in locals_.items())
            atoms.extend(("child-field", scope, x) for x in smaller)
            paths.append(scope)
            return scope
        k, *rest = pending
        sort = dict(params)[k]
        atoms.append(("split-on", scope, sort))
        result = []
        for h, fields in theory.data[sort]:
            args = tuple(f"{k}part{i}" for i in range(len(fields)))
            locals2 = {x: s for x, s in locals_.items() if x != k}
            locals2.update(zip(args, fields))
            sm = smaller | {x for x, s in zip(args, fields) if s == sort and k == splits[0]}
            val = (h, *args) if args else h
            result.append((h, args, cases(("child", scope, h), rest, {**env, k: val}, locals2, sm)))
        return Case(k, result)

    tree = cases("definition", splits, {}, dict(params), set())
    if alter:
        atoms = alter(atoms)
    fs, _ = native(atoms, work, [HERE / "algebra.tcalc"])
    if ("case-done", "definition") not in fs:
        raise ValueError(f"{name}: uncovered or ill-founded definition")
    bodies = {}
    for path in paths:
        choices = [a for a in fs if a[:2] == ("candidate", path)]
        if len(choices) != 1:
            raise ValueError(f"{name}: overlapping definition branches")
        _, _, _, t = choices[0]
        if ("body", path, t) not in fs:
            raise ValueError("unchecked branch body")
        bodies[path] = t
    return tree, bodies


def contains(t, head):
    return isinstance(t, tuple) and (t[0] == head or any(contains(c, head) for c in t[1:]))


def rocq_definition(ch, form, work):
    _, name, op, params, dest, splits = form
    tree, results = checked_program(form, work)
    n = "CourseBody_" + name
    ren = {
        "zero": "O",
        "s": "S",
        "append": "app",
        "len": "length",
        "rev": "rev'",
        "not": "negb",
        "some": "Some",
        "none": "None",
        "bit-equality": "@eq bool",
        "istrue": "is_true",
    }
    ren[op] = n

    def render(t):
        if isinstance(t, str):
            return ren.get(t, t)
        return "(" + " ".join(render(x) for x in t) + ")"

    def emit(t):
        if not isinstance(t, Case):
            return render(results[t])
        arms = []
        for h, xs, child in t.alternatives:
            head = ren.get(h, h)
            arms.append("| " + " ".join([head, *xs]) + " => " + emit(child))
        return f"match {t.var} with " + " ".join(arms) + " end"

    sorts = {
        "Nat": "nat",
        "Bool": "bool",
        "List": "list A",
        "Pair": "prod A B",
        "Option": "option A",
        "Left": "A",
        "Right": "B",
        "SumProof": "{A}+{B}",
        "Prop": "Prop",
    }
    tys = {t for _, t in params} | {dest}
    poly = (
        "{A B : Prop} "
        if "SumProof" in tys
        else "{A B : Type} "
        if "Pair" in tys
        else "{A : Type} "
        if "List" in tys
        else ""
    )
    ps = " ".join(f"({k}:{sorts[t]})" for k, t in params)
    recursive = any(contains(t, op) for t in results.values())
    if recursive:
        ps += " {struct " + splits[0] + "}"
    code = f"{'Fixpoint' if recursive else 'Definition'} {n} {poly}{ps} : {sorts[dest]} := {emit(tree)}."
    ch.compare_definition(name, code, n)
