"""Goal-directed proof spellings. Every expansion goes back through ordinary typed application."""


def closing_refl(goal, rule):
    head, witness = rule
    if isinstance(goal, tuple) and goal[0] == "forall":
        return ("intro", tuple(x for x, _ in goal[1]), closing_refl(goal[2], rule))
    if not isinstance(goal, tuple) or goal[0] != head or len(goal) < 3:
        raise ValueError("refl needs an equality as its goal")
    # Either endpoint yields the same proof after conversion. The receiver checks the choice.
    return (witness, *goal[1:-2], min(goal[-2:], key=lambda t: len(str(t))))


def assume(names, body, goal, rule):
    if not names:
        return body
    proof, imp, intro = rule
    if not (
        isinstance(goal, tuple)
        and goal[0] == proof
        and isinstance(goal[1], tuple)
        and goal[1][0] == imp
    ):
        raise ValueError("assumption requires an implication")
    _, a, b = goal[1]
    return (
        intro,
        a,
        b,
        ("intro", (names[0],), assume(names[1:], body, (proof, b), rule)),
    )


def free_name(prefix, ctx, terms):
    atoms = set(ctx)

    def visit(t):
        if isinstance(t, str):
            atoms.add(t)
        else:
            for x in t:
                visit(x)

    visit(terms)
    while prefix in atoms:
        prefix += "_"
    return prefix


def walk(steps, ctx):
    if not steps:
        raise ValueError("empty equality path")
    pred = free_name("property", ctx, steps)
    initial = free_name("evidence", ctx, steps)
    h = initial
    for step in steps:
        if step[0] == "under":
            _, (v,), expr, step = step
            motive = ("intro", (v,), (pred, expr))
        else:
            motive = pred
        h = (step, motive, h)
    return ("intro", (pred, initial), h)


def local_expression(t, ctx):
    if t[0] == "const":
        if isinstance(t[1], str):
            return t[1]
        for name, (obj, _) in reversed(list(ctx.items())):
            if obj == t:
                return name
        raise ValueError("an endpoint escaped its local scope")
    if t[0] == "app":
        return (local_expression(t[1], ctx), local_expression(t[2], ctx))
    raise ValueError(
        "an endpoint for the reverse notation must be an application or a variable"
    )


def surface(t, ctx, names=(), domains=None):
    """Print an inferred type back into the local telescope for independent formation."""
    if t[0] == "var":
        return names[int(t[1])]
    if t[0] == "const":
        return local_expression(t, ctx)
    if t[0] == "app":
        return (surface(t[1], ctx, names, domains), surface(t[2], ctx, names, domains))
    v = free_name("bound", ctx, names)
    if t[0] == "pi":
        return (
            "forall",
            ((v, surface(t[1], ctx, names, domains)),),
            surface(t[2][1], ctx, (v, *names), domains),
        )
    if t[0] == "lam":
        b = surface(t[1], ctx, (v, *names), domains)
        hint = (
            surface(domains[t], ctx, names, domains)
            if domains and t in domains
            else None
        )
        return ("inferred-lambda", v, hint, b)
    raise ValueError(t)
