"""Checked derived HOL connectives and optional truth-table reflection in a source-provided classical theory."""

from hol_basis import spine, phrase, dk, fire, LIB


class Unsupported(Exception):
    pass


def synthesize(typ, work, classical=None, *, source_root=False, classical_is_em=False):
    """Return a checked proof in the interpreted vocabulary, or no candidate."""
    ctx = ()
    parameters = []
    while typ[0] == "pi":
        if source_root:
            return None
        name = "w" + str(len(ctx))
        parameters.append((name, dk(phrase(typ[1], ctx))))
        ctx = (name, *ctx)
        typ = typ[2]
    h, args = spine(typ)
    if h != ("c", "hol.proof") or len(args) != 1:
        return None
    obj = args[0]
    quant = []

    def op(t):
        head, xs = spine(t)
        if head[0] == "c" and head[1].startswith("HOLBasis.") and xs:
            return head[1][9:], xs[1:]
        if head == ("c", "hol.eq") and len(xs) == 3 and xs[0] == ("c", "hol.bool"):
            return "equivalence", xs[1:]
        return None, ()

    while True:
        k, a = op(obj)
        if k != "universal" or len(a) != 1 or a[0][0] != "lam":
            break
        fun = a[0]
        dom = fun[1]
        if dom[:2] != ("ap", ("c", "hol.term")) or (
            source_root and dom[2] != ("c", "hol.bool")
        ):
            return None
        name = "w" + str(len(ctx))
        quant.append((name, dk(phrase(dom[2], ctx)), dk(phrase(fun, ctx))))
        ctx = (name, *ctx)
        obj = fun[2]
    shapes = {}
    words = {}
    ids = {}
    atoms = []

    def form(t):
        k, aa = op(t)
        if t in ids:
            return ids[t]
        if t[0] == "v" and t[1] < len(ctx):
            shape = "atom"
        elif k in ("truth", "falsity") and not aa:
            shape = k
        elif (
            k in ("conjunction", "disjunction", "implication", "equivalence")
            and len(aa) == 2
        ):
            sym = {
                "conjunction": "and",
                "disjunction": "or",
                "implication": "imp",
                "equivalence": "iff",
            }[k]
            shape = (sym, *map(form, aa))
        elif k == "negation" and len(aa) == 1:
            shape = ("not", form(aa[0]))
        elif not source_root:
            shape = "atom"
        else:
            raise Unsupported()
        p = "f" + str(len(shapes))
        ids[t] = p
        shapes[p] = shape
        words[p] = dk(phrase(t, ctx))
        if shape == "atom":
            atoms.append(p)
        return p

    try:
        g = form(obj)
    except Unsupported:
        return None

    def call(f, *xs):
        return "(" + " ".join([f, *xs]) + ")"

    def H(p):
        return call("hol.proof", words[p])

    def lam(v, a, b):
        return "(" + v + " : " + a + " => " + b + ")"

    def wrap(proof):
        for v, a, f in reversed(quant):
            proof = call("hol.forall_intro", a, f, lam(v, call("hol.term", a), proof))
        for v, a in reversed(parameters):
            proof = lam(v, a, proof)
        return proof

    fals = next((k for k, s in shapes.items() if s == "falsity"), None)
    if fals is None:
        fals = "bot"
        shapes[fals] = "falsity"
        words[fals] = "hol.false"
    original = dict(shapes)

    def decide(rules, facts):
        from lesson import HERE as CURRICULUM, native, display
        import shutil

        def surface(k):
            op = original[k]
            if op == "atom":
                return k
            if op == "truth":
                return "hol-true"
            if op == "falsity":
                return "hol-false"
            return (
                "implies" if op[0] == "imp" else op[0],
                *(surface(p) for p in op[1:]),
            )

        formula = surface(g)
        catalog = "nil"
        for atom in reversed(atoms):
            catalog = ("cell", atom, catalog)
        facts = [
            ("show", "lesson", ("valid", formula), "decide"),
            ("catalog", catalog),
            ("interpret-goal", formula, g),
            *(("prop", a) for a in atoms),
            *facts,
        ]
        store, _ = native(
            facts,
            work,
            [
                CURRICULUM / "valuations.tcalc",
                LIB / "lesson-decision.tcalc",
                LIB / rules,
            ],
        )
        accepted = [f for f in store if f[0] == "checked-decision"]
        if not accepted:
            return None
        if len(accepted) != 1:
            raise ValueError("ambiguous decision readback")
        _, decisions, derivation = accepted[0]
        if source_root:
            from decision_readback import check

            check(formula, atoms, decisions, work)
        if source_root:
            shutil.copyfile(work / "lesson.tcalc", work / "Decision.tcalc")
            (work / "Decision-tree.tcalc").write_text(display(decisions) + "\n")
            (work / "Decision-justification.tcalc").write_text(
                display(derivation) + "\n"
            )
        return derivation

    for p, s in original.items():
        if isinstance(s, tuple) and s[0] == "not":
            shapes[p] = ("imp", s[1], fals)
    requests = set()
    num = 0

    def fresh():
        nonlocal num
        num += 1
        if num > 1000:
            raise Unsupported()
        return "v" + str(num)

    def role(s, p, t):
        requests.add(("need", s, p, t))
        return t

    def search(goal, env, scope, used, depth):
        if depth > 20:
            raise Unsupported()

        def out(t, b):
            return role(scope, goal, t), b

        def extend(p, v):
            e = ("push", scope, v, p)
            requests.add(("frame", scope, v, p, e))
            return {**env, p: (role(e, p, ("use", v)), v)}, e

        # Push primitive eliminations on the evidence already in scope.
        env = env.copy()
        for k, shape in shapes.items():
            if shape == "truth":
                env.setdefault(k, (role(scope, k, "top"), "hol.true_intro"))
        changed = True
        while changed:
            changed = False
            for p, (proof, code) in list(env.items()):
                role(scope, p, proof)
                s = shapes[p]
                if isinstance(s, tuple) and s[0] == "and":
                    for child, tag, fn in zip(
                        s[1:], ("fst", "snd"), ("hol.and_elim1", "hol.and_elim2")
                    ):
                        if child not in env:
                            nt = role(scope, child, (tag, p, proof))
                            env[child] = (nt, call(fn, words[s[1]], words[s[2]], code))
                            changed = True
                if isinstance(s, tuple) and s[0] == "iff":
                    left, right = s[1:]
                    for src, dst, tag in (
                        (left, right, "forward"),
                        (right, left, "backward"),
                    ):
                        if src in env and dst not in env:
                            eq = (
                                code
                                if tag == "forward"
                                else call(
                                    "hol.SYM",
                                    "hol.bool",
                                    words[left],
                                    words[right],
                                    code,
                                )
                            )
                            hyp, obj = env[src]
                            use = role(scope, dst, (tag, p, proof, hyp))
                            env[dst] = (
                                use,
                                call("hol.EQ_MP", words[src], words[dst], eq, obj),
                            )
                            changed = True
                if (
                    isinstance(s, tuple)
                    and s[0] == "imp"
                    and s[1] in env
                    and s[2] not in env
                ):
                    t, b = env[s[1]]
                    w = role(scope, s[2], ("apply", p, proof, t))
                    env[s[2]] = (
                        w,
                        call("hol.imp_elim", words[s[1]], words[s[2]], code, b),
                    )
                    changed = True
        if goal in env:
            return out(*env[goal])
        if fals in env:
            t, b = env[fals]
            return out(("explode", fals, t), call("hol.false_elim", words[goal], b))
        shape = shapes[goal]
        if shape == "truth":
            return out("top", "hol.true_intro")
        if isinstance(shape, tuple):
            tag, a, b = shape

            def recur(p):
                return search(p, env, scope, used, depth + 1)

            def branch(h, c):
                v = fresh()
                new, e = extend(h, v)
                t, k = search(c, new, e, used, depth + 1)
                return v, t, lam(v, H(h), k)

            if tag == "and":
                l, x = recur(a)
                r, y = recur(b)
                return out(
                    ("pair", l, r), call("hol.and_intro", words[a], words[b], x, y)
                )
            if tag == "imp":
                v, t, k = branch(a, b)
                return out(
                    ("intro", v, t), call("hol.imp_intro", words[a], words[b], k)
                )
            if tag == "iff":
                v, l, x = branch(b, a)
                u, r, y = branch(a, b)
                return out(
                    ("iff", v, l, u, r), call("hol.PROP_EXT", words[a], words[b], x, y)
                )
            if tag == "or":
                for p, op, fn in [
                    (a, "left", "hol.or_intro1"),
                    (b, "right", "hol.or_intro2"),
                ]:
                    try:
                        t, k = recur(p)
                        return out((op, t), call(fn, words[a], words[b], k))
                    except Unsupported:
                        pass
        for p, (t, k) in env.items():
            shape = shapes[p]
            if (
                p in used
                or not isinstance(shape, tuple)
                or shape[0] != "imp"
                or shape[2] != goal
            ):
                continue
            try:
                arg, code = search(shape[1], env, scope, used | {p}, depth + 1)
                return out(
                    ("apply", p, t, arg),
                    call("hol.imp_elim", words[shape[1]], words[goal], k, code),
                )
            except Unsupported:
                pass
        for p, (t, k) in env.items():
            shape = shapes[p]
            if p in used or not isinstance(shape, tuple) or shape[0] != "or":
                continue
            _, a, b = shape
            v, u = fresh(), fresh()
            left, e = extend(a, v)
            right, f = extend(b, u)
            try:
                l, x = search(goal, left, e, used | {p}, depth + 1)
                r, y = search(goal, right, f, used | {p}, depth + 1)
                return out(
                    ("cases", p, t, v, l, u, r),
                    call(
                        "hol.or_elim",
                        words[a],
                        words[b],
                        words[goal],
                        k,
                        lam(v, H(a), x),
                        lam(u, H(b), y),
                    ),
                )
            except Unsupported:
                pass
        raise Unsupported()

    try:
        if source_root and classical:
            raise Unsupported()
        proof, body = search(g, {}, "root", set(), 0)
    except Unsupported:
        pass
    else:
        facts = [("formula", p, s) for p, s in shapes.items()] + sorted(
            requests, key=str
        )
        if source_root:
            if decide("nd.tcalc", facts) == proof:
                return wrap(body), "decide", "lesson 16 with constructive justification"
        else:
            world = fire(LIB / "nd.tcalc", facts, work)
            if ("valid", "root", g, proof) in world:
                return wrap(body), proof, "constructive"
    if not classical or len(atoms) > 5:
        return None
    proof = decide(
        "boolean.tcalc",
        [("formula", p, s) for p, s in original.items()] + [("classical", classical)],
    )
    if proof is None:
        return None

    def emit(t):
        if isinstance(t, str):
            return words[t] if t in words else "BoolProof." + t
        if t[0] == "bound":
            return t[2] + t[1]
        if t[0] == "cases":
            _, d, p, l, r = t
            return call(
                "BoolProof.cases",
                call("BoolProof.dneFromEM", d) if classical_is_em else d,
                words[p],
                words[g],
                lam("t" + p, H(p), emit(l)),
                lam("f" + p, call("BoolProof.neg", words[p]), emit(r)),
            )
        return call("BoolProof." + t[0], *(emit(x) for x in t[1:]))

    return (
        wrap(emit(proof)),
        ("decide" if source_root else ("decide", classical)),
        "lesson 16 decision",
    )
