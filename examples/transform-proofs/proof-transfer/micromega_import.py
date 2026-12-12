"""Extract and replay the reflexive-polynomial fragment of Rocq's ZTautoChecker certificates."""

from common import Missing
from lean_terms import numeral


def read(src, parts, ctx):
    nodes = src.nodes

    def fail():
        raise Missing(
            "linear-arithmetic-certificate",
            "outside the nonnegative reflexive-polynomial fragment",
        )

    def closure(i, env=()):
        return int(i), env

    def head(c, stack=()):
        i, env = c
        op, *xs = nodes[i]
        if op == "variable":
            j = int(xs[0])
            return (
                head(env[j], stack) if j < len(env) else (("free", j - len(env)), stack)
            )
        if op == "let":
            return head(closure(xs[2], (closure(xs[1], env), *env)), stack)
        if op == "apply":
            return head(
                closure(xs[0], env), (*[closure(x, env) for x in xs[1:]], *stack)
            )
        if op == "lambda" and stack:
            return head(closure(xs[1], (stack[0], *env)), stack[1:])
        if op in ("constant", "constructor", "inductive"):
            return xs[0], stack
        return (op, xs, env), stack

    def node(c, suffix):
        h, a = head(c)
        if not isinstance(h, str) or not h.endswith(suffix):
            fail()
        return a

    def pos(c):
        k, a = head(c)
        if k.endswith("/xH"):
            return 1
        if k.endswith("/xO"):
            return 2 * pos(a[0])
        if k.endswith("/xI"):
            return 2 * pos(a[0]) + 1
        fail()

    def nat(c):
        h, a = head(c)
        if isinstance(h, str) and h.endswith("nat/nat/O"):
            return 0
        if isinstance(h, str) and h.endswith("nat/nat/S"):
            k = nat(a[0])
            return k + 1 if k is not None else None
        return None

    slots = []

    def lf(c):
        h, a = head(c)
        if isinstance(h, tuple) and h[0] == "free":
            out = ctx[h[1]]
        elif isinstance(h, str) and h in src.known:
            out = src.known[h]
        else:
            fail()
        return (out, *(lf(x) for x in a)) if a else out

    def natural(c):
        h, a = head(c)
        k = nat(c)
        if k is not None:
            return ("zvLit", numeral(k))
        if h == "Corelib.Init.Datatypes.nat/nat/S":
            return ("zvSucc", natural(a[0]))
        if h in ("Corelib.Init.Nat.add", "Stdlib.Arith.PeanoNat.Nat.add"):
            return ("zvAdd", natural(a[0]), natural(a[1]))
        term = lf(c)
        if term not in slots:
            slots.append(term)
        return ("zvVar", numeral(slots.index(term)))

    def zexpr(c):
        h, a = head(c)
        if h == "Stdlib.ZArith.BinInt.Z.add":
            return ("zvAdd", zexpr(a[0]), zexpr(a[1]))
        if h == "Stdlib.ZArith.BinInt.Z.of_nat":
            return natural(a[0])
        if isinstance(h, str) and h.endswith("/Zpos"):
            return ("zvLit", numeral(pos(a[0])))
        if isinstance(h, str) and h.endswith("/Z0"):
            return ("zvLit", "zero")
        fail()

    def poly(c):
        h, a = head(c)
        if h.endswith("/PEadd"):
            return ("plus", poly(a[-2]), poly(a[-1]))
        if h.endswith("/PEX"):
            return ("var", str(pos(a[-1])))
        if h.endswith("/PEc"):
            return ("integer", zexpr(a[-1])[1])
        fail()

    def formula(c):
        a = node(c, "GFormula/GFormula/A")
        p = node(a[-2], "Formula/Formula/Build_Formula")
        node(p[-2], "/OpEq")
        return ("equal", poly(p[-3]), poly(p[-1]))

    p, q, rewrite, proof = map(closure, parts)
    eq = node(p, "eq/eq")
    l, r = natural(eq[-2]), natural(eq[-1])
    iq = node(q, "eq/eq")
    zl, zr = zexpr(iq[-2]), zexpr(iq[-1])
    mr = node(rewrite, "ZifyClasses.mkrel")
    node(mr[-4], "ZifyClasses.mkapp2")
    node(mr[-1], "ZifyClasses.mkapp")
    f, cert, confirm, assignment = node(proof, "ZMicromega.ZTautoChecker_sound")
    node(cert, "list/list/nil")
    (cast, s, e), _ = head(confirm)
    if cast != "cast":
        fail()
    ct = node(closure(s[0], e), "eq/eq")
    node(ct[-1], "bool/bool/true")
    original, cones = node(ct[-2], "ZMicromega.ZTautoChecker")
    node(cones, "list/list/nil")
    pr = node(closure(s[1], e), "eq/eq/eq_refl")
    node(pr[-1], "bool/bool/true")
    mp = node(assignment, "VarMap.find")
    elt = node(mp[-1], "/Elt")
    v = ("one", zexpr(elt[-1]))
    formal = formula(f)
    facts = [
        ("ztauto", formal, "nil", ("confirmed", formula(original), "nil"), v),
        ("ask-polynomial", formal[1], v),
        ("zify-equality", l, r, zl, zr),
    ]
    from side_evidence import check, record

    goal = ("checked-reflection", l, r, zl)
    try:
        check(src.families.t.work, "micromega-leaf", facts, goal)
    except ValueError as ex:
        raise Missing("linear-arithmetic-certificate", str(ex)) from ex
    record(src.families.t, "micromega-leaf", facts, goal)
    env = ("nil", "N")
    for t in reversed(slots):
        env = ("cons", "N", t, env)
    return ("zvSound", env, l, r, zl, ("refl", "zView", zl), ("refl", "zView", zr))
