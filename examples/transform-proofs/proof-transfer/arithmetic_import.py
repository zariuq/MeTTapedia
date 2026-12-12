"""Read the actual reflected Omega branch. Arithmetic and its validity are checked by Transform."""

from common import Missing


class OmegaBranch:
    def __init__(self, src, ctx):
        self.src, self.ctx = src, ctx

    def head(self, i):
        h, a = self.src.spine(i)
        term = self.src.nodes[h]
        return (term[1] if term[0] == "constant" else None), a

    def args(self, i, head):
        name, a = self.head(i)
        if name != head:
            raise Missing(
                "linear-arithmetic-certificate", f"expected {head}, encountered {name}"
            )
        return a

    def integer(self, i):
        n, a = self.head(i)
        if (
            n == "OfNat.ofNat"
            and len(a) == 3
            and self.src.constant(a[0], "Int")
            and self.src.nodes[a[1]][0] == "natural"
        ):
            inst, via = self.head(a[2])
            if inst == "instOfNat" and via == [a[1]]:
                return self.src.nodes[a[1]][1]
        if (
            n == "Neg.neg"
            and len(a) == 3
            and self.src.constant(a[0], "Int")
            and self.src.constant(a[1], "Int.instNegInt")
        ):
            return -self.integer(a[2])
        raise Missing("linear-arithmetic-certificate", "nonliteral signed coefficient")

    def vector(self, i):
        n, a = self.head(i)
        if n == "List.nil" and len(a) == 1 and self.src.constant(a[0], "Int"):
            return "nil"
        if n == "List.cons" and len(a) == 3 and self.src.constant(a[0], "Int"):
            return ("cons", str(self.integer(a[1])), self.vector(a[2]))
        raise Missing("linear-arithmetic-certificate", "nonliteral coefficient vector")

    def bounds(self, i):
        def bound(k):
            n, a = self.head(k)
            if n == "Option.none" and len(a) == 1:
                return "unbounded"
            if n == "Option.some" and len(a) == 2:
                return str(self.integer(a[1]))
            raise Missing("linear-arithmetic-certificate", "nonliteral interval")

        return ("bounds", *map(bound, self.args(i, "Lean.Omega.Constraint.mk")))

    def comparison(self, i):
        name, a = self.head(i)
        if (
            name in ("Lean.Omega.Int.ofNat_le_of_le", "Lean.Omega.Int.ofNat_lt_of_lt")
            and len(a) == 3
        ):
            return ("le" if "_le_of_le" in name else "lt", *a)
        if name == "le_of_le_of_eq":
            return self.comparison(a[-2])
        if name in (
            "Int.sub_nonneg_of_le",
            "Int.sub_one_sub_nonneg_of_lt",
            "Int.sub_nonneg.mpr",
        ):
            return self.comparison(a[-1])
        if name and name.startswith(("Int.", "Lean.Omega.Int.")) and a:
            return self.comparison(a[-1])
        raise Missing("linear-arithmetic-certificate", f"inequality premise {name}")

    def read(self, args):
        end, _, coeff, valuation, derivation = args
        start, co, vs, lower = self.args(derivation, "Lean.Omega.tidy_sat")
        ofs, weights, env, premise = self.args(
            lower, "Lean.Omega.Constraint.addInequality_sat"
        )
        rel, x, y, h = self.comparison(premise)
        sig = (
            "impossible",
            self.bounds(end),
            self.vector(coeff),
            "v" + str(valuation),
            (
                "tidy",
                self.bounds(start),
                self.vector(co),
                "v" + str(vs),
                (
                    "lower",
                    str(self.integer(ofs)),
                    self.vector(weights),
                    "v" + str(env),
                    rel,
                ),
            ),
        )
        from side_evidence import check, record

        goal = ("linear-conflict", rel)
        try:
            check(self.src.transfer.work, "omega-leaf", [sig], goal)
        except ValueError as ex:
            raise Missing("linear-arithmetic-certificate", str(ex)) from ex
        record(self.src.transfer, "omega-leaf", [sig], goal)
        from lean_terms import numeral

        slots = []

        def reify(t):
            if t == "zero":
                return ("lit", "zero")
            if isinstance(t, tuple):
                if t[0] == "plus":
                    return ("sumE", reify(t[1]), reify(t[2]))
                if t[0] == "succ":
                    return ("sumE", reify(t[1]), ("lit", ("succ", "zero")))
            if t not in slots:
                slots.append(t)
            return ("coord", numeral(slots.index(t)))

        l, r = (reify(self.src.term(v, self.ctx)) for v in (x, y))
        val = ("nil", "N")
        for t in reversed(slots):
            val = ("cons", "N", t, val)
        return (
            "affineLT" if rel == "lt" else "affineLE",
            val,
            l,
            r,
            ("refl", ("listT", "N"), ("weights", l)),
            ("refl", "N", ("offset", l)),
            self.src.term(h, self.ctx),
        )


def euclidean_branch(reader, ctx, args):
    b = OmegaBranch(reader, ctx)

    def fail(msg):
        raise Missing("linear-arithmetic-certificate", msg)

    w = reader.transfer.work
    end, _, coeff, valuation, derivation = args

    def vec(i):
        x = b.vector(i)
        out = []
        while x != "nil":
            _, a, x = x
            out.append(int(a))
        if len(out) > 2:
            fail("Euclidean coordinates exceed dividend and quotient")
        return (out + [0, 0])[:2]

    def scalar(i):
        a = b.args(i, "OfNat.ofNat")
        if not reader.constant(a[0], "Nat") or reader.nodes[a[1]][0] != "natural":
            fail("nonliteral natural")
        return reader.nodes[a[1]][1]

    def from_nat(i):
        a = b.args(i, "Nat.cast")
        if not (
            reader.constant(a[0], "Int") and reader.constant(a[1], "instNatCastInt")
        ):
            fail("noncanonical cast")
        return a[2]

    (vals,) = b.args(valuation, "Lean.Omega.Coeffs.ofList")
    _, x0, tail = b.args(vals, "List.cons")
    _, quot, tail = b.args(tail, "List.cons")
    b.args(tail, "List.nil")
    x = from_nat(x0)
    *_, num, den = b.args(quot, "HDiv.hDiv")
    if num != x0:
        fail("dividend differs in the certificate valuation")
    d = b.integer(den)
    facts = [("valuation", "n" + str(x), str(d))]
    origins = {}
    divisors = {1, d}

    def add(*xs):
        facts.append(tuple(map(str, xs)))

    def leaf(i, witness):
        name, a = b.head(witness)
        if name == "le_of_le_of_eq":
            return leaf(i, a[-2])
        if name in ("Int.add_one_le_of_lt", "Int.sub_nonneg_of_le"):
            return leaf(i, a[-1])
        if name in ("Int.lt_mul_ediv_self_add", "Int.mul_ediv_self_le"):
            if a[:2] != [x0, den]:
                fail("division lemma uses a different operand")
            form = "upper" if name == "Int.lt_mul_ediv_self_add" else "lower"
            add("origin", i, form, "n" + str(x), d)
            return
        if name in ("Lean.Omega.Int.ofNat_le_of_le", "Lean.Omega.Int.ofNat_lt_of_lt"):
            l, r, h = a
            inv, ps = b.head(h)
            if inv not in ("Nat.le_of_not_lt", "Nat.lt_of_not_le"):
                fail("comparison did not cite the source assumption")
            if inv == "Nat.lt_of_not_le" and ps[0] == x and [l, r] == [ps[1], ps[0]]:
                tag = "greater"
                k = scalar(ps[1])
            elif inv == "Nat.le_of_not_lt" and l == ps[1] and r == ps[0]:
                op, terms = b.head(r if r != x else l)
                if (
                    op == "HMod.hMod"
                    and terms[-2] == x
                    and scalar(terms[-1]) == d
                    and scalar(l) == d
                ):
                    tag = "remainder-at-least"
                    k = d
                elif (
                    op == "HDiv.hDiv"
                    and terms[-2] == x
                    and scalar(terms[-1]) == d
                    and l == x
                ):
                    tag = "quotient-at-least"
                    k = d
                else:
                    fail("unrelated quotient or remainder comparison")
            else:
                fail("source comparison endpoints differ")
            origins[tag] = (k, ps[-1])
            add("origin", i, tag, "n" + str(x), k)
            return
        fail(f"unknown arithmetic premise {name}")

    def descend(i, interval, co):
        a, z = vec(co)
        tag, low, hi = interval
        if low != "unbounded":
            add("expect", i, a, z, low)
        if hi != "unbounded":
            add("expect", i, -a, -z, -int(hi))
        name, v = b.head(i)
        if name == "Lean.Omega.Constraint.addInequality_sat":
            c, ci, ev, h = v
            if (
                ev != valuation
                or vec(ci) != [a, z]
                or low != str(-b.integer(c))
                or hi != "unbounded"
            ):
                fail("incorrect inequality endpoint")
            leaf(i, h)
        elif name == "Lean.Omega.tidy_sat":
            orig, ci, ev, h = v
            if ev != valuation:
                fail("changed valuation")
            add("normalize", i, h)
            descend(h, b.bounds(orig), ci)
        elif name == "Lean.Omega.Constraint.combine_sat'":
            u, t, ci, ev, h, j = v
            if ev != valuation or vec(ci) != [a, z]:
                fail("intersection coordinate mismatch")
            add("intersection", i, h, j)
            descend(h, b.bounds(u), ci)
            descend(j, b.bounds(t), ci)
        elif name == "Lean.Omega.combo_sat'":
            u, t, m, ci, n, cj, ev, h, j = v
            if ev != valuation:
                fail("changed valuation")
            add("combine", i, h, j, abs(b.integer(m)), abs(b.integer(n)))
            descend(h, b.bounds(u), ci)
            descend(j, b.bounds(t), cj)
        else:
            fail(f"unrecognized signed arithmetic step {name}")

    descend(derivation, b.bounds(end), coeff)
    add("close", derivation)
    m = max(divisors)
    limit = max(abs(int(k)) for f in facts if f[0] == "expect" for k in f[2:]) * max(
        1, m
    )
    facts.extend(("integer", str(n)) for n in range(-limit, limit + 1))
    facts.extend(("divisor", str(n)) for n in range(1, m + 1))
    from side_evidence import check, record

    goal = ("contradiction", str(derivation))
    try:
        check(w, "interval", facts, goal)
    except ValueError as ex:
        fail(str(ex))
    record(reader.transfer, "interval", facts, goal)
    from lean_terms import numeral

    value = reader.term(x, ctx)
    if "remainder-at-least" in origins:
        k, h = origins["remainder-at-least"]
        if k != 2:
            fail("receiver remainder witness currently covers modulus two")
        return (reader.term(h, ctx), ("remainderBoundTwo", value))
    if set(origins) == {"greater", "quotient-at-least"}:
        k, h = origins["greater"]
        denom, not_lt = origins["quotient-at-least"]
        if k < 0 or denom <= 1:
            fail("division needs a positive dividend and a divisor above one")
        return (
            reader.term(not_lt, ctx),
            (
                "quotientDecrease",
                value,
                numeral(k),
                numeral(denom - 2),
                reader.term(h, ctx),
            ),
        )
    fail("missing receiver interpretation of the interval leaves")
