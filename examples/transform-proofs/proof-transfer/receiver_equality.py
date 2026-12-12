"""Construct typed HOL receiver witnesses under the source sequent's binders."""

from hol_basis import dk, phrase, spine, shift


def candidates(typ):
    context = ()
    binders = []

    def term(t):
        return dk(phrase(t, context))

    while typ[0] == "pi":
        x = f"w{len(context)}"
        binders.append((x, term(typ[1]), None))
        context = (x, *context)
        typ = typ[2]
    head, args = spine(typ)
    if head != ("c", "hol.proof") or len(args) != 1:
        return
    goal = args[0]
    while True:
        head, args = spine(goal)
        if head != ("c", "HOLBasis.universal") or len(args) != 2 or args[1][0] != "lam":
            break
        pred = args[1]
        dom_head, dom = spine(pred[1])
        if dom_head != ("c", "hol.term") or len(dom) != 1:
            return
        x = f"w{len(context)}"
        binders.append((x, term(pred[1]), (term(dom[0]), term(pred))))
        context = (x, *context)
        goal = pred[2]
    head, args = spine(goal)
    options = []
    if head == ("c", "HOLBasis.implication") and len(args) == 3:
        inner, sides = spine(args[-1])
        if inner == head and len(sides) == 3:
            lh, ls = spine(sides[1])
            rh, rs = spine(sides[2])
            if lh == rh == ("c", "HOLBasis.existential") and len(ls) == len(rs) == 2:
                arr, outer = spine(ls[0])
                if arr == ("c", "hol.arr") and len(outer) == 2:
                    pred, shape = spine(outer[0])
                    if pred == arr and len(shape) == 2:
                        options.append(("someMono", [shape[0], ls[1], rs[1]]))
    if head == ("c", "hol.eq") and len(args) == 3:
        carrier, left, right = args
        f, xs = spine(left)
        g, ys = spine(right)
        if f == ("c", "hol.eq") and len(xs) == 3:
            if g == ("c", "HOLBasis.truth") and xs[1] == xs[2]:
                options.append(("selfTrue", xs[:2]))
            if g == f and ys == [xs[0], xs[2], xs[1]]:
                options.append(("symmetry", xs))
        if f == ("c", "HOLBasis.universal") and len(xs) == 2 and xs[1][0] == "lam":
            _, dom, under = xs[1]
            dh, da = spine(dom)
            if dh == ("c", "hol.term") and len(da) == 1 and under == shift(right, 1, 0):
                options.append(("forallConstant", [da[0], right]))
        ch, cs = spine(carrier)
        if (
            ch == ("c", "hol.arr")
            and len(cs) == 2
            and left[0] == "lam"
            and right[0] == "v"
        ):
            options.append(("eta", [*cs, right]))
        if left == right:
            options.append(("hol.REFL", [carrier, left]))
    for recipe, params in options:
        fun = recipe if "." in recipe else "EqualityProofs." + recipe
        proof = "(" + " ".join((fun, *map(term, params))) + ")"
        for x, ty, predicate in reversed(binders):
            proof = f"({x} : {ty} => {proof})"
            if predicate:
                domain, pred = predicate
                proof = f"(hol.forall_intro {domain} {pred} {proof})"
        yield proof, recipe
