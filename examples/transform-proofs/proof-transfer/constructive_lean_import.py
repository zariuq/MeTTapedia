"""Constructive, source-body-preserving lowering for Lean simp Eq-Prop chains and measure unfolding."""


def _is_prop_sort(src, idx):
    node = src.nodes[idx]
    return node[0] == "sort" and src.level(node[1]) == "0"


def _is_type0(src, level):
    return src.level(level) == ["succ", "0"]


def prop_iff(src, idx, ctx):
    """Interpret a Lean Eq Prop proof term node-for-node as a constructive iffP witness."""
    head, args = src.spine(idx)
    h = src.nodes[head]
    if h[0] != "constant":
        return None
    n = h[1]
    us = [src.level(u) for u in h[2]]
    types = src.transfer.m.checker.types

    if n == "eq_self" and len(args) == 2 and us == [["succ", "0"]]:
        return ("eqSelfIff", src.term(args[0], ctx), src.term(args[1], ctx))

    if (
        n == "Std.le_refl._simp_1"
        and len(args) == 4
        and "leReflIff" in types
        and src.constant(args[0], "Nat")
        and src.constant(args[1], "instLENat")
    ):
        return ("leReflIff", src.term(args[3], ctx))

    if n == "Nat.add_left_cancel_iff._simp_1" and len(args) == 3:
        return ("addCancelIff", *(src.term(x, ctx) for x in args))

    if n in ("Eq.refl", "rfl") and len(args) == 2 and _is_prop_sort(src, args[0]):
        return ("iffRefl", src.term(args[1], ctx))

    if n == "Eq.symm" and len(args) == 4 and _is_prop_sort(src, args[0]):
        inner = prop_iff(src, args[3], ctx)
        if inner is None:
            return None
        return ("iffSym", src.term(args[1], ctx), src.term(args[2], ctx), inner)

    if n == "Eq.trans" and len(args) == 6 and _is_prop_sort(src, args[0]):
        left = prop_iff(src, args[4], ctx)
        right = prop_iff(src, args[5], ctx)
        if left is None or right is None:
            return None
        return (
            "iffTrans",
            src.term(args[1], ctx),
            src.term(args[2], ctx),
            src.term(args[3], ctx),
            left,
            right,
        )

    if (
        n == "congrArg"
        and len(args) == 6
        and _is_prop_sort(src, args[1])
        and len(us) == 2
        and _is_type0(src, us[0])
    ):
        return (
            "congIff",
            src.term(args[0], ctx),
            src.term(args[2], ctx),
            src.term(args[3], ctx),
            src.term(args[4], ctx),
            src.term(args[5], ctx),
        )

    if (
        n == "congrFun'"
        and len(args) == 6
        and _is_prop_sort(src, args[1])
        and len(us) == 2
        and _is_type0(src, us[0])
    ):
        return (
            "applyCongIff",
            src.term(args[0], ctx),
            src.term(args[2], ctx),
            src.term(args[3], ctx),
            src.term(args[4], ctx),
            src.term(args[5], ctx),
        )

    if (
        n == "congr"
        and len(args) == 8
        and _is_prop_sort(src, args[1])
        and len(us) == 2
        and _is_type0(src, us[0])
    ):
        return (
            "congrBothIff",
            src.term(args[0], ctx),
            src.term(args[2], ctx),
            src.term(args[3], ctx),
            src.term(args[4], ctx),
            src.term(args[5], ctx),
            src.term(args[6], ctx),
            src.term(args[7], ctx),
        )

    if n == "propext" and len(args) == 3:
        return src.term(args[2], ctx)

    if n == "id" and len(args) == 2:
        return prop_iff(src, args[1], ctx)

    return None


def lower_use_truth(src, args, ctx):
    """Lower of_eq_true via constructive iffP when the Prop-equality derivation is constructive."""
    if len(args) != 2:
        return None
    witness = prop_iff(src, args[1], ctx)
    if witness is None:
        return None
    return ("useTruthIff", src.term(args[0], ctx), witness)


def _all_atoms(term, out=None):
    if out is None:
        out = set()
    if isinstance(term, str):
        out.add(term)
        return out
    if isinstance(term, tuple):
        for item in term:
            _all_atoms(item, out)
    return out


def _fresh(base, used):
    name = base
    i = 0
    while name in used:
        i += 1
        name = f"{base}{i}"
    used.add(name)
    return name


def free_vars(term):
    if isinstance(term, str):
        return {term}
    if not isinstance(term, tuple) or not term:
        return set()
    head = term[0]
    if head in ("fn", "forall") and len(term) == 3 and isinstance(term[1], tuple):
        bound = set()
        out = set()
        for v, ty in term[1]:
            out |= free_vars(ty) - bound
            bound.add(v)
        out |= free_vars(term[2]) - bound
        return out
    if head == "let-value" and len(term) == 5:
        _, v, ty, val, body = term
        return free_vars(ty) | free_vars(val) | (free_vars(body) - {v})
    if head == "intro" and len(term) == 3 and isinstance(term[1], tuple):
        return free_vars(term[2]) - set(term[1])
    out = set()
    for part in term:
        out |= free_vars(part)
    return out


def subst(term, var, repl, used=None):
    if isinstance(term, str):
        return repl if term == var else term
    if not isinstance(term, tuple) or not term:
        return term
    if used is None:
        used = _all_atoms(term) | _all_atoms(repl) | {var}
    repl_fv = free_vars(repl)
    head = term[0]
    if head in ("fn", "forall") and len(term) == 3 and isinstance(term[1], tuple):
        binders = list(term[1])
        body = term[2]
        new_binders = []
        shadowed = False
        for idx, (v, ty) in enumerate(binders):
            new_ty = ty if shadowed else subst(ty, var, repl, used)
            if v == var:
                new_binders.append((v, new_ty))
                shadowed = True
            elif not shadowed and v in repl_fv:
                fresh_v = _fresh(v + "_", used)
                new_binders.append((fresh_v, new_ty))
                rest_binders = tuple(binders[idx + 1 :])
                renamed_tail = subst((head, rest_binders, body), v, fresh_v, used)
                binders[idx + 1 :] = list(renamed_tail[1])
                body = renamed_tail[2]
            else:
                new_binders.append((v, new_ty))
        new_body = body if shadowed else subst(body, var, repl, used)
        return (head, tuple(new_binders), new_body)
    if head == "let-value" and len(term) == 5:
        _, v, ty, val, body = term
        new_ty = subst(ty, var, repl, used)
        new_val = subst(val, var, repl, used)
        if v == var:
            return ("let-value", v, new_ty, new_val, body)
        if v in repl_fv:
            fresh_v = _fresh(v + "_", used)
            body = subst(body, v, fresh_v, used)
            v = fresh_v
        return ("let-value", v, new_ty, new_val, subst(body, var, repl, used))
    if head == "intro" and len(term) == 3 and isinstance(term[1], tuple):
        names = list(term[1])
        body = term[2]
        if var in names:
            return term
        new_names = []
        for v in names:
            if v in repl_fv:
                fresh_v = _fresh(v + "_", used)
                body = subst(body, v, fresh_v, used)
                new_names.append(fresh_v)
            else:
                new_names.append(v)
        return ("intro", tuple(new_names), subst(body, var, repl, used))
    return tuple(subst(part, var, repl, used) for part in term)


def _apply_motive(M, arg):
    if (
        isinstance(M, tuple)
        and M[0] == "fn"
        and len(M) == 3
        and len(M[1]) == 1
        and M[1][0][0] not in free_vars(M[2])
    ):
        return M[2]
    return (M, arg)


def _unpack_step(f):
    if not (isinstance(f, tuple) and f[0] == "fn" and len(f) == 3):
        return None
    binders, body = f[1], f[2]
    if len(binders) == 2:
        return binders[0][0], binders[1][0], body
    if (
        len(binders) == 1
        and isinstance(body, tuple)
        and body[0] == "fn"
        and len(body) == 3
        and len(body[1]) == 1
    ):
        return binders[0][0], body[1][0][0], body[2]
    return None


def _collect_rec_calls(expr, rec_var):
    """Collect non-binder-crossing calls (rec_var, arg, prf); return None if rec_var appears elsewhere."""
    calls = []

    def walk(t):
        if isinstance(t, str):
            return t != rec_var
        if not isinstance(t, tuple) or not t:
            return True
        if t[0] in ("fn", "forall", "let-value", "intro"):
            return rec_var not in free_vars(t)
        if t[0] == rec_var:
            if (
                len(t) == 3
                and rec_var not in free_vars(t[1])
                and rec_var not in free_vars(t[2])
            ):
                calls.append((t[1], t[2]))
                return True
            return False
        return all(walk(part) for part in t)

    if not walk(expr) or not calls:
        return None
    return calls


def _replace_rec_calls(expr, rec_var, replacement_for_index):
    counter = [0]

    def walk(t):
        if not isinstance(t, tuple) or not t:
            return t
        if t[0] in ("fn", "forall", "let-value", "intro"):
            return t
        if t[0] == rec_var and len(t) == 3:
            idx = counter[0]
            counter[0] += 1
            return replacement_for_index(idx, t[1], t[2])
        return tuple(walk(part) for part in t)

    return walk(expr)


def build_rec_ext(A, M, m, f):
    """Synthesize a constructive Transform term inhabiting recExt A M m f from the actual step body f."""
    unpacked = _unpack_step(f)
    if unpacked is None:
        return None
    a_var, rec_var, raw_body = unpacked
    used = _all_atoms((A, M, m, f))
    extA = _fresh("extA", used)
    extG = _fresh("extG", used)
    extK = _fresh("extK", used)
    extSame = _fresh("extSame", used)
    extY = _fresh("extY", used)
    extP = _fresh("extP", used)
    extR = _fresh("extR", used)

    bodyA = raw_body if a_var == rec_var else subst(raw_body, a_var, extA, used)

    def prove(expr, res_ty):
        if rec_var not in free_vars(expr):
            return ("refl", res_ty, expr)
        if (
            isinstance(expr, tuple)
            and len(expr) == 3
            and expr[0] == rec_var
            and rec_var not in free_vars(expr[1])
            and rec_var not in free_vars(expr[2])
        ):
            return (extSame, expr[1], expr[2])
        if (
            isinstance(expr, tuple)
            and len(expr) == 6
            and expr[0] == "dependentIf"
            and rec_var not in free_vars(expr[1])
            and rec_var not in free_vars(expr[2])
            and rec_var not in free_vars(expr[3])
        ):
            _, R, P, d, t_fn, e_fn = expr
            if (
                isinstance(t_fn, tuple)
                and t_fn[0] == "fn"
                and len(t_fn[1]) == 1
                and isinstance(e_fn, tuple)
                and e_fn[0] == "fn"
                and len(e_fn[1]) == 1
            ):
                (h1, T1), tb = t_fn[1][0], t_fn[2]
                (h2, T2), eb = e_fn[1][0], e_fn[2]
                t1 = ("fn", ((h1, T1),), tb if h1 == rec_var else subst(tb, rec_var, extG, used))
                t2 = ("fn", ((h1, T1),), tb if h1 == rec_var else subst(tb, rec_var, extK, used))
                e1 = ("fn", ((h2, T2),), eb if h2 == rec_var else subst(eb, rec_var, extG, used))
                e2 = ("fn", ((h2, T2),), eb if h2 == rec_var else subst(eb, rec_var, extK, used))
                ht_body = ("refl", R, tb) if h1 == rec_var else prove(tb, R)
                he_body = ("refl", R, eb) if h2 == rec_var else prove(eb, R)
                if ht_body is None or he_body is None:
                    return None
                return (
                    "dependentIfCong",
                    R,
                    P,
                    d,
                    t1,
                    t2,
                    e1,
                    e2,
                    ("fn", ((h1, T1),), ht_body),
                    ("fn", ((h2, T2),), he_body),
                )
        calls = _collect_rec_calls(expr, rec_var)
        if calls is None:
            return None
        acc = None
        lhs = _replace_rec_calls(expr, rec_var, lambda _i, arg, prf: (extG, arg, prf))
        for step_idx, (arg_i, prf_i) in enumerate(calls):
            call_ty = _apply_motive(M, arg_i)
            ctx_body = _replace_rec_calls(
                expr,
                rec_var,
                lambda j, arg, prf: (extK, arg, prf)
                if j < step_idx
                else extR
                if j == step_idx
                else (extG, arg, prf),
            )
            step = (
                "cong",
                call_ty,
                res_ty,
                (extG, arg_i, prf_i),
                (extK, arg_i, prf_i),
                ("fn", ((extR, call_ty),), ctx_body),
                (extSame, arg_i, prf_i),
            )
            if acc is None:
                acc = step
            else:
                mid = _replace_rec_calls(
                    expr,
                    rec_var,
                    lambda j, arg, prf: (extK, arg, prf)
                    if j < step_idx
                    else (extG, arg, prf),
                )
                rhs = _replace_rec_calls(
                    expr,
                    rec_var,
                    lambda j, arg, prf: (extK, arg, prf)
                    if j <= step_idx
                    else (extG, arg, prf),
                )
                acc = ("trans", res_ty, lhs, mid, rhs, acc, step)
        return acc

    res_ty = _apply_motive(M, extA)
    proof = prove(bodyA, res_ty)
    if proof is None:
        return None
    rec_dom = (
        "forall",
        ((extY, A), (extP, ("lessN", (m, extY), (m, extA)))),
        _apply_motive(M, extY),
    )
    same_ty = (
        "forall",
        ((extY, A), (extP, ("lessN", (m, extY), (m, extA)))),
        ("eq", _apply_motive(M, extY), (extG, extY, extP), (extK, extY, extP)),
    )
    return (
        "fn",
        ((extA, A), (extG, rec_dom), (extK, rec_dom), (extSame, same_ty)),
        proof,
    )


def lower_unfold_measure(src, args, ctx):
    """Lower WellFounded.Nat.fix_eq via constructive unfoldMeasureExt when recExt can be witnessed."""
    if len(args) != 5:
        return None
    A, M, m, f, x = (src.term(a, ctx) for a in args)
    ext = build_rec_ext(A, M, m, f)
    if ext is None:
        return None
    return ("unfoldMeasureExt", A, M, m, f, ext, x)


def lower_left_if(src, args, ctx):
    """Lower dite_eq_left_of_eq_true via constructive leftIfIff when h and branch irrelevance are constructive."""
    if len(args) != 6:
        return None
    h_iff = prop_iff(src, args[5], ctx)
    if h_iff is None:
        return None
    A, P, d, t, e = (src.term(a, ctx) for a in args[:5])
    used = _all_atoms((A, P, d, t, e, h_iff))
    p = _fresh("p", used)
    q = _fresh("q", used)
    if (
        isinstance(t, tuple)
        and t[0] == "fn"
        and len(t) == 3
        and len(t[1]) == 1
        and t[1][0][0] not in free_vars(t[2])
    ):
        ext = ("fn", ((p, P), (q, P)), ("refl", A, t[2]))
    elif isinstance(P, tuple) and len(P) == 3 and P[0] == "leNat":
        ext = (
            "fn",
            ((p, P), (q, P)),
            ("congP", P, A, p, q, t, ("leUnique", P[1], P[2], p, q)),
        )
    else:
        return None
    return ("leftIfIff", A, P, d, t, e, h_iff, ext)
