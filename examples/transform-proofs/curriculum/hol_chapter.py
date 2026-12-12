"""Rebuild HOL4 theories with the native statements and receipts."""

import re
from lesson import HERE, native, roots, source_forms
from sources import COURSE, holmake
from equational_chapter import Algebra, Leaf, load, subst
from chapter_decisions import finite
from logical_chapter import RULES, check_logic
from definition_chapter import PROGRAMS, checked_program

TYPES = {"Nat": "num", "Prop": "bool", "List": "'a list", "Predicate": "'a -> bool", "Tree": "tree"}
EXTRA = (
    ("head", "lt", "2"),
    ("def", "lt-zs", ("lt", "zero", ("s", "?x")), "true"),
    ("def", "lt-ss", ("lt", ("s", "?x"), ("s", "?y")), ("lt", "?x", "?y")),
    ("data", "Tree", "leaf", ("node", "Tree", "Nat", "Tree")),
    ("head", "tsize", "1"),
    ("def", "size-leaf", ("tsize", "leaf"), "zero"),
    (
        "def",
        "size-node",
        ("tsize", ("node", "?l", "?n", "?r")),
        ("plus", ("plus", ("s", "zero"), ("tsize", "?l")), ("tsize", "?r")),
    ),
)


def term(t):
    if isinstance(t, str):
        return {
            "zero": "0",
            "nil": "[]",
            "true": "T",
            "false": "F",
            "bottom": "F",
            "leaf": "Leaf",
        }.get(t, t)
    op, *args = t
    if isinstance(op, tuple):
        return "(" + term(op) + " " + term(args[0]) + ")"
    vs = list(map(term, args))
    infix = {
        "plus": "+",
        "lt": "<",
        "append": "++",
        "cons": "::",
        "=": "=",
        "iff": "<=>",
        "or": "\\/",
        "and": "/\\",
        "implies": "==>",
    }
    if op in infix:
        return "(" + f" {infix[op]} ".join(vs) + ")"
    if op in ("forall", "fn"):
        return "(" + ("!" if op == "forall" else "\\") + vs[0] + ". " + vs[1] + ")"
    head = {
        "rev": "REVERSE",
        "len": "LENGTH",
        "s": "SUC",
        "double": "dbl",
        "node": "Node",
        "not": "~",
    }.get(op, op)
    return "(" + head + " " + " ".join(vs) + ")"


def statement(params, t):
    return (
        "!(" + ") (".join(f"{k}:{TYPES[sort]}" for k, sort in params) + "). " if params else ""
    ) + term(t)


def lcf(proof, goal, ctx, terms):
    if isinstance(proof, str):
        return f"(ASSUME “{term(ctx[proof])}”)"
    op, *args = proof

    def synth(p):
        if isinstance(p, str):
            return ctx[p]
        if p[0] in ("fst", "snd"):
            return synth(p[1])[1 if p[0] == "fst" else 2]
        if p[0] == "apply":
            f = synth(p[1])
            return subst(f[2], {f[1]: p[2]}) if f[0] == "forall" else f[2]
        raise ValueError(p)

    def sub(p, g, extra=None):
        return lcf(p, g, {**ctx, **(extra or {})}, terms)

    if op == "intro":
        k, p = args
        if goal[0] == "forall":
            g = subst(goal[2], {goal[1]: k})
            return f"(GEN “{k}:'a” {sub(p, g)})"
        _, a, b = goal
        return f"(DISCH “{term(a)}” {sub(p, b, {k: a})})"
    if op == "apply":
        f, x = args
        ty = synth(f)
        if ty[0] == "forall":
            return f"(SPEC “{term(x)}:'a” {sub(f, ty)})"
        return f"(MP {sub(f, ty)} {sub(x, ty[1])})"
    if op in ("fst", "snd"):
        return f"({'CONJUNCT1' if op == 'fst' else 'CONJUNCT2'} {sub(args[0], synth(args[0]))})"
    if op == "pair":
        return f"(CONJ {sub(args[0], goal[1])} {sub(args[1], goal[2])})"
    if op in ("inl", "inr"):
        if op == "inl":
            return f"(DISJ1 {sub(args[0], goal[1])} “{term(goal[2])}”)"
        return f"(DISJ2 “{term(goal[1])}” {sub(args[0], goal[2])})"
    if op == "either":
        p, k, a, j, b = args
        ty = synth(p)
        return f"(DISJ_CASES {sub(p, ty)} {sub(a, goal, {k: ty[1]})} {sub(b, goal, {j: ty[2]})})"
    raise ValueError(op)


def definition_receipts(src, work):
    names = []
    data = Algebra([*source_forms(HERE / "chapters/elementary-equations.tcalc"), *EXTRA]).data
    for symbol in ("dbl_def", "tsize_def"):
        m = re.search(r"^Definition " + symbol + r":.*?^End", src, re.M | re.S)
        if not m:
            continue
        spec = PROGRAMS[symbol]
        tree, bodies = checked_program(spec, work, EXTRA)
        scope_names = []
        text = []

        def canonical(t):
            if t == ("s", "zero"):
                return "1"
            return tuple(map(canonical, t)) if isinstance(t, tuple) else t

        for i, (ctor, fields, scope) in enumerate(tree.alternatives):
            pat = (ctor, *fields) if fields else ctor
            a = (spec[2], pat)
            b = canonical(bodies[scope])
            given = {h: types for _, cs in data.items() for h, types in cs}
            bind = list(zip(fields, given[ctor]))
            name = f"clause_{symbol}_{i}"
            st = statement(bind, ("=", a, b))
            text.append(
                f"Theorem {name}: {st}\nProof REPEAT GEN_TAC THEN PURE_REWRITE_TAC [{symbol}] THEN TRY REFL_TAC\nQED"
            )
            scope_names.append(name)
        # Compare all schematic clauses up to variable names. No rewriting
        # of the defined function is allowed at this comparison.
        text.append(f"""local
  fun body th = concl (SPEC_ALL th)
  fun variants (l,r) = can (match_term (body l)) (body r) andalso can (match_term (body r)) (body l)
in
  val _ = if ListPair.allEq variants (CONJUNCTS (SPEC_ALL {symbol}), [{",".join(scope_names)}])
          then () else raise Fail "definition clause inventory differs"
end;""")
        src = src[: m.end()] + "\n" + "\n".join(text) + "\n" + src[m.end() :]
        names.append(symbol)
    return src, names


def check(n, work):
    (path,) = (COURSE / "HOL").glob("HOL" + n + "_*Script.sml")
    src = path.read_text().replace(
        "open HolKernel", "open arithmeticTheory listTheory;\nopen HolKernel", 1
    )
    forms = source_forms(HERE / "chapters" / f"hol{n}.tcalc")
    eqs = [f for f in forms if f[0] == "prove"]
    c = load(eqs, work, EXTRA) if eqs else None
    helpers = []
    src, names = definition_receipts(src, work)
    for f in forms:
        tag, name, *args = f
        m = re.search(
            r"^Theorem " + re.escape(name) + r"\s*(:.*?)^Proof\s*\n.*?^QED", src, re.M | re.S
        )
        prim = re.search(r"^Theorem " + re.escape(name) + r" = (.*?);", src, re.M)
        if tag == "prove":
            params, g, _ = args
            goal = statement(params, g)
            tree = c.trees[name]

            def leaf(t):
                deps = {step.rule.name for step in [*t.left, *t.right] if step.rule.kind == "lemma"}
                defs = {step.rule.name for step in [*t.left, *t.right] if step.rule.kind == "def"}
                laws = {
                    "plus": "arithmeticTheory.ADD",
                    "append": "listTheory.APPEND",
                    "len": "listTheory.LENGTH",
                    "rev": "listTheory.REVERSE_DEF",
                    "lt": "prim_recTheory.LESS_MONO_EQ",
                    "size": "tsize_def",
                    "double": "dbl_def",
                }
                cites = sorted(
                    {"native_" + k for k in deps} | {laws[k.split("-")[0]] for k in defs}
                )
                if "lt-zs" in defs:
                    cites.append("prim_recTheory.LESS_0")
                if not params:

                    def side(start, changes):
                        receipt = f"(REFL “{term(start)}”)"
                        for move in changes:
                            eq = term(("=", move.before, move.after))
                            law = laws[move.rule.name.split("-")[0]]
                            part = f"(prove(“{eq}”, PURE_REWRITE_TAC [{law}] THEN TRY (CONV_TAC numLib.REDUCE_CONV) THEN TRY REFL_TAC))"
                            receipt = f"(TRANS {receipt} {part})"
                        return receipt

                    l = side(t.goal[1], t.left)
                    r = side(t.goal[2], t.right)
                    return f"CONV_TAC numLib.REDUCE_CONV THEN ACCEPT_TAC (CONV_RULE numLib.REDUCE_CONV (TRANS {l} (SYM {r})))"
                return (
                    "REPEAT GEN_TAC THEN PURE_ASM_REWRITE_TAC ["
                    + ",".join(cites)
                    + "] THEN TRY REFL_TAC THEN TRY (ACCEPT_TAC TRUTH)"
                )

            if isinstance(tree, Leaf):
                tac = leaf(tree)
            else:
                tac = (
                    f"Induct_on ‘{tree.var}’ THENL ["
                    + ", ".join(leaf(sub) for _, _, sub in tree.arms)
                    + "]"
                )
            tactic = ("REPEAT GEN_TAC THEN " if params else "") + "(" + tac + ")"
        elif tag == "logic":
            params, g, _ = args
            p = check_logic(f, work)
            goal = statement(params, g)
            expr = lcf(p, g, {}, params)
            # Quote free variables with their types in every local LCF call.
            for k, typ in params:
                expr = re.sub(
                    r"“([^”]*)”",
                    lambda m: "“" + re.sub(r"\b" + k + r"\b", f"({k}:{TYPES[typ]})", m[1]) + "”",
                    expr,
                )
            tactic = ("REPEAT GEN_TAC THEN " if n != "06" else "") + "ACCEPT_TAC " + expr
            if n == "06":
                goal = term(g)
        elif tag == "finite":
            keys, g, _ = args
            (plan,) = finite(g, keys, work)

            def decide(t):
                if t == "holds":
                    return "DECIDE_TAC"
                _, v, low, high = t
                return f"(Cases_on ‘{v}’ THENL [{decide(high)}, {decide(low)}])"

            goal = statement([(k, "Prop") for k in keys], g)
            tactic = "REPEAT GEN_TAC THEN " + decide(plan)
        elif tag == "even":
            val, how = args
            fs, _ = native([("prove", name, ("even", val), how)], work, [HERE / "structural.tcalc"])
            _, p = roots(fs)[name]

            def ev(t):
                return (
                    "(CONJUNCT1 ev_rules)"
                    if t == "ev0"
                    else "(MATCH_MP (CONJUNCT2 ev_rules) " + ev(t[1]) + ")"
                )

            from lean_data import numerals

            goal = "ev " + term(numerals(val))
            tactic = "ACCEPT_TAC " + ev(p)
        elif tag == "choice":
            P, x = args
            g = (P, ("choose", P))
            fs, _ = native(
                [
                    ("given", P, "Predicate"),
                    ("given", x, "Element"),
                    ("hyp", "h", (P, x)),
                    ("licensed", "choice"),
                    ("show", name, g, ("choice", "h")),
                ],
                work,
                [HERE / "more-rules.tcalc"],
            )
            _, (_, pred, var, h) = roots(fs)[name]
            goal = f"!({pred}:'a -> bool) {var}. {pred} {var} ==> {pred} (@y. {pred} y)"
            tactic = f"REPEAT GEN_TAC THEN DISCH_TAC THEN ACCEPT_TAC (SELECT_RULE (EXISTS (“?y. ({pred}:'a->bool) y”, “{var}:'a”) (ASSUME “({pred}:'a->bool) {var}”)))"
        elif tag == "primitive":
            params, g, p = args
            fs, _ = native([*(("given", k, typ) for k, typ in params), ("prove", name, g, p)], work)
            _, (_, v) = roots(fs)[name]
            goal = f"({g[1]}:num) = {g[2]}"
            tactic = f"ACCEPT_TAC (REFL “{v}:num”)"
        elif tag == "beta":
            params, g = args
            from binder_admission import admit

            admit(
                [*(("given", k, "object") for k, _ in params), ("prove", name, g, "beta")],
                work,
                RULES,
            )
            fs, _ = native(
                [*(("given", k, "object") for k, _ in params), ("prove", name, g, "beta")],
                work,
                RULES,
            )
            if ("shown", name, g) not in fs:
                raise ValueError(name)
            goal = term(g).replace("y", "(y:num)")
            tactic = f"ACCEPT_TAC (BETA_CONV “{term(g[1]).replace('y', '(y:num)')}”)"
        else:
            raise ValueError(tag)
        decl = f"Theorem native_{name}: {goal}\nProof\n {tactic}\nQED\n"
        if m:
            end = m.end()
            head = m[1].strip()
            wrap = "ACCEPT_TAC native_" + name
            if name == "arith_decide":
                wrap = "PURE_REWRITE_TAC [GSYM arithmeticTheory.ADD1] THEN ACCEPT_TAC (REWRITE_RULE [EQ_CLAUSES] native_arith_decide)"

            src = (
                src[: m.start()]
                + "\n".join(helpers)
                + decl
                + f"Theorem {name}{head}\nProof\n {wrap}\nQED"
                + src[end:]
            )
            helpers.clear()
            names.append(name)
        elif prim:
            original = prim[1]
            src = (
                src[: prim.start()]
                + decl
                + f'val _ = if aconv (concl native_{name}) (concl ({original})) andalso null (hyp native_{name}) then () else raise Fail "primitive conclusion";\nTheorem {name} = native_{name};'
                + src[prim.end() :]
            )
            names.append(name)
        else:
            helpers.append(decl)
    if helpers:
        raise ValueError("unplaced helper")
    out = work / path.name
    out.write_text(src)
    holmake([out], work / ("hol" + n))
    return names
