"""Execute source HOL definition clauses on Transform and read the same steps back into HOL4."""

import json, re
from hol_compression import fit, LIB
from lesson import display, parse, CETTA
from sources import COURSE, run


def normalization_steps(trace):
    if trace[0] == "reduce":
        return (
            normalization_steps(trace[1])
            + [((), trace[2])]
            + normalization_steps(trace[3])
        )
    if trace[0] != "arguments":
        raise ValueError("malformed normalization witness")
    result = []
    children = trace[1:]
    for j, child in enumerate(children):
        place = ("fn",) * (len(children) - 1 - j) + ("arg",)
        result.extend(
            ((*place, *path), label) for path, label in normalization_steps(child)
        )
    return result


def native_normalize(start, end, clauses, work):
    """Compile the source signature and oriented equations; obtain every redex from Transform."""

    def spine(t):
        values = []
        while isinstance(t, tuple) and t[0] == "ap":
            values.append(t[2])
            t = t[1]
        return t, values[::-1]

    def apply(head, args):
        for arg in args:
            head = ("ap", head, arg)
        return head

    shapes = set()

    def visit(t):
        h, xs = spine(t)
        if not h.startswith("$"):
            shapes.add((h, len(xs)))
        for x in xs:
            visit(x)

    visit(start)
    visit(end)
    defined = set()
    for _, l, r in clauses:
        visit(l)
        visit(r)
        defined.add(spine(l)[0])
    rules = []
    for j, (h, arity) in enumerate(sorted(shapes)):
        xs = ["$x" + str(i) for i in range(arity)]
        vs = ["$v" + str(i) for i in range(arity)]
        ps = ["$p" + str(i) for i in range(arity)]
        obj = apply(h, xs)
        value = apply(h, vs)
        args = ("arguments", *ps)
        if xs:
            rules.append(
                (
                    "rule",
                    "children" + str(j),
                    ("read", ("demand", obj)),
                    ("make", *(("demand", x) for x in xs)),
                )
            )
        rules.append(
            (
                "rule",
                "children-ready" + str(j),
                (
                    "read",
                    ("demand", obj),
                    *(("value", x, v, p) for x, v, p in zip(xs, vs, ps)),
                ),
                ("make", ("prepared" if h in defined else "value", obj, value, args)),
            )
        )
    for k, l, r in clauses:
        rules.append(
            (
                "rule",
                "apply-" + k,
                ("read", ("prepared", "$old", l, "$p")),
                ("make", ("continue", "$old", r, "$p", k), ("demand", r)),
            )
        )
    path = work / "normalize.tcalc"
    path.write_text(
        (LIB / "normalize.tcalc").read_text()
        + "\n"
        + "\n".join(map(display, [*rules, ("evaluate", start, end)]))
        + "\n"
    )
    output = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", path],
        work,
    ).splitlines()
    (store,) = (parse(s) for s in output if s.startswith("(outcome "))
    found = [f[1] for f in store if f[0] == "normal-form"]
    if len(found) != 1 or "(finished true)" not in output[-1]:
        raise ValueError("recursive normalization did not produce one checked run")

    (work / "normalization-witness.tcalc").write_text(display(found[0]) + "\n")
    return normalization_steps(found[0])


def prepare_programs(session, source):
    equations = (LIB / "equations.sml").read_text()
    utilities, evaluator = equations.split("val (begin_term, end_term)", 1)
    induction = (LIB / "induction.sml").read_text()
    facts, body = induction.split("val (eval_goals,complete_eval)", 1)
    body = body.replace(
        "val standard_eqs = List.concat (map factsOf eval_library);", ""
    )
    (LIB / "horn.sml").read_text()
    session.exec(
        utilities
        + facts
        + "\nfun setupEvaluation source_result = let val (begin_term, end_term)"
        + evaluator
        + " in (dump_eqs,replay_eval) end;\n"
        + "fun setupBranches source_result eval_tactic standard_eqs = let val (eval_goals,complete_eval)"
        + body
        + " in (describe,replay_branches) end;\n"
    )
    # Keep cut premises with their original proofs. CourseLogging prints the actual
    # primitive derivation once; an article can only reuse a previously checked entry.
    basic = [
        "arithmeticTheory.ADD_CLAUSES",
        "prim_recTheory.LESS_SUC_REFL",
        "arithmeticTheory.ADD",
    ]
    if re.search(r"\bInduct\b", source):
        basic += [
            "numTheory.INDUCTION",
            "listTheory.list_INDUCT",
            "listTheory.APPEND",
            "listTheory.LENGTH",
            "listTheory.REVERSE_DEF",
            "listTheory.REVERSE_APPEND",
            "listTheory.APPEND_NIL",
        ]
    if re.search(r"\brw\s*\[\s*\w", source):
        basic += [
            "arithmeticTheory.ADD_ASSOC",
            "GSYM arithmeticTheory.ADD_ASSOC",
            "arithmeticTheory.ADD_COMM",
        ]
    basic.extend(re.findall(r"(?m)^Definition +([A-Za-z_][\w']*)\s*:", source))
    # Reading an additional clause still requires a citation in the actual source tactic.
    expr = ",".join(basic)
    session.exec(
        "val courseRules=["
        + expr
        + "]; val courseFacts=map (fn t => (t,factsOf t)) courseRules;\n"
        "fun preparedFacts t=case List.find (fn (u,_) => PolyML.pointerEq(u,t)) courseFacts of SOME(_,rs)=>rs | NONE=>factsOf t;"
    )
    return "courseRules @ List.concat(map #2 courseFacts) @ List.tabulate(10,fn i => unary (numSyntax.mk_numeral (Arbnum.fromInt i)))"


def publish(session, command, directory, shared):
    session.exec(command)
    (article,) = session.emit(["computed_result"], directory / "readback")
    shared["article-session"].check(article, directory / "Eval.dk")


def evaluation(path, name, work, holdir, shared):
    source = COURSE / path
    pattern = r"\bTheorem\s+" + re.escape(name) + r"\s*:.*?\bProof\s+EVAL_TAC\s+QED"
    if not re.search(
        pattern.replace(".*?", r"(?:(?!\b(?:Proof|QED)\b)[\s\S])*"), source.read_text()
    ):
        return None
    d = work / "evaluation"
    d.mkdir()
    d / source.name
    dump = d / "equations.tcalc"
    orig = source.read_text()
    re.search(r"val _\s*=\s*export_theory\s*\(\s*\)", orig)
    pre = "val (dump_eqs,replay_eval)=setupEvaluation " + name + ";\n"
    session = shared["source-session"]
    session.exec(
        pre
        + "\nval stream=TextIO.openOut "
        + json.dumps(str(dump))
        + "; val _=dump_eqs stream; val _=TextIO.closeOut stream;"
    )
    fs = [parse(l) for l in dump.read_text().splitlines()]
    (_, start, end), *eqs = fs
    cs = [(k, l, r) for _, k, l, r in eqs]
    if "rulec" in shared:
        from compiled_normalization import compile_trace

        trace, times = compile_trace(
            start,
            end,
            cs,
            d,
            shared["rulec"],
            shared["rulec_runtime"],
            shared["rulec_images"],
        )
        (d / "compiled-times.json").write_text(json.dumps(times, indent=2) + "\n")
        (d / "normalization-witness.tcalc").write_text(display(trace) + "\n")
        steps = normalization_steps(trace)
    else:
        steps = native_normalize(start, end, cs, d)
    native_trace(start, end, steps, cs, d, "reduction")
    spec = (
        "["
        + ",".join(
            "(["
            + ",".join("true" if x == "arg" else "false" for x in ps)
            + "],"
            + k[1:]
            + ")"
            for ps, k in steps
        )
        + "]"
    )
    publish(session, "val computed_result = replay_eval " + spec + ";", d, shared)
    return "evaluate", len(steps)


def branch_plan(left, right, clauses):
    from collections import deque

    def insert(t, env):
        if isinstance(t, str):
            return env[t] if t.startswith("$") else t
        return tuple(insert(x, env) for x in t)

    def neighbors(t, parents=()):
        for k, l, r in clauses:
            env = {}
            if fit(l, t, env):
                try:
                    u = insert(r, env)
                except KeyError:
                    continue
                if u != t:
                    yield ((parents, k), u)
        if isinstance(t, tuple):
            for i, op in ((1, "fn"), (2, "arg")):
                for st, u in neighbors(t[i], (*parents, op)):
                    yield st, ("ap", u, t[2]) if i == 1 else ("ap", t[1], u)

    if left == right:
        return [], [], left
    # Search for a common reduct. Every proposed step is replayed against the source clause.
    sides = [{left: None}, {right: None}]
    qs = [deque([left]), deque([right])]
    bound = 2 * max(len(display(left)), len(display(right))) + 200

    def path(i, t):
        out = []
        while sides[i][t] is not None:
            t, st = sides[i][t]
            out.append(st)
        return out[::-1]

    while any(qs) and sum(map(len, sides)) < 30000:
        for i in (0, 1):
            if not qs[i]:
                continue
            base = qs[i].popleft()
            for st, t in neighbors(base):
                if t in sides[i] or len(display(t)) > bound:
                    continue
                sides[i][t] = (base, st)
                if t in sides[1 - i]:
                    return path(0, t), path(1, t), t
                qs[i].append(t)
    return None


def native_trace(term, end, steps, clauses, work, label):
    module = work / (label + ".tcalc")
    program = (LIB / "rewriting.tcalc").read_text() + "\n"
    for k, l, r in clauses:
        if isinstance(l, str) and l.startswith("$"):
            continue
        program += (
            display(
                (
                    "rule",
                    "apply-" + k,
                    ("take", ("focus", l, "nil", k, "$ctx", "$more")),
                    ("make", ("back", r, "$ctx", "$more")),
                )
            )
            + "\n"
        )
    code = "nil"
    for ps, k in reversed(steps):
        place = "nil"
        for port in reversed(ps):
            place = (port, place)
        code = ("seq", place, k, code)
    module.write_text(
        program + display(("run", term, code)) + "\n" + display(("target", end)) + "\n"
    )
    out = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", module],
        work,
    ).splitlines()
    (store,) = (parse(s) for s in out if s.startswith("(outcome "))
    if ("computed", end) not in store or "(finished true)" not in out[-1]:
        raise ValueError("invalid contextual rewrite")
    return code


def induction_or_rewrite(path, name, work, holdir, shared):
    source = COURSE / path
    orig = source.read_text()
    m = re.search(
        r"\bTheorem\s+"
        + re.escape(name)
        + r"\s*:(?:(?!\b(?:Proof|QED)\b)[\s\S])*?\bProof\s*(.*?)\s*QED",
        orig,
        re.S,
    )
    if not m:
        return None
    tactic = m[1].strip()
    if not re.fullmatch(
        r"(?:Induct\s*>>\s*)?(?:rw|simp)\s*\[\s*(?:\w+(?:\s*,\s*\w+)*)?\s*\]|decide_tac",
        tactic,
    ):
        return None
    # Propositional tactics use the independent logic receipt.
    induction = tactic.startswith("Induct")
    d = work / "rewrite-cases"
    d.mkdir()
    d / source.name
    dump = d / "cases.tcalc"
    re.search(r"val _\s*=\s*export_theory\s*\(\s*\)", orig)
    (LIB / "equations.sml").read_text().split("fun clauses theorem")[0]
    extra = (
        re.findall(
            r"\b[A-Za-z][A-Za-z0-9_]*\b", tactic.partition("[")[2].partition("]")[0]
        )
        if "[" in tactic
        else []
    )
    laws = ["arithmeticTheory.ADD_CLAUSES", *extra]
    if induction:
        laws += [
            "listTheory.APPEND",
            "listTheory.LENGTH",
            "listTheory.REVERSE_DEF",
            "listTheory.REVERSE_APPEND",
            "listTheory.APPEND_NIL",
        ]
    if tactic == "decide_tac":
        laws += ["prim_recTheory.LESS_SUC_REFL"]
    if extra:
        laws += [
            "arithmeticTheory.ADD_ASSOC",
            "GSYM arithmeticTheory.ADD_ASSOC",
            "arithmeticTheory.ADD_COMM",
        ]
    pre = (
        "val (describe,replay_branches)=setupBranches "
        + name
        + " ("
        + ("Induct THEN " if induction else "")
        + "REPEAT GEN_TAC) (List.concat(map preparedFacts ["
        + ",".join(laws)
        + "]));\n"
    )
    session = shared["source-session"]
    session.exec(
        pre
        + "\nval stream=TextIO.openOut "
        + json.dumps(str(dump))
        + "; val _=describe stream; val _=TextIO.closeOut stream;"
    )
    fs = [parse(l) for l in dump.read_text().splitlines()]
    scripts = []
    receipts = []
    total = 0
    arithmetic = False

    def script(st):
        return (
            "["
            + ",".join(
                "(["
                + ",".join("true" if x == "arg" else "false" for x in ps)
                + "],"
                + k[1:]
                + ")"
                for ps, k in st
            )
            + "]"
        )

    for _, i, l, r in (f for f in fs if f[0] == "goal"):
        cs = [
            (k, a, b) for h, j, k, a, b in (f for f in fs if f[0] == "clause") if i == j
        ]
        if not induction:
            from hol_sums import check as coefficients

            arithmetic = coefficients(l, r, cs, d)
        route = branch_plan(l, r, cs)
        if route is None:
            return None
        a, b, common = route
        la = native_trace(l, common, a, cs, d, i + "-left")
        lb = native_trace(r, common, b, cs, d, i + "-right")
        scripts.append("(" + script(a) + "," + script(b) + ")")
        receipts.append(("case", la, lb))
        total += len(a) + len(b)
    publish(
        session,
        "val computed_result = replay_branches [" + ",".join(scripts) + "];",
        d,
        shared,
    )
    return (
        (
            "normalize"
            if arithmetic
            else ("induct" if induction else "rewrite", *receipts)
        ),
        total,
        d,
    )


def horn(path, name, work, holdir, shared):
    source = COURSE / path
    orig = source.read_text()
    m = re.search(
        r"\bTheorem\s+"
        + re.escape(name)
        + r"\s*:(?:(?!\b(?:Proof|QED)\b)[\s\S])*?\bProof\s*metis_tac\[([^\]]*)\]\s*QED",
        orig,
    )
    if not m:
        return None
    symbols = [s.strip() for s in m[1].split(",") if s.strip()]
    if any(not re.fullmatch(r"[A-Za-z_][\w.']*", s) for s in symbols):
        return None
    d = work / "horn"
    d.mkdir()
    d / source.name
    dump = d / "clauses.tcalc"
    re.search(r"val _\s*=\s*export_theory\s*\(\s*\)", orig)
    pre = (
        "\nval source_result="
        + name
        + "; val horn_library=["
        + ",".join(symbols)
        + "];\n"
        + (LIB / "equations.sml").read_text().split("fun clauses theorem")[0]
        + (LIB / "horn.sml").read_text()
    )

    session = shared["source-session"]
    session.exec(
        pre
        + "\nval stream=TextIO.openOut "
        + json.dumps(str(dump))
        + "; val _=hornDump stream; val _=TextIO.closeOut stream;"
    )
    fs = [parse(l) for l in dump.read_text().splitlines()]
    (_, goal), *rules = fs
    from hol_compression import fit

    def inst(t, s):
        if isinstance(t, str):
            return s.get(t, t)
        return tuple(inst(x, s) for x in t)

    def vars(t):
        if isinstance(t, str):
            return {t} if t.startswith("$") else set()
        return set().union(*(vars(x) for x in t))

    # Variables absent from a head can still be fixed by its premise. The
    # proposer enumerates actual subterms; the firing checks the whole instance.
    pieces = set()

    def collect(t):
        pieces.add(t)
        if isinstance(t, tuple):
            for x in t[1:]:
                collect(x)

    collect(goal)
    for _, _, ps, c in rules:
        if not ps and not vars(c):
            collect(c)
    from itertools import product

    plan = []
    cache = {}

    def solve(g, going):
        if g in cache:
            return cache[g]
        if g in going or len(going) > 10:
            return
        for _, k, ps, c in rules:
            s = {}
            if not fit(c, g, s):
                continue
            extra = sorted(vars(ps) - s.keys())
            if len(extra) > 1:
                continue
            for values in product(pieces, repeat=len(extra)):
                env = {**s, **dict(zip(extra, values))}
                children = [solve(inst(p, env), going | {g}) for p in ps]
                if all(children):
                    term = (k, *children)
                    cache[g] = term
                    plan.append(("try", g, term, *(inst(p, env) for p in ps)))
                    return term

    witness = solve(goal, set())
    if not witness:
        return None
    module = d / "horn-run.tcalc"
    program = (LIB / "horn.tcalc").read_text() + "\n"
    for _, k, ps, c in rules:
        args = tuple("$h" + str(i) for i in range(len(ps)))
        term = (k, *args)
        program += (
            display(
                (
                    "rule",
                    "use-" + k,
                    (
                        "read",
                        ("try", c, term, *ps),
                        *(("derivation", p, v) for p, v in zip(ps, args)),
                    ),
                    ("make", ("derivation", c, term)),
                )
            )
            + "\n"
        )
    module.write_text(
        program + display(("query", goal)) + "\n" + "\n".join(map(display, plan)) + "\n"
    )
    out = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", module],
        d,
    ).splitlines()
    (store,) = (parse(s) for s in out if s.startswith("(outcome "))
    if ("finished-proof", goal, witness) not in store or "(finished true)" not in out[
        -1
    ]:
        raise ValueError("native rule application failed")

    def sml(t):
        return "Cite(" + t[0][1:] + ",[" + ",".join(sml(x) for x in t[1:]) + "])"

    publish(
        session, "val computed_result = finishHorn (" + sml(witness) + ");", d, shared
    )
    return ("by-rules", ("from", *symbols), witness), len(plan), d


def definition(path, name, work, holdir, shared):
    source = COURSE / path
    orig = source.read_text()
    m = re.search(
        r"\bDefinition\s+" + re.escape(name) + r"\s*:\s*([\s\S]*?)\bEnd\b", orig
    )
    if not m or "/\\" not in m[1]:
        return None
    d = work / "structural-definition"
    d.mkdir()
    d / source.name
    dump = d / "declaration.tcalc"
    orig.index("val _ = export_theory")
    inspect = (
        "\nval concl_source=" + name + ";\n" + (LIB / "definition.sml").read_text()
    )
    shared["source-session"].exec(
        inspect
        + "\nval stream=TextIO.openOut "
        + json.dumps(str(dump))
        + ";val _=dumpDeclaration stream;val _=TextIO.closeOut stream;"
    )
    fs = [parse(s) for s in dump.read_text().splitlines()]
    ((_, cs, ds),) = (f for f in fs if f[0] == "declaration")
    native = d / "admit.tcalc"
    native.write_text((LIB / "definition.tcalc").read_text() + "\n" + dump.read_text())
    out = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", native],
        d,
    ).splitlines()
    (store,) = (parse(s) for s in out if s.startswith("(outcome "))
    if ("admitted", ds) not in store or "(finished true)" not in out[-1]:
        raise ValueError("incomplete or nonstructural declaration")
    # Reconstruct in a fresh source theory. The original definition is absent.
    # Prove uniqueness separately for arbitrary solutions by datatype induction.
    rec = """\nval scheme = Parse.Term [QUOTE %s];
val first = hd(strip_conj scheme);
val (f,[arg])=strip_comb(lhs(#2(strip_forall first)));
val domain=type_of arg;
val recursor=TypeBase.axiom_of domain;
val exists_fold=Prim_rec.prove_rec_fn_exists recursor scheme;
val scheme=list_mk_conj(map (fn cl => list_mk_forall(filter (fn v => not(aconv v f)) (free_vars cl),cl)) (strip_conj scheme));
val f2=variant (all_vars scheme) (mk_var("second",type_of f));
val x=variant (all_vars scheme) (mk_var("argument",domain));
val scheme2=subst [f |-> f2] scheme;
val unique_fold=prove(list_mk_forall([f,f2],mk_imp(scheme,mk_imp(scheme2,mk_forall(x,mk_eq(mk_comb(f,x),mk_comb(f2,x)))))),
 REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN Induct THEN ASM_REWRITE_TAC[]);
val %s=Prim_rec.new_recursive_definition {name=%s,rec_axiom=recursor,def=scheme};
""" % (json.dumps(m[1], ensure_ascii=False), name, json.dumps(name))
    reconstructed = d / "reconstructed-clauses.tcalc"
    # This separate article contains only the prefix on which the declaration depends.
    # Re-extract the kernel's returned equations and compare the two presentations.
    fresh = shared["fresh-sessions"][name]
    stage, admission = rec.split("val exists_fold=", 1)
    fresh.exec(stage)
    fresh.exec(
        "val _=Thm.set_definition_callback (CourseLogging.log_some_thms []);\nval exists_fold="
        + admission
        + inspect
        + "\nval stream=TextIO.openOut "
        + json.dumps(str(reconstructed))
        + ";val _=dumpDeclaration stream;val _=TextIO.closeOut stream;"
    )
    names = [name, "unique_fold", "exists_fold"]
    art = fresh.delta(names, d / "readback")
    if reconstructed.read_text() != dump.read_text():
        raise ValueError(
            "the independently admitted definition returned different clauses"
        )
    roots = shared["admission-bases"][name].check(art, d / "Eval.dk", len(names))
    (d / "roots.tsv").write_text(
        "".join(n + "\tthm_" + k + "\n" for n, k in zip(names, roots, strict=True))
    )
    return ("admit-fold", "constructor-equations"), len(names), d
