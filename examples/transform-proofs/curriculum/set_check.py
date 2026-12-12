from lesson import HERE, source_forms, native, roots, display
from sources import COURSE, MEG, run


def obj(x):
    if isinstance(x, str):
        return x
    tag, *xs = x
    vs = list(map(obj, xs))
    if tag == "in":
        return f"({vs[0]} :e {vs[1]})"
    if tag == "subset":
        return f"({vs[0]} c= {vs[1]})"
    if tag == "set-eq":
        return f"({vs[0]} = {vs[1]})"
    if tag == "single":
        return "{" + vs[0] + "}"
    if tag == "union":
        return f"({vs[0]} :\\/: {vs[1]})"
    if tag == "repl":
        return "{" + f"{vs[1]} z|z :e {vs[0]}" + "}"
    if tag == "ap":
        return f"({vs[0]} {vs[1]})"
    return "(" + " ".join([{"univ": "UnivOf", "power": "Power", "choose": "Eps_i"}.get(tag, tag), *vs]) + ")"


def explicit_witness(v, judgments):
    if isinstance(v, str):
        return v
    op, *xs = v

    def sub(i):
        return explicit_witness(xs[i], judgments)

    if op == "subset-elim":
        _, a, b = judgments[xs[0]]
        _, x, _ = judgments[xs[1]]
        return ("Subq-elim", a, b, x, sub(0), sub(1))
    if op == "subset-refl":
        return ("Subq_refl", xs[0])
    if op == "ext":
        _, a, b = judgments[xs[0]]
        return ("set_ext", a, b, sub(0), sub(1))
    if op == "univ-in":
        return ("UnivOf_In", xs[0])
    if op == "power-in":
        _, x, (_, n) = judgments[xs[0]]
        return ("UnivOf_Power", n, x, sub(0))
    if op == "single-in":
        return ("SingI", xs[0])
    if op == "union-left":
        _, x, a = judgments[xs[1]]
        return ("binunionI1", a, xs[0], x, sub(1))
    if op == "repl-in":
        _, x, a = judgments[xs[1]]
        return ("ReplI", a, xs[0], x, sub(1))
    raise ValueError(f"unknown source lemma {op}")


def meg_term(t):
    if isinstance(t, str):
        return t
    head, *args = t
    if head == "Subq-elim":
        _, _, x, p, h = args
        return f"({meg_term(p)} {obj(x)} {meg_term(h)})"
    if head == "single":
        return "{" + meg_term(args[0]) + "}"
    head = {"power": "Power", "univ": "UnivOf"}.get(head, head)
    return "(" + " ".join([head, *map(meg_term, args)]) + ")"


def readback(case, fs, cert, goal, ctx, grants, work, ok):
    judgments = {f[1]: f[2] for f in fs if f[0] == "yields"}
    readback_expanded(case, explicit_witness(cert, judgments), goal, ctx, work, ok)


def readback_expanded(case, cert, goal, ctx, work, ok):
    # Use the actual signature of each source lesson. The witness only calls
    # the declarations in its receipt and never the source goal itself.
    orig = next((COURSE / "Megalodon").glob(f"{case:02}*.mg"))
    sig = orig.read_text().split("Theorem ", 1)[0] if case in (3, 5) else ""
    if case == 4:
        sig = orig.read_text().split("Theorem set_ext_self")[0]
    params = [t for t in ctx if t[0] == "given"]
    hyps = [t for t in ctx if t[0] == "hyp"]
    sorts = {"Set": "set", "Element": "set", "Map": "set->set", "Predicate": "set->prop"}
    theorem = "".join(f"forall {n}:{sorts[ty]}, " for _, n, ty in params)
    theorem += "".join(obj(j) + " -> " for _, _, j in hyps) + obj(goal)
    intro = "".join("let " + v + ".\n" for _, v, _ in params) + "".join(
        f"assume {p}: {obj(j)}.\n" for _, p, j in hyps
    )
    p = work / "Return.mg"
    p.write_text(sig + f"\nTheorem returned : {theorem}.\n{intro}exact {meg_term(cert)}.\nQed.\n")
    args = [MEG]
    side = orig.with_suffix(".mg.pre")
    if side.exists():
        args += ["-I", MEG.parents[1] / "examples/egal" / side.read_text().strip()]
    run([*args, p], work, expect=ok, errors=("expected", "type", "claim"))


def check(path, work):
    n = int(path.name[:2])
    src = n - 24
    lic = {
        27: [],
        28: ["set_ext"],
        29: ["UnivOf_In", "UnivOf_Power"],
        30: ["SingI", "binunionI1"],
        31: ["ReplI"],
    }[n]
    forms = source_forms(path)
    *ctx, (_, name, goal, how) = forms

    def trial(g, w, deps):
        facts, k = native(
            [*ctx, ("show", name, g, w), *(("licensed", x) for x in deps)],
            work,
            [HERE / "set-theory.tcalc", HERE / "set-applications.tcalc"],
            True,
        )
        return facts, k

    facts, k = trial(goal, how, lic)
    g, w = roots(facts)[name]
    assert g == goal
    expanded = explicit_witness(w, {t[1]: t[2] for t in facts if t[0] == "yields"})
    full, j = trial(goal, expanded, lic)
    if roots(full).get(name) != (goal, expanded):
        raise ValueError("explicit source arguments and inferred arguments differ")
    for omit in lic:
        assert name not in roots(trial(g, w, [x for x in lic if x != omit])[0])
    wrong = {
        27: ("in", "e", "X"),
        28: ("in", "X", "X"),
        29: ("in", "N", ("power", "N")),
        30: ("in", "y", goal[2]),
        31: ("in", "x", goal[2]),
    }[n]
    assert name not in roots(trial(wrong, how, lic)[0])
    readback(src, facts, w, goal, ctx, lic, work, True)
    readback(src, facts, w, wrong, ctx, lic, work, False)
    return [
        f"{name}: {display(w)}; {len(display(how))}/{len(display(expanded))} author chars, {k}/{j} firings; source {src:02}, explicit dependencies {lic}"
    ]
