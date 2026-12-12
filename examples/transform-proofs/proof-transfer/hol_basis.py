"""Supply receiver proofs for OpenTheory imports under the typed HOL4 interpretation."""

from functools import lru_cache
import re
from time import perf_counter
import shutil
from hol_compression import LIB, declarations, tree, dk
from dedukti import Parser
from lesson import CETTA, display, parse
from sources import DK, run


def syntax(t, ctx=()):
    if isinstance(t, str):
        return ("v", ctx.index(t)) if t in ctx else ("c", t)
    if t[0] in ("pi", "lam"):
        return (t[0], syntax(t[2], ctx), syntax(t[3], (t[1], *ctx)))
    if t[0] == "arrow":
        return ("pi", syntax(t[1], ctx), syntax(t[2], (None, *ctx)))
    assert t[0] == "call"
    h = syntax(t[1], ctx)
    for x in t[2:]:
        h = ("ap", h, syntax(x, ctx))
    return h


@lru_cache(maxsize=16384)
def shift(t, amount, cut):
    if t[0] == "v":
        return ("v", t[1] + amount) if t[1] >= cut else t
    if t[0] == "c":
        return t
    return (
        t[0],
        shift(t[1], amount, cut),
        shift(t[2], amount, cut + (t[0] in ("pi", "lam"))),
    )


@lru_cache(maxsize=16384)
def subst(body, arg, d=0):
    if body[0] == "v":
        k = body[1]
        return shift(arg, d, 0) if k == d else ("v", k - 1) if k > d else body
    if body[0] == "c":
        return body
    return (
        body[0],
        subst(body[1], arg, d),
        subst(body[2], arg, d + (body[0] in ("pi", "lam"))),
    )


def phrase(t, ctx=()):
    if t[0] == "c":
        return t[1]
    if t[0] == "v":
        return ctx[t[1]]
    if t[0] == "ap":
        return ("call", phrase(t[1], ctx), phrase(t[2], ctx))
    v = "w" + str(len(ctx))
    return (t[0], v, phrase(t[1], ctx), phrase(t[2], (v, *ctx)))


def spine(t):
    xs = []
    while t[0] == "ap":
        xs.append(t[2])
        t = t[1]
    return t, xs[::-1]


def fire(path, facts, work):
    source = work / "select-grants.tcalc"
    source.write_text(path.read_text() + "\n" + "\n".join(map(display, facts)) + "\n")
    out = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", source],
        work,
    ).splitlines()
    if not out or "(finished true)" not in out[-1]:
        raise ValueError("unfinished library lookup")
    (world,) = (parse(line) for line in out if line.startswith("(outcome "))
    return world[1:]


def interpret(doc, work, root=None):
    rules = LIB / "hol-signature.tcalc"
    decls = declarations(doc)
    fs = fire(
        rules,
        [
            ("source-symbol", k)
            for k, (tag, t, b) in decls.items()
            if not b and k.startswith("HOL4_")
        ],
        work,
    )
    known = {k: "HOLBasis." + v for h, k, v in (f for f in fs if f[0] == "use-basis")}
    defs = {}

    @lru_cache(maxsize=32768)
    def norm(t):
        if t[0] == "c" and t[1] in defs:
            return norm(defs[t[1]])
        if t[0] in ("v", "c"):
            return t
        a, b = norm(t[1]), norm(t[2])
        if t[0] == "ap" and a[0] == "lam":
            return norm(subst(a[2], b))
        return (t[0], a, b)

    if root is None:
        reachable = set(decls)
    else:
        reachable = set()
        todo = [root]
        while todo:
            k = todo.pop()
            if k not in reachable:
                reachable.add(k)
                todo.extend(re.findall(r"\bthm_[0-9]+\b", decls[k][2]))
    formula_types = {}
    propositions = {}
    candidates = {}
    shapes = []
    terms = {}

    def ref(x):
        if x not in terms:
            terms[x] = "operand" + str(len(terms))
        return terms[x]

    signatures = []

    def line(k, tag, t, b):
        return (
            (tag + " " if tag else "") + k + " : " + t + (" := " + b if b else "") + "."
        )

    for k, (tag, t, b) in decls.items():
        if not k.startswith("thm_"):
            if k in known:
                b = known[k]
                tag = "def"
            if b:
                defs[k] = syntax(tree(Parser(b).exp()))
            signatures.append(line(k, tag, t, b))
        elif not b and k in reachable or k == root:
            typ = norm(syntax(tree(Parser(t).exp())))
            formula_types[k] = typ
            if k == root:
                continue
            params = []
            while typ[0] == "pi":
                params.append(typ[1])
                typ = typ[2]
            h, args = spine(typ)
            if h != ("c", "hol.proof") or len(args) != 1:
                continue
            co, es = spine(args[0])
            propositions[k] = params
            shape = (
                ("equal", *map(ref, es))
                if co == ("c", "hol.eq") and len(es) == 3
                else "formula"
            )
            shapes.append(("ask-grant", k, shape))
    # Normalization is local to this signature; release its term table before resolving proofs.
    norm = None
    defs.clear()
    fs = fire(rules, shapes, work)
    inverse = {s: x for x, s in terms.items()}
    for f in fs:
        if f[0] != "try":
            continue
        _, k, recipe = f
        ctx = tuple("w" + str(i) for i in reversed(range(len(propositions[k]))))
        if isinstance(recipe, str):
            body = recipe
        else:
            body = dk(
                ("call", recipe[1], *(phrase(inverse[x], ctx) for x in recipe[2:]))
            )
        for i in reversed(range(len(propositions[k]))):
            outer = tuple("w" + str(j) for j in reversed(range(i)))
            body = (
                "(w"
                + str(i)
                + " : "
                + dk(phrase(propositions[k][i], outer))
                + " => "
                + body
                + ")"
            )
        candidates.setdefault(k, []).append(body)
    shutil.copyfile(LIB / "HOLBasis.dk", work / "HOLBasis.dk")
    run([DK, "check", "-e", "HOLBasis.dk"], work)
    (work / "Vocabulary.dk").write_text("\n".join(signatures) + "\n")
    run([DK, "check", "-e", "Vocabulary.dk"], work)
    vocab = {k for k in decls if not k.startswith("thm_")}

    def qual(x):
        return re.sub(
            r"(?<![\w.])[\w']+(?![\w.])",
            lambda m: "Vocabulary." + m[0] if m[0] in vocab else m[0],
            x,
        )

    from hol_logic import synthesize

    shutil.copyfile(LIB / "BoolProof.dk", work / "BoolProof.dk")
    run([DK, "check", "-e", "BoolProof.dk"], work)

    def is_dne(t):
        if t[0] != "ap" or t[1] != ("c", "hol.proof"):
            return False
        f, qs = spine(t[2])
        if f != ("c", "HOLBasis.universal") or len(qs) != 2 or qs[1][0] != "lam":
            return False
        e, rest = spine(qs[1][2])
        if (
            e != ("c", "hol.eq")
            or len(rest) != 3
            or rest[2] != ("v", 0)
            or rest[0] != ("c", "hol.bool")
        ):
            return False
        p = rest[1]
        for _ in range(2):
            h, r = spine(p)
            if h != ("c", "HOLBasis.negation") or len(r) != 2:
                return False
            p = r[-1]
        return p == ("v", 0)

    def is_em(t):
        if t[0] != "ap" or t[1] != ("c", "hol.proof"):
            return False
        head, qs = spine(t[2])
        if head != ("c", "HOLBasis.universal") or len(qs) != 2 or qs[1][0] != "lam":
            return False
        head, ps = spine(qs[1][2])
        if head != ("c", "HOLBasis.disjunction") or len(ps) != 3 or ps[1] != ("v", 0):
            return False
        head, ns = spine(ps[2])
        return head == ("c", "HOLBasis.negation") and len(ns) == 2 and ns[1] == ("v", 0)

    from receiver_equality import candidates as equality_proofs

    shutil.copyfile(LIB / "EqualityProofs.dk", work / "EqualityProofs.dk")
    run([DK, "check", "-e", "EqualityProofs.dk"], work)
    admitted = {}
    recipes = {}
    dne = None
    classical_is_em = False
    semantic = None
    semantic_seconds = 0.0
    for k, t in formula_types.items():
        # A bodyless source sequent may receive a proof. A derived source root retains
        # its original witness and may additionally receive a judgment-equivalent proof.
        if k == root:
            started = perf_counter()
            proposal = synthesize(
                t, work, dne, source_root=True, classical_is_em=classical_is_em
            )
            if proposal:
                semantic = proposal
            else:
                cite = next(
                    (
                        x
                        for x, t2 in formula_types.items()
                        if x != root
                        and x in reachable
                        and t2 == t
                        and x not in admitted
                    ),
                    None,
                )
                if cite:
                    semantic = (cite, ("cite", cite), "source citation")
            semantic_seconds = perf_counter() - started
            continue
        options = candidates.get(k, [])

        def accepts(body):
            test = work / "TryGrant.dk"
            prefix = dne + " : " + qual(decls[dne][1]) + ".\n" if dne else ""
            test.write_text(
                prefix
                + "thm attempt : "
                + qual(decls[k][1])
                + " := "
                + qual(body)
                + ".\n"
            )
            try:
                run([DK, "check", test.name], work)
            except ValueError as ex:
                if (
                    "Expected" not in str(ex)
                    and "convertible" not in str(ex)
                    and "type" not in str(ex).lower()
                ):
                    raise
                return False
            return True

        labels = {p: tag for p, tag in equality_proofs(t)}
        for b in sorted([*options, *labels], key=len):
            if accepts(b):
                admitted[k] = b
                recipes[k] = labels.get(
                    b, "truth" if "hol.true_intro" in b else "reflexivity"
                )
                break
        else:
            if not is_dne(t):
                proof = synthesize(t, work, dne, classical_is_em=classical_is_em)
                if proof and accepts(proof[0]):
                    admitted[k] = proof[0]
                    recipes[k] = proof[1]
        if is_dne(t):
            dne = k
            classical_is_em = False
        elif dne is None and is_em(t):
            dne = k
            classical_is_em = True
    result = []
    for k, (tag, t, b) in decls.items():
        if k in known:
            tag, b = "def", known[k]
        if k in admitted:
            tag, b = "thm", admitted[k]
        result.append(line(k, tag, t, b))
    return "\n".join(result) + "\n", admitted, semantic, recipes, semantic_seconds
