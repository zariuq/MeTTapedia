"""Lesson inputs, readback and counterexamples for indexed derivation induction."""
from judgment_check import Course, LIB, replace, variables
from judgment_sorts import ground_formation, check_sorts
from judgment_readback import Readback
from lesson import HERE, display, source_forms
from sources import run

# Original statement names. Each signature uses the source's inductive declarations.
LESSONS = {
    "14": (("list-context", "model-context"), ("model-extension",), "ICL13_nd_soundness.v", {}),
    "15": (("list-context", "classical-nd"), ("nd-weakening",), "ICL14_nd_completeness.v",
           {"nd-mono": "nd_mono", "nd-weak": "nd_weak", "nd-botE": "nd_botE"}),
    "39": (("imp",), ("hoare",), "PV02_hoare.v",
           {x:x.replace("-","_") + ("'" if x == "eqb-refl" else "") for x in
            ("eqb-refl","update-eq","hoare-skip","hoare-asgn","hoare-seq","hoare-consequence-pre","hoare-asgn-example")}),
    "40": (("values",), (), "PV03_types_safety.v",
           {k: k for k in ("bool_canonical", "nat_canonical", "progress", "preservation")}),
    "41": (("stlc",), (), "PV04_stlc.v", {"canonical_arrow": "canonical_arrow", "progress": "progress"}),
    "42": (("stlc","free-signature"), ("contexts", "free-variables", "substitution"), "PV05_stlc_preservation.v",
           {"substitution": "subst_preserves_typing", "preservation": "preservation",
            **{x.replace("_","-"):x for x in ("update_eq","update_neq","free_in_context","typable_empty_closed","context_invariance")}}),
}


def setup(n, path=None):
    signatures, support, _, _ = LESSONS[n]
    sig = [a for name in signatures for a in source_forms(LIB / (name + ".tcalc"))]
    claims = [a for name in support for a in source_forms(LIB / (name + ".tcalc"))]
    if path:
        aliases = {}
        for form in source_forms(path):
            if form[0] == "abbrev":
                _, name, value = form
                if not name.startswith("@") or name in aliases or variables(value):
                    raise ValueError("an abbreviation needs a fresh @name and a closed body")
                expanded = replace(value, aliases)
                symbols = {a[1]: a[2:] for a in sig if a[0] == "symbol"}
                check_sorts([expanded], symbols, expected=None)
                aliases[name] = expanded
            else:
                claims.append(replace(form, aliases))
    return sig, claims


def build(sig, claims):
    c = Course(sig)
    for t in claims:
        c.theorem(t)
    return c


def edit(t, old, new):
    if t == old:
        return new
    return tuple(edit(x, old, new) for x in t) if isinstance(t, tuple) else t


def controls(n, sig, claims, work):
    def refused(name, changed, signature=sig):
        got = build(signature, changed).run(work)
        if name in got:
            raise ValueError(f"unexpected native proof of {name}")

    f = claims[-1]
    if n in {"41", "42"}:
        # PV04/PV05.neg_bad_abs, with the well-formed full application beside it.
        terms = [(("abs", "z", "base"), "Tm"), (("abs", "z", "base", ("var", "z")), "Tm")]
        if ground_formation([*sig, ("symbol","z","Name")], terms, work) != [False, True]:
            raise ValueError("the native abstraction formation control changed")
    if n == "39":
        if ground_formation(sig, [(("seq","skip"),"Cmd"), (("seq","skip","skip"),"Cmd")], work) != [False, True]:
            raise ValueError("the native sequence formation control changed")
        seq = next(t for t in claims if t[1] == "hoare-seq")
        old = ("use-triple","second","right",("use-triple","first","left","before"))
        wrong = ("use-triple","second","left",("use-triple","first","right","before"))
        refused("hoare-seq", [edit(seq, old, wrong)])
        return 2
    if n == "40":
        more = [*sig, ("ctor", "another-number", (), ("nvalue", "true"))]
        refused("bool_canonical", claims, more)
        bool_goal = claims[0]
        refused("bool_canonical", [(*bool_goal[:-1], (*bool_goal[-1][:2], bool_goal[-1][2]))])
        step = claims[-1]
        bad = edit(step, ("ST_IfFalse", (), "no"), ("ST_IfFalse", (), "cond"))
        refused("preservation", [*claims[:-1], bad])
        # The source refusal: succ true cannot be typed Nat.
        ill = ("theorem", "bad", (), (), ("typed", ("succ", "true"), "Nat"), ("T_Succ", ("T_True",)))
        refused("bad", [ill])
        # Empty indexed family at a cyclic equation on finite constructors.
        extra = [("symbol", "diagonal", "Prop", "Tm", "Tm"), ("family", "diagonal"),
                 ("ctor", "diag", (), ("diagonal", "?t", "?t"))]
        goal = ("bvalue", "zero")
        cycle = ("theorem", "nocycle", (), (("d", ("diagonal", "?t", ("succ", "?t"))),),
                 goal, ("cases", "d"))
        check = build([*sig, *extra], [cycle])
        if "nocycle" not in check.run(work):
            raise ValueError("finite-constructor occurs check failed")
        path = next(x for x in check.atoms if x[0] == "cycle-path")
        check.atoms.remove(path)
        check.atoms.append((*path[:3], "end"))
        if "nocycle" in check.run(work):
            raise ValueError("empty path certified a cyclic equation")
        return 5
    if n == "41":
        # Ask for the codomain on the binder instead of the domain.
        f = claims[0]
        bad = (*f[:-2], edit(f[-2], ("abs", "?x", "?a", "?body"), ("abs", "?x", "?r", "?body")), f[-1])
        refused("canonical_arrow", [bad])
        return 2
    if n == "42":
        # Parent, wrong-kind child, and reversed evidence. All are well-formed
        # requests and must fail inside Transform even without Rocq readback.
        for old, new in [
            (("ih", "left", "fn"), ("ih", "s", "h")),
            (("ih", "right", "arg"), ("ih", "val", "arg")),
            (("substitution", "body", "arg"), ("substitution", "arg", "body")),
        ]:
            refused("preservation", [*claims[:-1], edit(f, old, new)])
        refused("preservation", [*claims[:-1], (*f[:-1], f[-1][:-1])])
        # Failure to prove the intervening substitution lemma propagates to
        # preservation. Both share the same native run and no import is issued.
        chain = [(*t[:-1], "ht") if t[1] == "substitution" else t for t in claims]
        refused("preservation", chain)
        ext = claims[0]
        # An update on only one side may shadow a differently typed binding.
        refused("extend-context", [(*ext[:4], ("incl", ("ext", "?g", "?x", "?a"), "?d"),
                                   ("map", ("incl", ("ext", "?g", "?x", "?a"), "?d")))])
        # Without a distinctness hypothesis, the same-name permutation is unsound.
        bad_goal = ("incl", ("ext", ("ext", "?g", "?x", "?a"), "?y", "?b"),
                    ("ext", ("ext", "?g", "?y", "?b"), "?x", "?a"))
        refused("swap", [("theorem", "swap", ("?g","?x","?y","?a","?b"), (), bad_goal, ("map", bad_goal))])
        # Corrupt the already emitted program. Python never revisits the
        # candidate. A missing arm, an unsupported refinement, and a missing
        # alias assignment are independently caught at the native fixed point.
        c = build(sig, claims)
        root = c.theorems["preservation"]
        route = next(t for t in c.atoms if t[:3] == ("arm", root, "ST_App1"))
        c.atoms.remove(route)
        if "preservation" in c.run(work):
            raise ValueError("the constructor list accepted a missing route")
        c.atoms.append(route)
        receipt = next(t for t in c.atoms if t[:2] == ("refinement-proof", route[3]))
        c.atoms.remove(receipt)
        c.atoms.append((*receipt[:2], "assumption", *receipt[3:]))
        if "preservation" in c.run(work):
            raise ValueError("an unrelated equality was accepted as branch refinement")
        c = build(sig, claims)
        leaf = next(t for t in c.atoms if t[0] == "map-leaf")
        c.atoms.remove(leaf)
        if "extend-context" in c.run(work):
            raise ValueError("pointwise proof accepted an omitted key assignment")
        # Open substitution is outside the named-source theorem. Also check a
        # concrete capture in the original syntax, independently of this proof.
        subst = next(t for t in claims if t[1] == "substitution")
        unclosed = (*subst[:3], (subst[3][0], ("hv", ("typed","?g","?v","?U"))), *subst[4:])
        refused("substitution", [unclosed if t is subst else t for t in claims])
        negative = work / "OpenSubstitution.v"
        negative.write_text((work / "Returned.v").read_text() + "\n" + (LIB / "open-substitution.v").read_text())
        run(["rocq","c",negative], work)
        return 12
    if n == "14":
        refused("extend-model", [edit(f, ("here", (), "head"), ("here", (), "old"))])
        return 1
    # In implication elimination there are two recursive derivations. The
    # conclusion of the first cannot replace the second.
    bad = [edit(t, ("nd_impE", ("ih", "fn", "inc"), ("ih", "arg", "inc")),
                    ("nd_impE", ("ih", "fn", "inc"), ("ih", "fn", "inc"))) for t in claims]
    refused("nd-mono", bad)
    return 1


def exercise(n, path, work, *, pinned=True):
    sig, claims = setup(n, path)
    if n in {"40","41"} and pinned:
        claims.extend(source_forms(LIB / {"40":"values-safety.tcalc", "41":"stlc-progress.tcalc"}[n]))
    c = build(sig, claims)
    passed = c.run(work)
    if passed != set(c.theorems):
        raise ValueError(f"open Transform proof obligations: {sorted(set(c.theorems) - passed)}")
    _, _, source, originals = LESSONS[n]
    returned = Readback(c, source).check(work, originals if pinned else {})
    comparison = ""
    if path and c.inversions:
        def explicit(t):
            if not isinstance(t, tuple):
                return t
            return tuple(explicit(x) for x in c.inversions.get(t, t))
        expanded = [explicit(t) for t in claims]
        if build(sig, expanded).run(work) != passed:
            raise ValueError("the explicitly named constructor cases disagree")
        authored = [t for t in source_forms(path) if t[0] == "theorem"]
        short_len = sum(len(display(t[-1])) for t in authored)
        long_len = sum(len(display(explicit(t[-1]))) for t in authored)
        if short_len != long_len:
            comparison = f"; proof characters {short_len} with invert, {long_len} with constructor names"
        elif any(t[0] == "abbrev" for t in source_forms(path)):
            full_len = sum(len(display(t[-1])) for t in claims if t[1] in {a[1] for a in authored})
            comparison = f"; proof characters {short_len} with abbreviations, {full_len} expanded"
    negatives = controls(n, sig, claims, work) if pinned else 0
    summary = f"{', '.join(c.theorems)}: Transform proofs and closed Rocq readbacks"
    if pinned:
        summary += f"; {negatives} native refusal controls"
    return returned, summary + comparison


def check(path, work):
    return [exercise(path.name[:2], path, work)[1]]
