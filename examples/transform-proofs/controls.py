"""Refusal, sharing and renaming controls for the two native presentations."""

from pathlib import Path
import tempfile
import os

from check import HERE, PROJECT, choose, rich_check, transform
from micromath import Receiver
from proof_source import read_source, render


def require_refusal(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("unexpected acceptance")


def run():
    workspace = PROJECT.parent
    cetta = Path(
        choose("cetta", workspace / "hyperon/cetta-megalodon-source-20261104/cetta")
    ).resolve()
    binary = (HERE / "exchange.tcalc").read_text()
    family = (HERE / "transport.tcalc").read_text()
    stock = Path(os.environ.get("MICROMATH_ROOT", workspace / "repos/Micromath"))
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        source = read_source(binary)
        facts = transform(source, cetta, work)
        mm = Receiver(source, facts, stock, work)
        for n in source.claims:
            mm.proof(n)
        assert ("proved", "reuse", *source.claims["reuse"]) in facts
        # The same parent can be read twice. In contrast, the roles of the
        # two different projection premises of a substitution are ordered.
        refused = False
        for rule, args, slot in mm.instructions:
            if rule == "substitute2":
                main, u, v, result = args
                if u != v and not mm.api.rule_substitute2(
                    main, v, u, result, len(mm.instructions) + 1
                ):
                    refused = True
                    break
        assert refused, "no ordered-premise discriminator exercised"

        bad = read_source(binary + "\n(prove commute (x y) (= (opposite x y) (f x y)) refl)")
        bad_facts = transform(bad, cetta, work)
        assert not any(f[:2] == ("proved", "commute") for f in bad_facts)
        # Each independent renderer still submits the author's actual false
        # goal to its reference system. f(x,y) := x at distinct inputs
        # separates the two sides in the free binary-operations fragment.
        for language in ("agda", "lean", "rocq"):
            require_refusal(lambda: rich_check(render(bad, language), work, workspace, language))
        bad_chain = read_source(
            binary
            + """
(binary g)
(prove other (x y) (= (g x y) (g x y)) refl)
(prove broken (x y) (= (twice x y) (g x y)) (trans involution other))
"""
        )
        assert not any(f[:2] == ("proved", "broken") for f in transform(bad_chain, cetta, work))
        # Two ordered premises point to one proof of the inner application.
        nested = read_source("""(theory binary-operations)
(binary f) (binary g)
(define (fan x y) (f (g x y) (g x y)))
(prove branches (a b) (= (fan a b) (f (g a b) (g a b))) refl)""")
        nested_facts = transform(nested, cetta, work)
        original_slot = mm.proof("reuse")
        original_body = mm.read(original_slot)
        mm_nested = Receiver(nested, nested_facts, stock, work)
        mm_nested.proof("branches")
        assert mm.read(original_slot) == original_body
        assert any(
            rule == "substitute2" and args[1] == args[2] for rule, args, _ in mm_nested.instructions
        )
        for language in ("agda", "lean", "rocq"):
            rich_check(render(nested, language), work, workspace, language)
        require_refusal(lambda: read_source(binary + "\n(define (ill x x) x)"))
        require_refusal(lambda: read_source(binary + "\n(define (ill x y) z)"))
        require_refusal(lambda: read_source(binary + "\n(define (later x y) (later y x))"))

        # Wrong input fibre, correct syntax. Keep the two valid earlier roots.
        bad = read_source(family + "\n(prove wrong (B z) (transport q u))")
        assert not any(f[:2] == ("proved", "wrong") for f in transform(bad, cetta, work))
        # Source results from fresh scopes share the same canonical application requests.
        renamed = read_source(binary.replace("(opposite x y) (f y x)", "(opposite a b) (f b a)"))

        def focus(fs):
            return {x for x in fs if x[0] in ("returns", "proved", "aligned")}

        assert focus(transform(renamed, cetta, work)) == focus(facts)
        print(
            "Checked refusal of a false pointwise claim on all three type checkers, "
            "a wrong fibre, a swapped Micromath premise, and invalid scopes. "
            "Repeated citations and binder renaming preserved the binary proof."
        )


if __name__ == "__main__":
    run()
