"""Two-way model-preservation check for the clocked-machine saturation.

Not a general TPTP reader or a proof of saturation. Recognize only variants
of the generated clauses and a small set of consequences of c1 and c2.
"""
import argparse
import hashlib
import itertools
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from gen_universal import render


def require(ok, message):
    if not ok:
        raise ValueError(message)


def clauses(text):
    records = {}
    for entry in text.split("."):
        if not entry.strip():
            continue
        match = re.fullmatch(r"\s*cnf\((\w+),axiom,\s*(.*?)\)\s*", entry, re.S)
        require(match, f"unexpected clause: {entry}")
        name, body = match.groups()
        require(name not in records, f"repeated name: {name}")
        records[name] = body
    return records


def variant(body):
    """Modulo literal order, symmetry of equality/disequality, and bijective renaming."""
    choices = []
    for literal in body.split(" | "):
        eq = re.fullmatch(r"(\S+) (!?=) (\S+)", literal)
        if eq:
            a, op, b = eq.groups()
            choices.append((literal, f"{b} {op} {a}"))
        else:
            choices.append((literal,))

    def alpha(literals):
        names = {}
        def fresh(m):
            return names.setdefault(m[0], f"V{len(names)}")
        return re.sub(r"\b[A-Z]\w*\b", fresh, " | ".join(literals))

    return min(alpha(order) for lits in itertools.product(*choices)
               for order in itertools.permutations(lits))


def consequences():
    # c1 and c2 use independent clocks at the SAME configuration.
    # Three legal instances of each clock: a variable, zero, or successor.
    # The latter two simplify by run0 and runs respectively.
    def clocks(t):
        return [f"run({t},C)", "C", f"run({t},step(C))"]
    for first in clocks("T"):
        yield f"{first} != h0 | sep(C)"
        for second in clocks("U"):
            yield f"{first} != h0 | {second} != h1"  # resolution on sep(C)
    for second in clocks("U"):
        yield f"{second} != h1 | ~sep(C)"
    yield "~sep(h1)"  # c2 at zero and C=h1, deleting h1 != h1


def check(text):
    source = render()
    require(hashlib.sha256(source.encode()).hexdigest() ==
            "0c5df32ff1db522766d9de398456dad066222df5bfd690295f5458b8b90fbe9f",
            "expected the reviewed 29-clause machine")
    require((HERE / "universal.p").read_bytes() == source.encode(), "input drift")
    start = "% SZS output start Saturation.\n"
    end = "% SZS output end Saturation."
    require(text.count(start) == text.count(end) == 1, "expected one saturation")
    before, rest = text.split(start)
    body, after = rest.split(end)
    require("% SZS status Satisfiable for universal\n" in before, "status mismatch")
    updates = "% SZS output start Definitions and Model Updates.\n% SZS output end Definitions and Model Updates."
    require(after.strip().startswith(updates) and text.count("output start") == 2, "model updates")
    src, dst = clauses(source), clauses(body)
    require(len(dst) == 38, "expected 38 output clauses")
    # Both theories contain the same ground equations, so replacing their
    # closed left sides by h0/h1 is reversible in each theory.
    halts = [src["halt0"], src["halt1"]]
    require(set(map(variant, halts)) <= set(map(variant, dst.values())), "missing halt equation")

    def canonical(clause):
        for eq in halts:
            term, name = eq.split(" = ")
            clause = re.sub(r"(?<!\w)" + re.escape(term), name, clause)
        return variant(clause)

    required = set(map(canonical, src.values()))
    allowed = required | set(map(canonical, consequences()))
    got = {name: canonical(c) for name, c in dst.items()}
    for name, clause in got.items():
        require(clause in allowed, f"unsupported conclusion {name}: {clause}")
    missing = required - set(got.values())
    require(not missing, f"missing source obligations: {missing}")
    return len(src), len(dst)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", nargs="?", type=Path, default=HERE / "vampire_universal.tptp")
    cli.add_argument("--mutations", action="store_true")
    args = cli.parse_args()
    text = args.trace.read_text()
    n, m = check(text)
    print(f"Same models: {n} input clauses, {m} output clauses.")
    if args.mutations:
        for old, new in (("~sep(X1)", "sep(X1)"), ("h1 = step", "h0 = step"),
                         ("run(X2,X1)", "run(X2,X2)"), ("run(z,X0)", "run(s(X0),X0)"),
                         ("Updates.\n%", "Updates.\ndefine p\n%")):
            require(old in text, old)
            try:
                check(text.replace(old, new, 1))
            except ValueError:
                continue
            raise ValueError(f"mutation survived: {old} -> {new}")
        print("Five changed traces refused.")
