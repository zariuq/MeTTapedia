"""Compile a checked natural-number equality and recheck its explicit trace."""

import argparse
import re
from pathlib import Path

from common import HERE, WORKSPACE
from compiled_normalization import CETTA_SOURCE, compile_trace
from hol_compression import fit
from hol_evaluation import normalization_steps, native_trace
from lesson import display, parse
from sources import run

LEAN = WORKSPACE / "tools/lean_within_memory.sh"


def name(text):
    if not re.fullmatch(r"[A-Za-z_][\w'.]*", text, re.ASCII):
        raise ValueError(f"unsupported source identifier {text!r}")
    return text


def render(term):
    if isinstance(term, str):
        return name(term)
    _, function, argument = term
    return f"({render(function)} {render(argument)})"


def replace_at(term, path, edit):
    if not path:
        return edit(term)
    if not isinstance(term, tuple) or term[0] != "ap":
        raise ValueError("a reduction path entered a leaf")
    _, fn, arg = term
    port, *rest = path
    if port == "fn":
        return ("ap", replace_at(fn, rest, edit), arg)
    if port == "arg":
        return ("ap", fn, replace_at(arg, rest, edit))
    raise ValueError("unknown application port")


def readback(start, end, steps, equations, names, rocq=False):
    laws = {
        clause[0]: (*info, *clause[1:])
        for clause, info in zip(equations, names, strict=True)
    }
    text = []
    before = start
    for path, key in steps:
        lemma, arity, left, right = laws[key]
        chosen = None

        def find(term):
            nonlocal chosen
            chosen = term
            return "holeValue"

        context = replace_at(before, path, find)
        match = {}
        if not fit(left, chosen, match):
            raise ValueError(f"the cited equation {lemma} does not match the redex")

        def instance(term):
            if isinstance(term, str):
                return match[term] if term.startswith("$") else term
            return tuple(map(instance, term))

        after = replace_at(before, path, lambda _: instance(right))
        args = [render(match[f"$x{i}"]) for i in range(arity)]
        application = " ".join([name(lemma), *args])
        proof = f"({application})" if args else application
        if path:
            congruence, sort = ("f_equal", "nat") if rocq else ("congrArg", "Nat")
            proof = (
                f"({congruence} (fun holeValue : {sort} => {render(context)}) {proof})"
            )
        text.append((before, after, proof))
        before = after
    if before != end:
        raise ValueError("compiled evidence did not reach the stated term")
    if rocq:
        proof = f"(eq_refl {render(end)})"
        for _, _, step in reversed(text):
            proof = f"(eq_trans {step} {proof})"
        return f"  {proof}.\n"
    if not text:
        return "  rfl\n"
    return "  calc\n" + "".join(
        f"    {render(a)} = {render(b)} := {proof}\n" for a, b, proof in text
    )


def lean_equations(source, theorem, definitions, work):
    original = source.read_text()
    reader = (HERE / "LeanEquations.lean").read_text().removeprefix("import Lean\n")
    extractor = work / "Extract.lean"
    extractor.write_text(
        "import Lean\n"
        + original
        + "\n"
        + reader
        + "\n#eval CurriculumEquations.dump ``"
        + name(theorem)
        + " ["
        + ", ".join("``" + name(n) for n in definitions)
        + "]\n"
    )
    lines = run([LEAN, "file", extractor], WORKSPACE).splitlines()
    items = [
        parse(line.removeprefix("EQUATION "))
        for line in lines
        if line.startswith("EQUATION ")
    ]
    if not items or items[0][:2] != (theorem, "0"):
        raise ValueError(
            "expected a closed source theorem and its checked defining equations"
        )
    declarations = (
        original + "\n" + "".join(f"#print equations {n}\n" for n in definitions)
    )
    return items, declarations


def rocq_equations(source, theorem, equations, declarations, work):
    from rocq_terms import build_plugin, export

    combined = work / "WithEquations.v"
    combined.write_text(source.read_text() + "\n" + declarations.read_text())
    names = [name(n) for n in [theorem, *equations]]
    nodes, entries, _, _, _ = export(combined, names, work, build_plugin(work))
    nat = ("inductive", "Corelib.Init.Datatypes.nat/nat")
    equality = ("inductive", "Corelib.Init.Logic.eq/eq")
    constructors = {
        "Corelib.Init.Datatypes.nat/nat/O": "O",
        "Corelib.Init.Datatypes.nat/nat/S": "S",
    }

    def encode(addr, depth):
        op, *args = nodes[int(addr)]
        if op == "variable":
            return f"$x{depth - 1 - int(args[0])}"
        if op == "constant" and not args[1]:
            return name(args[0])
        if op == "constructor":
            return constructors[args[0]]
        if op == "apply":
            value = encode(args[0], depth)
            for arg in args[1:]:
                value = ("ap", value, encode(arg, depth))
            return value
        raise ValueError(f"unsupported natural-number equation term {op}")

    items = []
    for symbol in names:
        type_id, _ = entries[symbol]
        type_node = nodes[type_id]
        depth = 0
        while type_node[0] == "pi" and nodes[int(type_node[1])] == nat:
            depth += 1
            type_node = nodes[int(type_node[2])]
        if (
            len(type_node) != 5
            or type_node[0] != "apply"
            or nodes[int(type_node[1])] != equality
            or nodes[int(type_node[2])] != nat
            or (symbol == theorem and depth)
        ):
            raise ValueError(
                f"{symbol} is not an equation in the natural-number fragment"
            )
        items.append((symbol, str(depth), *(encode(a, depth) for a in type_node[3:])))
    return items, "Require Import CourseOriginal.\n"


def stock_rocq_readback(lhs, rhs, steps, clauses, names, work):
    symbols = {"Nat.zero": "O", "Nat.succ": "S", "Nat.add": "Nat.add"}
    equations = {"Nat.add.eq_1": "Nat.add_0_r", "Nat.add.eq_2": "Nat.add_succ_r"}

    def translate(term):
        if isinstance(term, str):
            if term.startswith("$"):
                return term
            if term not in symbols:
                raise ValueError(f"missing Rocq interpretation of {term}")
            return symbols[term]
        _, fn, arg = term
        return ("ap", translate(fn), translate(arg))

    mapped = []
    for symbol, arity in names:
        if symbol not in equations:
            raise ValueError(f"missing Rocq equation for {symbol}")
        mapped.append((equations[symbol], arity))
    left, right = translate(lhs), translate(rhs)
    laws = [(label, translate(a), translate(b)) for label, a, b in clauses]
    body = readback(left, right, steps, laws, mapped, rocq=True)
    file = work / "InRocq.v"
    file.write_text(
        "From Stdlib Require Import Arith.PeanoNat.\n"
        + f"Definition compiledResult : {render(left)} = {render(right)} :=\n"
        + body
        + "Print Assumptions compiledResult.\n"
    )
    if "Closed under the global context" not in run(["rocq", "c", file], work):
        raise ValueError("unexpected assumption in the Rocq interpretation")


def check(source, theorem, definitions, rulec, runtime, work, rocq_lemmas, to_rocq):
    rocq = source.suffix == ".v"
    if rocq:
        items, declarations = rocq_equations(
            source, theorem, definitions, rocq_lemmas, work
        )
    else:
        items, declarations = lean_equations(source, theorem, definitions, work)
    (_, _, lhs, rhs), *laws = items
    clauses = [(f"c{i}", a, b) for i, (_, _, a, b) in enumerate(laws)]
    trace, times = compile_trace(lhs, rhs, clauses, work, rulec, runtime)
    (work / "Returned.tcalc").write_text(display(trace) + "\n")
    steps = normalization_steps(trace)
    native_trace(lhs, rhs, steps, clauses, work, "checked-reduction")
    names = [(n, int(k)) for n, k, _, _ in laws]
    body = readback(lhs, rhs, steps, clauses, names, rocq)

    def claim(end):
        keyword = "Definition" if rocq else "theorem"
        return f"{keyword} compiledResult : {render(lhs)} = {render(end)} :=\n"

    suffix = source.suffix
    result = work / ("Returned" + suffix)
    audit = (
        "Print Assumptions compiledResult." if rocq else "#print axioms compiledResult"
    )
    result.write_text(declarations + "\n" + claim(rhs) + body + "\n" + audit + "\n")
    command = ["rocq", "c"] if rocq else [LEAN, "file"]
    out = run([*command, result], work if rocq else WORKSPACE)
    expected = (
        "Closed under the global context"
        if rocq
        else "'compiledResult' does not depend on any axioms"
    )
    if expected not in out:
        raise ValueError("receiving proof introduced assumptions")
    refused = work / ("WrongResult" + suffix)
    refused.write_text(
        declarations + "\n" + claim(("ap", "S" if rocq else "Nat.succ", rhs)) + body
    )
    run(
        [*command, refused],
        work if rocq else WORKSPACE,
        expect=False,
        errors=("invalid 'calc' step", "type mismatch", "expected to have type"),
    )
    if to_rocq:
        stock_rocq_readback(lhs, rhs, steps, clauses, names, work)
        print("Rocq checked the Lean trace using its own addition lemmas.")
    print(
        f"{theorem}: {len(steps)} explicit source rewrites checked in {'Rocq' if rocq else 'Lean'}. Wrong result refused."
    )
    print(times)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("theorem")
    parser.add_argument("definitions", nargs="+")
    parser.add_argument("--rulec", type=Path, required=True)
    parser.add_argument("--rulec-runtime", type=Path, default=CETTA_SOURCE)
    parser.add_argument(
        "--rocq-equations",
        type=Path,
        help="Rocq equation lemmas to check beside the source",
    )
    parser.add_argument(
        "--to-rocq", action="store_true", help="read Lean addition evidence into Rocq"
    )
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if (args.source.suffix == ".v") != bool(args.rocq_equations):
        parser.error("Rocq sources require --rocq-equations")
    if args.to_rocq and args.source.suffix != ".lean":
        parser.error("--to-rocq expects a Lean source")
    args.out.mkdir(parents=True, exist_ok=True)
    check(
        args.source,
        args.theorem,
        args.definitions,
        args.rulec.resolve(),
        args.rulec_runtime.resolve(),
        args.out.resolve(),
        args.rocq_equations,
        args.to_rocq,
    )


if __name__ == "__main__":
    main()
