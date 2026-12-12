"""Exercise the emitted Core Erlang operand machines through ordinary gslt-observe.

Add --from-core to generate both strategies from the authored Core Erlang fixtures in a
fresh directory. This uses the packed Core reader and the installed Lean modules.
Existing directories from either textual lowering or emit_erlang_operand_controls
can also be checked. Primitive service rows state arithmetic on concrete inputs.
"""
import argparse
import json
from pathlib import Path
import subprocess

from packed_source_reader import Commands, REPO, TOOLS, build_native_reader, compile_pack, parse_source


def term(label, *args):
    return json.dumps(label) + ("(" + ", ".join(args) + ")" if args else "")


def vector(digits):
    return "[" + ", ".join(term("R16Nibble" + str(d)) for d in digits) + "]"


def integer(n):
    digits = []
    x = abs(n)
    while x:
        digits.append(x % 16)
        x //= 16
    return term("ErInteger", term("ErNegative" if n < 0 else "ErNonnegative"), vector(digits))


def atom(s):
    return term("ErAtom", vector([d for b in s.encode("utf-8") for d in (b // 16, b % 16)]))


def linked(items, *, data=False):
    out = term("ErValuesNil") if data else "LNil"
    for item in reversed(items):
        out = term("ErValuesCons", item, out) if data else f"(LCons {item} {out})"
    return out


def vals(*items):
    return linked(items, data=True)


def primitive(op, args, result):
    return '("er-primitive" ' + linked(list(map(json.dumps, [term(op), vals(*args), result]))) + ")"


# The raw Core files exercise the selected frontend before arena lowering.
SOURCE_ENTRIES = {
    "independent": ("operands", "subtract"), "faults": ("operands", "faults"),
    "sends": ("operands", "sends"),
    **{name: ("continuations", name) for name in ("discard", "bind", "short", "long", "stop", "letfault")},
}


def count(n):
    result = term("ErZero")
    for _ in range(n):
        result = term("ErSucc", result)
    return result


def tests(order):
    left = order == "left-to-right"
    subtract = primitive("ErSubtract", [integer(11), integer(4)], term("ErPrimitiveValue", integer(7)))
    done = lambda value: term("ErDone", vals(value))
    yield "independent", "ErMachineConfig", [subtract], done(integer(7)), "yes"
    yield "independent", "ErMachineConfig", [subtract], done(integer(-7)), "no"
    add_bad = primitive("ErAdd", [atom("bad"), integer(1)], term("ErPrimitiveFault", term("ErBadarith")))
    badarith = term("ErFault", term("ErBadarith"))
    badfun = term("ErFault", term("ErBadfun", integer(3)))
    yield "faults", "ErMachineConfig", [add_bad], badarith, "yes" if left else "no"
    yield "faults", "ErMachineConfig", [add_bad], badfun, "no" if left else "yes"
    # The observer stores the log in reverse time order. Tuple fields stay lexical.
    first, second = atom("first"), atom("second")
    result = done(term("ErTuple", vals(first, second)))
    yield "sends", "ErObservedRun", [], term("ErTraceSends", vals(second, first), result), "yes" if left else "no"
    yield "sends", "ErObservedRun", [], term("ErTraceSends", vals(first, second), result), "no" if left else "yes"

    # Sequencing consumes a complete value vector. Let checks its arity before entry.
    for name, result, denied in [
        ("discard", done(integer(9)), done(integer(4))),
        ("bind", done(term("ErTuple", vals(integer(7), integer(23)))),
         done(term("ErTuple", vals(integer(23), integer(7))))),
        ("short", term("ErInvalid", term("ErReturnArity", count(2), vals(integer(7)))), done(integer(31))),
        ("long", term("ErInvalid", term("ErReturnArity", count(1), vals(integer(7), integer(9)))), done(integer(31))),
        ("stop", badfun, done(integer(97))),
        ("letfault", badfun, done(integer(97))),
    ]:
        yield name, "ErMachineConfig", [], result, "yes"
        yield name, "ErMachineConfig", [], denied, "no"


def generate_from_core(directory, host, cases):
    if directory.exists():
        raise ValueError("--from-core requires a fresh output directory")
    commands = Commands(directory)
    source_dir = REPO / "metta/gslt/examples/evaluation/erlang"
    binary, _ = build_native_reader(host, directory / "native", commands, selections=True)
    grammar = directory / "grammar"
    lean = ["lake", "env", "lean", "-DwarningAsError=true", "--run"]
    commands.run("export", [*lean, TOOLS / "export_core_reader.lean", "erlang", grammar])
    abi, start, _ = compile_pack(host, grammar, commands, "pack")
    packets = {}
    for stem in dict.fromkeys(SOURCE_ENTRIES[case][0] for case in cases):
        source = source_dir / (stem + ".core")
        parsed = parse_source(binary, abi, start, source, directory / (stem + ".forest"), commands,
                              "parse-" + stem, selection=grammar / "selection.term", result_limit=2)
        if parsed["outcome"] != 0 or parsed["semanticResults"] != 1:
            raise RuntimeError(f"expected one complete selected parse of {source.name}")
        packet = directory / (stem + ".packet")
        packet.write_text("\n".join((directory / ("parse-" + stem + ".out")).read_text().splitlines()[1:]) + "\n")
        packets[stem] = (source, packet)
    for direction in ["left-to-right", "right-to-left"]:
        out = directory / direction
        out.mkdir()
        for case in cases:
            stem, entry = SOURCE_ENTRIES[case]
            source, packet = packets[stem]
            observer = ["--record-sends", "7"] if case == "sends" else []
            run = commands.run(direction + "-" + case,
                [*lean, TOOLS / "emit_erlang_operand_machine.lean", *observer,
                 source_dir / (direction + ".metta"), source, packet, out / (case + ".module"), entry])
            (out / (case + ".start")).write_text(run.read_text().strip() + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("--from-core", action="store_true", help="parse and compile the selected Core exports before the queries")
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--cases", nargs="+", choices=SOURCE_ENTRIES,
                        help="exports to qualify (defaults to all for Core input, operand probes for pregenerated IR)")
    args = parser.parse_args()
    binary = args.cetta.resolve(strict=True)
    if args.cases is None:
        args.cases = list(SOURCE_ENTRIES) if args.from_core else ["independent", "faults", "sends"]
    if args.from_core:
        generate_from_core(args.generated.resolve(), binary.parent, args.cases)
    library = binary.parent / "lib/tcalc_gslt_observe.metta"
    for order in ["left-to-right", "right-to-left"]:
        directory = (args.generated / order).resolve(strict=True)
        for i, (name, sort, relations, target, expected) in enumerate(tests(order)):
            if name not in args.cases:
                continue
            start = (directory / (name + ".start")).read_text().strip()
            source = directory / (name + ".module")
            goal = f"(observe (target (term {json.dumps(target)})) (fuel 250000))"
            query = directory / f"{name}-{i}.metta"
            query.write_text(f"!(import! &self {json.dumps(str(library))})\n"
                             f"!(tcalc:gslt-observe {goal} {json.dumps(str(source))} \"\" LNil "
                             f"{json.dumps(sort)} {json.dumps(start)} {linked(relations)})\n")
            proc = subprocess.run([str(binary), str(query)], cwd=binary.parent, capture_output=True,
                                  text=True, timeout=180, check=True)
            actual = proc.stdout.strip().splitlines()[-1]
            print(order, name, actual, flush=True)
            if actual != f"(observed {expected})":
                raise SystemExit(f"expected {expected}, received {actual}")


if __name__ == "__main__":
    main()
