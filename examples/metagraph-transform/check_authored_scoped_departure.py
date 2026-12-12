#!/usr/bin/env python3
"""Exercise a scoped round trip and a receiver-bound departure refusal."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_authored_scoped_dock import ROOT, compare, invoke
from check_equation_emission_vectors import parse, require


def parcel(index):
    return f'"Parcel"(^."BothNames"("LiftName"(#0), #{index}))'


def states():
    clear = '"Dock"(^.[])'
    peers = f"{parcel(1)}, {clear}, {parcel(1)}, {clear}"

    def inside(index):
        return f'"Arrived"(^."Board"({{"Dock"(^.[{parcel(index)}]), {parcel(1)}, {clear}}}))'

    start = f'"Start"(^."Board"({{{peers}}}))'
    done = f'"Done"(^."Board"({{{peers}}}))'
    return [
        ("trip", start, 2, [inside(2), done, inside(1)]),
        ("local", inside(1), 1, [done]),
    ]


def compile_cases(binary, library, work):
    sources = []
    q = json.dumps
    for label, start, depth, targets in states():
        target_list = "LNil"
        for endpoint in reversed(targets):
            target_list = f"(LCons {q(endpoint)} {target_list})"
        output = work / f"{label}.tcalc"
        sources.append((label, output,
                        f'!({label} (collapse (dock-demo:write {q(str(ROOT / "ScopedDockDeparture.module"))} '
                        f'{q(start)} {depth} {target_list} {q(str(output))})))'))
    text = "\n".join([
        f"!(import! &self {q(str(library))})",
        f'!(import! &self {q(str(ROOT / "ScopedDockDeparture.metta"))})',
        *(form for _, _, form in sources),
    ]) + "\n"
    got = invoke([binary, "--lang", "petta", "--profile", "extended", "/dev/stdin"], text)
    for label, output, _ in sources:
        require(f'({label} ((tcalc:gslt-written {q(str(output))})))' in got and output.is_file(),
                ("departure compiler did not emit", label, got[-2:]))
    return [output for _, output, _ in sources]


def wire_parcel(index):
    numeral = "z"
    for _ in range(index):
        numeral = f"(s {numeral})"
    return parse(
        '(ap "Parcel" (cell (lam none (ap "BothNames" '
        f'(cell (ap "LiftName" (cell (bv z) nil)) (cell (bv {numeral}) nil)))) nil))')


def lowering_request(index):
    return ",", "z", ("s", "z"), wire_parcel(index)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--library", type=Path, help="compiler entry point, default: lib/tcalc_gslt.metta beside the binary")
    parser.add_argument("--work-dir", type=Path, required=True, help="existing directory for transient emitted programs")
    opts = parser.parse_args()
    binary = opts.binary.resolve(strict=True)
    library = (opts.library or binary.parent / "lib/tcalc_gslt.metta").resolve(strict=True)
    with TemporaryDirectory(prefix="scoped-departure-", dir=opts.work_dir.resolve(strict=True)) as scratch:
        trip, local = compile_cases(binary, library, Path(scratch))
        accepted = compare(binary, trip, reached=("1", "2"), fuel=512)
        refused = compare(binary, local, reached=(), fuel=512)
    positive = lowering_request(2)
    negative = lowering_request(1)
    require(("demand", "lower", positive) in accepted and
            ("answer", "lower", positive, wire_parcel(1)) in accepted,
            "departure did not preserve the outer and private variables")
    require(("demand", "lower", negative) in refused, "negative fixture never reached the lowering check")
    require(not any(a[:3] == ("answer", "lower", negative) for a in refused),
            "lowering succeeded on a reference to the receiver")
    require(not any(a[:2] == ("answer", "step") for a in refused),
            "the refused value still produced an authored step")


if __name__ == "__main__":
    main()
