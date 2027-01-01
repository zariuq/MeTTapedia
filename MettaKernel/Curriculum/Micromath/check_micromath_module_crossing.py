#!/usr/bin/env python3
"""Exercise the authored Micromath rules through CeTTa's GSLT compiler.

Each target describes the whole configuration after one step, including
the fresh name, the Store constructor and all prior equations. Relation
facts supply the environment. The compiled module supplies the steps.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import tempfile
from pathlib import Path


PROJECT = Path(__file__).resolve().parents[3]
MODULE = PROJECT / "metta/gslt/module/MicromathKernel.module"


def cells(*items: str) -> str:
    tail = "nil"
    for item in reversed(items):
        tail = f"(cell {item} {tail})"
    return tail


def app(name: str, *args: str) -> str:
    return f'(ap "{name}" {cells(*args)})'


def configuration(world: str, *claims: str) -> str:
    store = app("Store", f"(coll set {cells(*claims)} none)")
    return app("Config", world, store)


def facts(*entries: str) -> str:
    tail = "LNil"
    for entry in reversed(entries):
        tail = f"(LCons {entry} {tail})"
    return tail


def cases():
    x, y, world, new = app("X"), app("Y"), app("World0"), "(nw z)"
    allocate = '(allocate "FreshSymbol")'
    has_x = '("InScope" (LCons "(World0)" (LCons "(X)" LNil)))'
    has_y = '("InScope" (LCons "(World0)" (LCons "(Y)" LNil)))'
    only_x = facts(allocate, has_x)
    both = facts(allocate, has_x, has_y)

    yield ("opaque_alloc_fresh_atom", "(AdmitOpaque (World0) (Store #{}))", facts(allocate),
           configuration(app("WorldOpaque", world, new)))
    yield ("define_alloc_and_publish_eq", "(AdmitDefine (X) (Y) (X) (World0) (Store #{}))", both,
           configuration(app("WorldDefine", world, new, x, y, x), app("EQ", new, x, y, x)))
    for place, operands in (("f", "(Y) (X) (X)"), ("x", "(X) (Y) (X)"), ("y", "(X) (X) (Y)")):
        yield (f"out_of_scope_{place}_refused",
               f"(AdmitDefine {operands} (World0) (Store #{{}}))", only_x, None)
    for symbol in ("X", "Y"):
        yield (f"redeclare_{symbol}_refused",
               f"(AdmitDefineAs ({symbol}) (X) (Y) (X) (World0) (Store #{{}}))", both, None)

    for label, cmd, result in (
        ("proj1", "AdmitProj1 (X) (Y)", app("EQ", x, x, x, y)),
        ("proj2", "AdmitProj2 (X) (Y)", app("EQ", y, y, x, y)),
        ("refl", "AdmitRefl (X)", app("EQ", x, x, x, y)),
    ):
        yield (f"config_step_lifts_{label}", f"(Config (World0) ({cmd} (Store #{{}})))",
               facts(allocate), configuration(world, result))

    # The first argument of collection-member is the set inside Store.
    # A premise can use the same member twice. A missing member is fatal.
    def members(collection, *rows):
        return facts(allocate, *(f'("collection-member" (LCons "{collection}" (LCons "{row}" LNil)))'
                                 for row in rows))

    a, b = "(EQ (X) (Y) (Y) (X))", "(EQ (Y) (X) (Y) (X))"
    claims = f"#{{{a}, {b}}}"
    start = f"(Config (World0) (Store {claims}))"
    yield ("config_step_lifts_sub1_with_reuse", start, members(claims, a, b),
           configuration(world, app("EQ", y, y, x, y), app("EQ", x, y, y, x), app("EQ", y, x, y, x)))
    yield "missing_member", start, members(claims, a), None
    yield "wrong_collection", start, members(f"(Store {claims})", a, b), None

    rows = ("(EQ (X) (X) (X) (X))", "(EQ (X) (X) (Y) (Y))", "(EQ (X) (Y) (X) (Y))")
    claims = "#{" + ", ".join(rows) + "}"
    yield ("config_step_lifts_sub2", f"(Config (World0) (Store {claims}))", members(claims, *rows),
           configuration(world, app("EQ", x, x, x, y), app("EQ", x, x, x, x),
                         app("EQ", x, x, y, y), app("EQ", x, y, x, y)))


def run_case(cetta: Path, compiler: Path, work: Path, name: str, start: str, relations: str,
             expected: str | None) -> None:
    metta = work / f"{name}.metta"
    tcalc = work / f"{name}.tcalc"
    metta.write_text(
        f'!(import! &self {json.dumps(str(compiler))})\n'
        f'!(tcalc:gslt-reach-write-with LNil {json.dumps(str(MODULE))} "" LNil "MmConfig" '
        f'{json.dumps(start)} 1 LNil {relations} {json.dumps(str(tcalc))})\n',
        encoding="utf-8",
    )
    comp = subprocess.run([cetta, "--lang", "petta", metta], capture_output=True, text=True, check=True)
    if not any(line.startswith("(tcalc:gslt-written ") for line in comp.stdout.splitlines()):
        raise RuntimeError(f"[{name}] compilation failed\n{comp.stdout}{comp.stderr}")
    if expected is not None:
        with tcalc.open("a", encoding="utf-8") as fh:
            fh.write(f'(rule marker.hit (read (reach z (at nil (tc "MmConfig") {expected}))) '
                     '(make (marker hit)))\n')
    out = subprocess.check_output(
        [cetta, "--lang", "tcalc", "--profile", "budget=5000000", tcalc], text=True,
    )
    if "(finished true)" not in out:
        raise RuntimeError(f"[{name}] incomplete search")
    stepped, hit = "(stepped)" in out, "(marker hit)" in out
    if stepped != (expected is not None) or hit != (expected is not None):
        raise RuntimeError(f"[{name}] stepped={stepped}, marker={hit}, expected={expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta-source", type=Path, default=PROJECT.parent / "hyperon/lean-arena")
    parser.add_argument("--cetta", type=Path, help="override the executable in the CeTTa checkout")
    args = parser.parse_args()
    cetta = (args.cetta or args.cetta_source / "cetta").resolve(strict=True)
    compiler = (args.cetta_source / "lib/tcalc_gslt.metta").resolve(strict=True)
    tests = list(cases())
    with tempfile.TemporaryDirectory(prefix="micromath_module_gslt_") as td:
        for case in tests:
            run_case(cetta, compiler, Path(td), *case)
            print(f"PASS {case[0]}")
    print(f"MicromathKernel.module passed {len(tests)} reachability checks.")


if __name__ == "__main__":
    main()
