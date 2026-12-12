#!/usr/bin/env python3
"""Live CeTTa GSLT module-crossing gate for the authored MicromathKernel.module.

Compiles the authored `Mettapedia/metta/gslt/module/MicromathKernel.module` through
CeTTa's maintained `lib/tcalc_gslt.metta` compiler with `(allocate "FreshSymbol")`
and verifies:
  1. `OpaqueRule` allocates real fresh atom `(nw z)` and extends `World0` -> `WorldOpaque`.
  2. `DefineRule` checks `InScope`, allocates `(nw z)`, extends `World0` -> `WorldDefine`,
     and publishes `(EQ (nw z) X Y X)` in the store.
  3. Out-of-scope operands (`f`, `x`, `y` missing from `InScope`) are refused (no step fires).
  4. Redeclaring existing symbols (`X`, `Y`) via `DefineAsRule` is refused (no step fires).
  5. `ConfigStep` lifts store transitions (`Proj1Rule`) cleanly inside `Config`.
"""

from __future__ import annotations

import subprocess
import sys
import tempfile
from pathlib import Path


SCRIPT_DIR = Path(__file__).resolve().parent
METTAPEDIA_ROOT = SCRIPT_DIR.parents[2]
AIHUB_ROOT = METTAPEDIA_ROOT.parent
CETTA_ROOT = AIHUB_ROOT / "hyperon" / "cetta-megalodon-source-20261104"
CETTA_BIN = CETTA_ROOT / "cetta"
MODULE_PATH = METTAPEDIA_ROOT / "metta" / "gslt" / "module" / "MicromathKernel.module"


def run_reach_case(
    work: Path,
    name: str,
    start: str,
    rels: str,
    marker_pat: str,
    expect_step: bool,
    expect_marker: bool,
) -> None:
    metta = work / f"{name}.metta"
    tcalc = work / f"{name}.tcalc"
    metta.write_text(
        f'!(import! &self "{CETTA_ROOT}/lib/tcalc_gslt.metta")\n'
        f'!(tcalc:gslt-reach-write-with LNil "{MODULE_PATH}" "" LNil "MmConfig" "{start}" 2 LNil {rels} "{tcalc}")\n',
        encoding="utf-8",
    )
    comp = subprocess.run([str(CETTA_BIN), str(metta)], capture_output=True, text=True, check=True)
    last = comp.stdout.strip().splitlines()[-1] if comp.stdout.strip() else comp.stderr.strip()
    if not last.startswith("(tcalc:gslt-written "):
        raise RuntimeError(f"[{name}] GSLT compilation failed: {last}")

    with tcalc.open("a", encoding="utf-8") as fh:
        fh.write(f"(rule marker.hit (read {marker_pat}) (make (marker hit)))\n")

    run = subprocess.run(
        [str(CETTA_BIN), "--lang", "tcalc", "--profile", "budget=5000000", str(tcalc)],
        capture_output=True,
        text=True,
        check=True,
    )
    out = run.stdout
    finished = "(finished true)" in out
    stepped = "(stepped)" in out
    hit = "(marker hit)" in out
    if not finished:
        raise RuntimeError(f"[{name}] run did not finish within budget")
    if stepped != expect_step or hit != expect_marker:
        raise RuntimeError(
            f"[{name}] mismatch: stepped={stepped} (expected {expect_step}), "
            f"marker={hit} (expected {expect_marker})"
        )
    print(f"  PASS [{name}]: compiled, finished=True, stepped={stepped}, marker={hit}")


def main() -> int:
    if not CETTA_BIN.exists():
        print(f"FAIL: CeTTa binary not found at {CETTA_BIN}", file=sys.stderr)
        return 1
    if not MODULE_PATH.exists():
        print(f"FAIL: MicromathKernel.module not found at {MODULE_PATH}", file=sys.stderr)
        return 1

    alloc_only = '(LCons (allocate "FreshSymbol") LNil)'
    inscope_xy = (
        '(LCons (allocate "FreshSymbol") '
        '(LCons ("InScope" (LCons "(World0)" (LCons "(X)" LNil))) '
        '(LCons ("InScope" (LCons "(World0)" (LCons "(Y)" LNil))) LNil)))'
    )
    inscope_x_only = (
        '(LCons (allocate "FreshSymbol") '
        '(LCons ("InScope" (LCons "(World0)" (LCons "(X)" LNil))) LNil))'
    )

    with tempfile.TemporaryDirectory(prefix="micromath_module_gslt_") as td:
        work = Path(td)
        print("Running live CeTTa GSLT module-crossing suite on MicromathKernel.module...")
        run_reach_case(
            work,
            "opaque_alloc_fresh_atom",
            "(AdmitOpaque (World0) (Store #{}))",
            alloc_only,
            '(reach $m (at $c $t (ap "Config" (cell (ap "WorldOpaque" (cell (ap "World0" nil) (cell (nw z) nil))) (cell (coll set nil none) nil)))))',
            expect_step=True,
            expect_marker=True,
        )
        run_reach_case(
            work,
            "define_alloc_and_publish_eq",
            "(AdmitDefine (X) (Y) (X) (World0) (Store #{}))",
            inscope_xy,
            '(reach $m (at $c $t (ap "Config" (cell (ap "WorldDefine" (cell (ap "World0" nil) (cell (nw z) (cell (ap "X" nil) (cell (ap "Y" nil) (cell (ap "X" nil) nil)))))) (cell (coll set (cell (ap "EQ" (cell (nw z) (cell (ap "X" nil) (cell (ap "Y" nil) (cell (ap "X" nil) nil))))) nil) none) nil)))))',
            expect_step=True,
            expect_marker=True,
        )
        run_reach_case(
            work,
            "out_of_scope_f_refused",
            "(AdmitDefine (Y) (X) (X) (World0) (Store #{}))",
            inscope_x_only,
            '(reach $m (at $c $t (ap "Config" $args)))',
            expect_step=False,
            expect_marker=False,
        )
        run_reach_case(
            work,
            "out_of_scope_x_refused",
            "(AdmitDefine (X) (Y) (X) (World0) (Store #{}))",
            inscope_x_only,
            '(reach $m (at $c $t (ap "Config" $args)))',
            expect_step=False,
            expect_marker=False,
        )
        run_reach_case(
            work,
            "out_of_scope_y_refused",
            "(AdmitDefine (X) (X) (Y) (World0) (Store #{}))",
            inscope_x_only,
            '(reach $m (at $c $t (ap "Config" $args)))',
            expect_step=False,
            expect_marker=False,
        )
        run_reach_case(
            work,
            "redeclare_X_refused",
            "(AdmitDefineAs (X) (X) (Y) (X) (World0) (Store #{}))",
            inscope_xy,
            '(reach $m (at $c $t (ap "Config" $args)))',
            expect_step=False,
            expect_marker=False,
        )
        run_reach_case(
            work,
            "redeclare_Y_refused",
            "(AdmitDefineAs (Y) (X) (Y) (X) (World0) (Store #{}))",
            inscope_xy,
            '(reach $m (at $c $t (ap "Config" $args)))',
            expect_step=False,
            expect_marker=False,
        )
        run_reach_case(
            work,
            "config_step_lifts_proj1",
            "(Config (World0) (AdmitProj1 (X) (Y) (Store #{})))",
            alloc_only,
            '(reach $m (at $c $t (ap "Config" (cell (ap "World0" nil) (cell (coll set (cell (ap "EQ" (cell (ap "X" nil) (cell (ap "X" nil) (cell (ap "X" nil) (cell (ap "Y" nil) nil))))) nil) none) nil)))))',
            expect_step=True,
            expect_marker=True,
        )
        run_reach_case(
            work,
            "config_step_lifts_proj2",
            "(Config (World0) (AdmitProj2 (X) (Y) (Store #{})))",
            alloc_only,
            '(reach $m (at $c $t (ap "Config" (cell (ap "World0" nil) (cell (coll set (cell (ap "EQ" (cell (ap "Y" nil) (cell (ap "Y" nil) (cell (ap "X" nil) (cell (ap "Y" nil) nil))))) nil) none) nil)))))',
            expect_step=True,
            expect_marker=True,
        )
        run_reach_case(
            work,
            "config_step_lifts_refl",
            "(Config (World0) (AdmitRefl (X) (Store #{})))",
            alloc_only,
            '(reach $m (at $c $t (ap "Config" (cell (ap "World0" nil) (cell (coll set (cell (ap "EQ" (cell (ap "X" nil) (cell (ap "X" nil) (cell (ap "X" nil) (cell (ap "Y" nil) nil))))) nil) none) nil)))))',
            expect_step=True,
            expect_marker=True,
        )
        sub1_store = "(Store #{(EQ (X) (Y) (Y) (X)), (EQ (Y) (X) (Y) (X))})"
        sub1_rels = (
            '(LCons (allocate "FreshSymbol") '
            f'(LCons ("collection-member" (LCons "{sub1_store}" (LCons "(EQ (X) (Y) (Y) (X))" LNil))) '
            f'(LCons ("collection-member" (LCons "{sub1_store}" (LCons "(EQ (Y) (X) (Y) (X))" LNil))) LNil)))'
        )
        run_reach_case(
            work,
            "config_step_lifts_sub1_with_reuse",
            f"(Config (World0) {sub1_store})",
            sub1_rels,
            '(reach $m (at $c $t (ap "Config" (cell (ap "World0" nil) (cell (coll set (cell (ap "EQ" (cell (ap "Y" nil) (cell (ap "Y" nil) (cell (ap "X" nil) (cell (ap "Y" nil) nil))))) $rest) none) nil)))))',
            expect_step=True,
            expect_marker=True,
        )

    print("PASS: MicromathKernel.module live CeTTa GSLT crossing suite (11/11 green).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
