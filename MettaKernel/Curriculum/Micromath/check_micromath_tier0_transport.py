#!/usr/bin/env python3
"""End-to-end 8-way lockstep differential and round-trip gate for Micromath Tier-0 transport.

Cross-checks four C execution paths against four Lean execution paths on identical scripts:
  C paths (via mm_crosscheck_driver):
    1. Micromath reference C kernel (tcalc-tier0/ref/kernel.c)
    2. tcalc Tier-0 Micromath runtime (tcalc-tier0/micromath_tcalc.c + tcalc.c)
    3. tcalc arena-compiled checkers (tc_fire_arena_3/4 via mm_sub*_verify)
    4. tcalc schema-compiled flat checker (tcalc-tier0/micromath_tcalc_gen.h)
  Lean paths (via TierZeroMicromathExport.lean):
    5. Lean InstructionSemantics.step
    6. Lean Tier-0 Scoped DAG (stepBackend .dag + whole-graph checkGraph + fromDAG?)
    7. Lean Tier-0 Specialized Flat (stepBackend .flat + Flat.machine + fromFlat?)
    8. Lean Tier-0 Cited Frames (stepBackend .frames) + Uncached Frames (toFrames?/fromFrames?)

Finally replays every `toInstructions?`-recompiled certificate back on the real C kernels.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
from pathlib import Path


SCRIPT_DIR = Path(__file__).resolve().parent
METTAPEDIA_ROOT = SCRIPT_DIR.parents[2]
TCALC_DIR = METTAPEDIA_ROOT / "MettaKernel" / "tcalc-tier0"
LEAN_ROOT = METTAPEDIA_ROOT / "lean" / "mettapedia"
C_DRIVER_SRC = SCRIPT_DIR / "mm_crosscheck_driver.c"
LEAN_RUNNER = SCRIPT_DIR / "TierZeroMicromathExport.lean"


def compile_c_driver(bin_path: Path) -> None:
    obj_kernel = bin_path.with_suffix(".kernel.o")
    cmd1 = [
        "gcc",
        "-O2",
        "-D_GNU_SOURCE",
        "-c",
        str(TCALC_DIR / "ref" / "kernel.c"),
        f"-I{TCALC_DIR / 'ref'}",
        "-o",
        str(obj_kernel),
    ]
    cmd2 = [
        "gcc",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-D_GNU_SOURCE",
        "-DTC_HAVE_GEN",
        f"-I{TCALC_DIR}",
        f"-I{TCALC_DIR / 'ref'}",
        str(C_DRIVER_SRC),
        str(TCALC_DIR / "tcalc.c"),
        str(TCALC_DIR / "micromath_tcalc.c"),
        str(obj_kernel),
        "-o",
        str(bin_path),
    ]
    subprocess.run(cmd1, check=True)
    subprocess.run(cmd2, check=True)
    if obj_kernel.exists():
        obj_kernel.unlink()


def build_test_script() -> list[str]:
    lines: list[str] = []

    # Suite 1: Authored fresh definitions, opaque allocation, chained sub1/sub2,
    # self-overwrite (dest = main = 0), and forward-referenced projections.
    lines += [
        "# Suite 1: authored fresh definitions + self-overwrite + forward projections",
        "RESET",
        "OPAQUE",                # frontier 2 (symbol 2)
        "DEF 2 1 0 0",           # frontier 3, slot 0 := (3, 2, 1, 0)
        "DEF 3 1 0 1",           # frontier 4, slot 1 := (4, 3, 1, 0)
        "PROJ2 1 0 2",           # slot 2 := (0, 1, 1, 0)
        "PROJ1 1 0 3",           # slot 3 := (1, 0, 1, 0)
        "SUB1 0 2 3 1 4",        # slot 4 := (4, 2, 0, 1)  [4 = 2]
        "SUB2 0 2 3 4 0",        # self-overwrite dest=main=0 -> (4, 3, 1, 0)
        "PROJ1 0 1 6",           # slot 6 := (0, 0, 0, 1)
        "PROJ2 0 1 7",           # slot 7 := (1, 1, 0, 1)
        "REFL 2 8",              # slot 8 := (2, 2, 0, 1)
        "SUB2 4 6 7 8 9",        # symmetry: slot 9 := (2, 4, 0, 1) [2 = 4]
        "PROJ1 17 19 5",         # forward-referenced unissued symbols accepted
        "PROJ2 100 200 10",      # forward-referenced unissued symbols accepted
        "REFL 999 11",           # forward-referenced unissued symbol accepted
        "SNAPSHOT 0 1 2 3 4 5 6 7 8 9 10 11 42",
        "CHECK_ROUNDTRIP 4 1",
        "CHECK_ROUNDTRIP 0 1",
        "CHECK_ROUNDTRIP 9 1",
        "CHECK_ROUNDTRIP 5 1",
    ]

    # Suite 2: Forward-reference boundary refusals on all 3 operand positions of DEF
    lines += [
        "# Suite 2: forward-reference boundary on DEF (all 3 positions refused; state preserved)",
        "RESET",
        "PROJ1 0 1 0",           # sentinel claim in slot 0
        "DEF 2 0 1 0",           # REF: f=2 > frontier=1
        "DEF 0 2 1 0",           # REF: x=2 > frontier=1
        "DEF 0 1 2 0",           # REF: y=2 > frontier=1
        "SNAPSHOT 0 1",
        "OPAQUE",                # frontier 2
        "DEF 3 2 1 0",           # REF: f=3 > frontier=2
        "DEF 2 3 1 0",           # REF: x=3 > frontier=2
        "DEF 2 1 3 0",           # REF: y=3 > frontier=2
        "SNAPSHOT 0 1",
        "DEF 2 1 0 0",           # ACC: frontier 3, slot 0 := (3, 2, 1, 0)
        "DEF 4 3 2 0",           # REF: f=4 > frontier=3, slot 0 preserved
        "DEF 3 2 0 1",           # ACC: frontier 4, slot 1 := (4, 3, 2, 0)
        "SNAPSHOT 0 1 2",
        "CHECK_ROUNDTRIP 1 1",
    ]

    # Suite 3: Reusable slot overwrites, all aliasing positions, unset-slot default (0,0,0,0),
    # and sharing vs uncached frame blowup.
    lines += [
        "# Suite 3: unset defaults, self-aliasing on every premise slot, and stacked reuse",
        "RESET",
        "SNAPSHOT 0 7 99 1025",
        "SUB1 99 99 99 99 99",   # total self-alias on unset slot -> ACC (0,0,0,0)
        "SUB2 99 99 99 99 99",   # total self-alias on unset slot -> ACC (0,0,0,0)
        "SNAPSHOT 0 7 99 1025",
        "CHECK_ROUNDTRIP 99 1",
        # Stacked 4-way self-reuse on slot 0 (4 DAG nodes vs 171 uncached frame cmds)
        "RESET",
        "SUB1 0 0 0 0 0",
        "SUB1 0 0 0 0 0",
        "SUB1 0 0 0 0 0",
        "SNAPSHOT 0",
        "CHECK_ROUNDTRIP 0 1",
        # Non-trivial aliasing across each of dest=m, dest=u, dest=v, dest=x with distinct claims
        "RESET",
        "OPAQUE",                # 2 = t
        "OPAQUE",                # 3 = u
        "OPAQUE",                # 4 = v
        "OPAQUE",                # 5 = a
        "OPAQUE",                # 6 = b
        "DEF 2 3 4 0",           # 7 = x := t(u,v) in slot 0
        "DEF 3 5 6 1",           # 8 = u1 := u(a,b) in slot 1
        "DEF 4 5 6 2",           # 9 = v1 := v(a,b) in slot 2
        "DEF 7 5 6 3",           # 10 = x1 := x(a,b) in slot 3
        "SUB1 0 1 2 3 0",        # alias dest=m=0 -> slot 0 becomes (10, 2, 8, 9)
        "SNAPSHOT 0 1 2 3",
        "DEF 2 3 4 0",           # restore main (11 = x' := t(u,v)) in slot 0
        "DEF 11 5 6 3",          # 12 = x1' := x'(a,b) in slot 3
        "SUB1 0 1 2 3 1",        # alias dest=u=1 -> slot 1 becomes (12, 2, 8, 9)
        "SNAPSHOT 0 1 2 3",
        "DEF 3 5 6 1",           # restore u1 (13) in slot 1
        "SUB1 0 1 2 3 2",        # alias dest=v=2 -> slot 2 becomes (12, 2, 13, 9)
        "SNAPSHOT 0 1 2 3",
        "DEF 4 5 6 2",           # restore v1 (14) in slot 2
        "SUB1 0 1 2 3 3",        # alias dest=x=3 -> slot 3 becomes (12, 2, 13, 14)
        "SNAPSHOT 0 1 2 3",
        "SUB2 0 1 2 3 3",        # alias dest=x=3 for sub2 -> slot 3 becomes (12, 11, 5, 6)
        "SNAPSHOT 0 1 2 3",
        "CHECK_ROUNDTRIP 3 1",
    ]

    # Suite 4: All 14 single-guard mutations (7 for sub1, 7 for sub2) constructed purely
    # from legal OPAQUE + DEF operations (no trusted _set_thm).
    lines += [
        "# Suite 4: all 14 single-guard mutations built purely with legal OPAQUE + DEF",
        "RESET",
        "OPAQUE",                # 2 = t
        "OPAQUE",                # 3 = u
        "OPAQUE",                # 4 = v
        "OPAQUE",                # 5 = a
        "OPAQUE",                # 6 = b
        "OPAQUE",                # 7 = sentinel
        "DEF 2 3 4 0",           # 8 = x := t(u,v)         slot 0: (8, 2, 3, 4)
        "DEF 3 5 6 1",           # 9 = u1 := u(a,b)        slot 1: (9, 3, 5, 6)
        "DEF 4 5 6 2",           # 10 = v1 := v(a,b)       slot 2: (10, 4, 5, 6)
        "DEF 8 5 6 3",           # 11 = x1_s1 := x(a,b)    slot 3: (11, 8, 5, 6)
        "DEF 2 9 10 4",          # 12 = x1_s2 := t(u1,v1)  slot 4: (12, 2, 9, 10)
        "SUB1 0 1 2 3 10",       # baseline valid sub1 -> ACC (11, 2, 9, 10)
        "SUB2 0 1 2 4 11",       # baseline valid sub2 -> ACC (12, 8, 5, 6)
        "PROJ1 7 2 12",          # canary in dest slot 12: must remain untouched by every refusal
        # 7 single-guard mutations for sub1:
        "DEF 7 5 6 20",          # mut 0: left.f != main.x (7 vs 3)
        "SUB1 0 20 2 3 12",      # REF
        "DEF 7 5 6 21",          # mut 1: right.f != main.y (7 vs 4)
        "SUB1 0 1 21 3 12",      # REF
        "DEF 4 7 6 22",          # mut 2: right.x != left.x (7 vs 5)
        "SUB1 0 1 22 3 12",      # REF
        "DEF 4 5 7 23",          # mut 3: right.y != left.y (7 vs 6)
        "SUB1 0 1 23 3 12",      # REF
        "DEF 7 5 6 24",          # mut 4: result.f != main.out (7 vs 8)
        "SUB1 0 1 2 24 12",      # REF
        "DEF 8 7 6 25",          # mut 5: result.x != left.x (7 vs 5)
        "SUB1 0 1 2 25 12",      # REF
        "DEF 8 5 7 26",          # mut 6: result.y != left.y (7 vs 6)
        "SUB1 0 1 2 26 12",      # REF
        # 7 single-guard mutations for sub2:
        "SUB2 0 20 2 4 12",      # mut 0: left.f != main.x -> REF
        "SUB2 0 1 21 4 12",      # mut 1: right.f != main.y -> REF
        "SUB2 0 1 22 4 12",      # mut 2: right.x != left.x -> REF
        "SUB2 0 1 23 4 12",      # mut 3: right.y != left.y -> REF
        "DEF 7 9 10 27",         # mut 4: result.f != main.f (7 vs 2)
        "SUB2 0 1 2 27 12",      # REF
        "DEF 2 7 10 28",         # mut 5: result.x != left.out (7 vs 9)
        "SUB2 0 1 2 28 12",      # REF
        "DEF 2 9 7 29",          # mut 6: result.y != right.out (7 vs 10)
        "SUB2 0 1 2 29 12",      # REF
        # Swapped premises & wrong-rule cross-checks:
        "SUB1 0 2 1 3 12",       # swapped u/v -> REF
        "SUB1 0 1 2 4 12",       # sub2 result fed to sub1 -> REF
        "SUB2 0 1 2 3 12",       # sub1 result fed to sub2 -> REF
        "SNAPSHOT 0 1 2 3 4 10 11 12",
        "CHECK_ROUNDTRIP 10 1",
        "CHECK_ROUNDTRIP 11 1",
        "CHECK_ROUNDTRIP 12 1",
    ]

    # Suite 5: Deterministic mixed adversarial fuzz corpus (1,000 instructions)
    lines += [
        "# Suite 5: deterministic 1000-instruction mixed adversarial fuzz corpus",
        "RESET",
    ]
    rng = 0x243F6A8885A308D3

    def nxt(mod: int) -> int:
        nonlocal rng
        rng ^= (rng << 13) & 0xFFFFFFFFFFFFFFFF
        rng ^= (rng >> 7) & 0xFFFFFFFFFFFFFFFF
        rng ^= (rng << 17) & 0xFFFFFFFFFFFFFFFF
        return rng % mod

    frontier = 1
    for i in range(1000):
        k = nxt(100)
        dest = nxt(16)
        if k < 4:
            lines.append("OPAQUE")
            frontier += 1
        elif k < 14:
            # Mix legal definitions (within frontier) and boundary-violating definitions (frontier+1)
            bound = frontier + 2
            f, x, y = nxt(bound), nxt(bound), nxt(bound)
            lines.append(f"DEF {f} {x} {y} {dest}")
            if f <= frontier and x <= frontier and y <= frontier:
                frontier += 1
        elif k < 24:
            x, y = nxt(frontier + 4), nxt(frontier + 4)
            lines.append(f"PROJ1 {x} {y} {dest}")
        elif k < 34:
            x, y = nxt(frontier + 4), nxt(frontier + 4)
            lines.append(f"PROJ2 {x} {y} {dest}")
        elif k < 42:
            a = nxt(frontier + 4)
            lines.append(f"REFL {a} {dest}")
        elif k < 71:
            # Bias toward small slot pool + occasional unset slot 17
            m, u, v, x = nxt(18), nxt(18), nxt(18), nxt(18)
            lines.append(f"SUB1 {m} {u} {v} {x} {dest}")
        else:
            m, u, v, x = nxt(18), nxt(18), nxt(18), nxt(18)
            lines.append(f"SUB2 {m} {u} {v} {x} {dest}")
        if (i + 1) % 200 == 0:
            lines.append("SNAPSHOT 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 100")

    lines += [
        "CHECK_ROUNDTRIP 0 0",
        "CHECK_ROUNDTRIP 5 0",
        "CHECK_ROUNDTRIP 15 0",
        "CHECK_ROUNDTRIP 100 1",
    ]

    # Suite 6: High-hit tight-vocabulary fuzz (symbols 0..3 + fresh DEFs + frequent aliasing)
    # Ensures abundant accepted SUB1/SUB2 inferences alongside near-miss refusals.
    lines += [
        "# Suite 6: tight-vocabulary high-hit SUB1/SUB2 + fresh-DEF + aliasing fuzz (500 ops)",
        "RESET",
        "OPAQUE",                # 2
        "DEF 2 1 0 0",           # 3 := 2(1,0)
        "DEF 2 0 1 1",           # 4 := 2(0,1)
        "PROJ1 0 1 2",           # 0 = 0(0,1)
        "PROJ2 0 1 3",           # 1 = 1(0,1)
        "PROJ1 1 0 4",           # 1 = 0(1,0)
        "PROJ2 1 0 5",           # 0 = 1(1,0)
        "REFL 2 6",              # 2 = 2(0,1)
        "REFL 3 7",              # 3 = 3(0,1)
    ]
    sym_pool = [0, 1, 2, 3, 4]
    f6 = 4
    for i in range(500):
        k = nxt(100)
        dest = nxt(8)
        if k < 4:
            a, b, c = sym_pool[nxt(len(sym_pool))], sym_pool[nxt(len(sym_pool))], sym_pool[nxt(len(sym_pool))]
            lines.append(f"DEF {a} {b} {c} {dest}")
            f6 += 1
        elif k < 10:
            a, b = nxt(2), nxt(2)
            lines.append(f"PROJ1 {a} {b} {dest}")
        elif k < 16:
            a, b = nxt(2), nxt(2)
            lines.append(f"PROJ2 {a} {b} {dest}")
        elif k < 22:
            a = nxt(4)
            lines.append(f"REFL {a} {dest}")
        elif k < 61:
            m, u, v, x = nxt(9), nxt(9), nxt(9), nxt(9)
            lines.append(f"SUB1 {m} {u} {v} {x} {dest}")
        else:
            m, u, v, x = nxt(9), nxt(9), nxt(9), nxt(9)
            lines.append(f"SUB2 {m} {u} {v} {x} {dest}")
        if (i + 1) % 250 == 0:
            lines.append("SNAPSHOT 0 1 2 3 4 5 6 7 8 99")

    lines += [
        "CHECK_ROUNDTRIP 0 0",
        "CHECK_ROUNDTRIP 3 0",
        "CHECK_ROUNDTRIP 7 0",
    ]

    # Suite 7: 50 randomized DEF-backed valid SUB1/SUB2 chains with randomized aliasing
    # (dest frequently colliding with main/left/right/result) and randomized guard faults.
    lines += [
        "# Suite 7: 50 randomized DEF-backed valid SUB1/SUB2 + aliasing + fault-injection rounds",
        "RESET",
        "OPAQUE",  # 2
        "OPAQUE",  # 3
        "OPAQUE",  # 4
        "OPAQUE",  # 5
        "OPAQUE",  # 6
        "OPAQUE",  # 7 (sentinel)
    ]
    f7 = 7
    for r in range(50):
        t = 2 + nxt(5)
        u = 2 + nxt(5)
        v = 2 + nxt(5)
        a = 2 + nxt(5)
        b = 2 + nxt(5)
        # Define x := t(u,v), u1 := u(a,b), v1 := v(a,b), x1 := x(a,b)
        lines.append(f"DEF {t} {u} {v} 0")
        f7 += 1
        x_sym = f7
        lines.append(f"DEF {u} {a} {b} 1")
        f7 += 1
        u1_sym = f7
        lines.append(f"DEF {v} {a} {b} 2")
        f7 += 1
        v1_sym = f7
        lines.append(f"DEF {x_sym} {a} {b} 3")
        f7 += 1
        # Choose an aliasing destination from {0, 1, 2, 3, 4} for SUB1
        d1 = nxt(5)
        lines.append(f"SUB1 0 1 2 3 {d1}")
        # Rebuild the overwritten slot if needed so SUB2 succeeds with its own aliasing dest
        if d1 == 0:
            lines.append(f"DEF {t} {u} {v} 0")
            f7 += 1
            x_sym = f7
            lines.append(f"DEF {t} {u1_sym} {v1_sym} 4")
            f7 += 1
            d2 = nxt(5)
            lines.append(f"SUB2 0 1 2 4 {d2}")
        elif d1 == 1:
            lines.append(f"DEF {u} {a} {b} 1")
            f7 += 1
            u1_sym = f7
            lines.append(f"DEF {t} {u1_sym} {v1_sym} 4")
            f7 += 1
            d2 = nxt(5)
            lines.append(f"SUB2 0 1 2 4 {d2}")
        elif d1 == 2:
            lines.append(f"DEF {v} {a} {b} 2")
            f7 += 1
            v1_sym = f7
            lines.append(f"DEF {t} {u1_sym} {v1_sym} 4")
            f7 += 1
            d2 = nxt(5)
            lines.append(f"SUB2 0 1 2 4 {d2}")
        else:
            # Slot d1 holds (x1, t, u1, v1) directly from SUB1 -> feed straight into SUB2!
            d2 = nxt(5)
            lines.append(f"SUB2 0 1 2 {d1} {d2}")
        if (r + 1) % 25 == 0:
            lines.append("SNAPSHOT 0 1 2 3 4 5")

    lines += [
        "CHECK_ROUNDTRIP 0 0",
        "CHECK_ROUNDTRIP 3 0",
        "CHECK_ROUNDTRIP 4 0",
    ]
    return lines


def parse_lean_output(stdout: str) -> tuple[list[str], list[str], list[tuple[int, int, tuple[int, int, int, int], list[str]]]]:
    trace_lines: list[str] = []
    roundtrip_summaries: list[str] = []
    recompiled_blocks: list[tuple[int, int, tuple[int, int, int, int], list[str]]] = []

    in_block = False
    cur_meta: tuple[int, int, tuple[int, int, int, int]] | None = None
    cur_ops: list[str] = []

    for line in stdout.splitlines():
        if line.startswith("RECOMPILED_BEGIN "):
            parts = line.split()
            dest = int(parts[1])
            frontier = int(parts[2])
            claim = (int(parts[3]), int(parts[4]), int(parts[5]), int(parts[6]))
            cur_meta = (dest, frontier, claim)
            cur_ops = []
            in_block = True
        elif line == "RECOMPILED_END":
            assert cur_meta is not None
            recompiled_blocks.append((cur_meta[0], cur_meta[1], cur_meta[2], cur_ops))
            in_block = False
            cur_meta = None
        elif in_block:
            cur_ops.append(line)
        elif line.startswith("ROUNDTRIP_OK "):
            roundtrip_summaries.append(line)
        else:
            trace_lines.append(line)

    return trace_lines, roundtrip_summaries, recompiled_blocks


def main() -> int:
    with tempfile.TemporaryDirectory(prefix="micromath_tier0_") as td:
        tmp = Path(td)
        c_bin = tmp / "mm_crosscheck_driver"
        script_path = tmp / "workload.mmscript"

        print("[1/4] Compiling C 4-way Micromath driver (ref/kernel.c + micromath_tcalc.c + arena-gen + schema-gen)...")
        compile_c_driver(c_bin)

        script_lines = build_test_script()
        script_path.write_text("\n".join(script_lines) + "\n", encoding="utf-8")

        print(f"[2/4] Running C 4-way driver on {len(script_lines)} script lines...")
        c_res = subprocess.run([str(c_bin), str(script_path)], capture_output=True, text=True, check=True)
        c_trace = c_res.stdout.splitlines()

        print("[3/4] Running Lean 4-way runner (InstructionSemantics + DAG + Flat + Cited/Uncached Frames)...")
        lean_res = subprocess.run(
            ["lake", "env", "lean", "--run", str(LEAN_RUNNER), "trace", str(script_path)],
            cwd=str(LEAN_ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        lean_trace, rt_summaries, recompiled_blocks = parse_lean_output(lean_res.stdout)

        if len(c_trace) != len(lean_trace):
            print(f"FAIL: trace length mismatch: C={len(c_trace)} vs Lean={len(lean_trace)}", file=sys.stderr)
            return 1

        step_acc = 0
        step_ref = 0
        snap_count = 0
        script_ops = [
            ln.split()[0]
            for ln in script_lines
            if ln and not ln.startswith("#") and ln.split()[0] not in ("RESET", "SNAPSHOT", "CHECK_ROUNDTRIP")
        ]
        op_counts: dict[tuple[str, str], int] = {}
        step_cursor = 0
        for idx, (cl, ll) in enumerate(zip(c_trace, lean_trace)):
            if cl != ll:
                print(f"FAIL: 8-way divergence at output line {idx}:\n  C   : {cl}\n  Lean: {ll}", file=sys.stderr)
                return 1
            if cl.startswith("STEP "):
                verdict = cl.split()[2]
                op_name = script_ops[step_cursor]
                step_cursor += 1
                op_counts[(op_name, verdict)] = op_counts.get((op_name, verdict), 0) + 1
                if verdict == "ACC":
                    step_acc += 1
                elif verdict == "REF":
                    step_ref += 1
            elif cl.startswith("SNAP "):
                snap_count += 1

        breakdown = ", ".join(
            f"{op}:{op_counts.get((op, 'ACC'), 0)}acc/{op_counts.get((op, 'REF'), 0)}ref"
            for op in ("OPAQUE", "DEF", "PROJ1", "PROJ2", "REFL", "SUB1", "SUB2")
        )
        print(
            f"  PASS 8-way forward lockstep: {step_acc + step_ref} instructions "
            f"({step_acc} accepted, {step_ref} refused), {snap_count} full-table snapshots identical."
        )
        print(f"  Per-op coverage: {breakdown}")

        print(f"[4/4] Replaying {len(recompiled_blocks)} Tier-0 recompiled certificates back onto real C kernels...")
        for bidx, (dest_slot, expected_frontier, expected_claim, ops) in enumerate(recompiled_blocks):
            rt_script = tmp / f"recompiled_{bidx}.mmscript"
            rt_lines = ops + [f"SNAPSHOT {dest_slot}"]
            rt_script.write_text("\n".join(rt_lines) + "\n", encoding="utf-8")
            replay_res = subprocess.run([str(c_bin), str(rt_script)], capture_output=True, text=True, check=True)
            replay_lines = replay_res.stdout.splitlines()
            for rline in replay_lines:
                if rline.startswith("STEP ") and rline.split()[2] != "ACC":
                    print(f"FAIL: recompiled block {bidx} had C refusal: {rline}", file=sys.stderr)
                    return 1
            expected_snap = (
                f"SNAP {expected_frontier} {dest_slot}:"
                f"({expected_claim[0]},{expected_claim[1]},{expected_claim[2]},{expected_claim[3]})"
            )
            if not replay_lines or replay_lines[-1] != expected_snap:
                print(
                    f"FAIL: recompiled block {bidx} snapshot mismatch:\n"
                    f"  expected: {expected_snap}\n  got     : {replay_lines[-1] if replay_lines else '<empty>'}",
                    file=sys.stderr,
                )
                return 1

        for summary in rt_summaries:
            print(f"  {summary}")
        print(
            f"PASS: Micromath Tier-0 8-way differential + {len(recompiled_blocks)} bidirectional "
            f"C/Lean round-trips green (0 divergences, 0 unexpected refusals)."
        )
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
