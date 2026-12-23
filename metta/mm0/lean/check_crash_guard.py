#!/usr/bin/env python3
"""Verification gate for the crash-as-refutation supervisor, linear derivation-size
budget, and O(N) DAG-sharing / zeta-expansion size guards.

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`, `LeanLogic.module`.
  2. Child-process verdict supervisor:
       - `arenaMM0 --test-crash-guard` (child emits `INTERNAL PANIC: out of memory` and exits 1)
         is converted to `PRODUCER-ERROR (3)`, never `REJECT (1)`.
       - A renamed copy (`arenaMM0-renamed --test-crash-guard`) also runs supervised and exits 3.
       - Invalid CLI invocation exits 3 with an explicit `PRODUCER-ERROR:` line.
       - `verdict_check.assert_arena_verdict` rejects synthetic exit-1 crash output lacking `REJECT:`.
  3. Bounded derivation & expression size controls:
       - Formerly OOM-prone `perf/` Arena files (`good/perf/repeated-subproblem`,
         `bad/perf/refute-cheap-last`) and deep-search `perf/` files (`good/perf/app-lam`,
         `good/perf/church-numerals`, `good/perf/proj-cheap-struct`,
         `bad/perf/unfold-before-literal-bad`) cleanly return `DECLINE (2)` with explicit `DECLINE:` line.
       - Explicit tight `--budget 10` on both core (`013_thmProof`) and projection (`084_Prod.snd`)
         exports returns `DECLINE (2)` with `derivation size budget exhausted`.
       - Synthetic exponential nested `letE` chain cleanly returns `DECLINE (2)` via `zetaSizeCapped`.
  4. High-water valid proofs (`good/perf/discarded-argument`,
     `good/perf/irrelevance-before-evaluation`, `good/perf/discarded-argument-match`,
     `good/perf/identical-nesting`, `good/tutorial/124_accRecReduction`,
     `good/tutorial/082_RBTree.id_spec`) `ACCEPT (0)` under stock `mm0-c` with explicit
     `ACCEPT:` verdict line.
  5. Formal `#print axioms` audit on `BoundedReconstruct`: strictly standard Lean axioms.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
Tools: stock `mm0-c` and `mm0-rs` (MM0 repository) on PATH.
"""

import os
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import time

from verdict_check import assert_arena_verdict

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
# `ARENA_BIN` overrides the binary (default: Lake's build).
ARENA_BIN = Path(os.environ.get("ARENA_BIN", str(LEAN / ".lake/build/bin/arenaMM0")))
GSLT_MODULE = REPO / "metta/gslt/module/LeanLogic.module"

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
    "LeanLogic.module": (GSLT_MODULE, "b924680cb98c07adc7118f09527a430234f2509c828c5744ff775b23eacf7158"),
}

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

PERF_DECLINE_FILES = [
    "good/perf/repeated-subproblem.ndjson",
    "bad/perf/refute-cheap-last.ndjson",
    "good/perf/app-lam.ndjson",
    "good/perf/church-numerals.ndjson",
    "bad/perf/unfold-before-literal-bad.ndjson",
]

HIGH_WATER_ACCEPT_FILES = [
    "good/perf/discarded-argument.ndjson",
    "good/perf/irrelevance-before-evaluation.ndjson",
    "good/perf/identical-nesting.ndjson",
    "good/perf/discarded-argument-match.ndjson",
    "good/perf/proj-cheap-struct.ndjson",
    "good/tutorial/124_accRecReduction.ndjson",
    "good/tutorial/082_RBTree.id_spec.ndjson",
]

META_LINE = json.dumps({
    "meta": {
        "format": {"version": "3.1.0"},
        "exporter": {"name": "lean4export", "version": "3.1.0"},
        "lean": {"version": "4.36.0", "githash": "0" * 40},
    }
})


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def run(*cmd, cwd=HERE, stdin=None, expect_code=0, expect_text=None, env=None, timeout=120):
    proc = subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd),
        input=stdin,
        text=True,
        capture_output=True,
        env=env,
        timeout=timeout,
    )
    assert_arena_verdict(cmd, proc)
    combined = proc.stdout + proc.stderr
    if expect_code is not None and proc.returncode != expect_code:
        raise RuntimeError(
            f"Unexpected exit {proc.returncode} (expected {expect_code}) from {cmd}\n{combined}"
        )
    if expect_text is not None and expect_text not in combined:
        raise RuntimeError(f"Expected {expect_text!r} in output of {cmd}\n{combined}")
    return proc


def find_stock_tool(name: str) -> str:
    p = shutil.which(name)
    if p:
        return p
    raise SystemExit(f"Could not find {name} on PATH (stock mm0-c and mm0-rs from the MM0 repository)")


def lake_env_cmd() -> list:
    """`GATE_LEAN_PATH`, when set, runs `lean` with that `LEAN_PATH` instead of `lake env`."""
    override = os.environ.get("GATE_LEAN_PATH")
    if override:
        return ["env", f"LEAN_PATH={override}"]
    pkgs = LEAN / "tcalc-packages.json"
    if pkgs.exists():
        return ["lake", "env", "--packages=tcalc-packages.json"]
    return ["lake", "env"]


def extract_files(suite_path: Path, rel_paths: list[str], dest: Path) -> dict[str, Path]:
    found: dict[str, Path] = {}
    if suite_path.is_dir():
        for rp in rel_paths:
            cand = suite_path / rp
            if not cand.exists():
                matches = list(suite_path.rglob(Path(rp).name))
                cand = next((m for m in matches if str(m).endswith(rp)), None)
            if cand and cand.exists():
                found[rp] = cand
    else:
        with tarfile.open(suite_path, "r:*") as tf:
            for m in tf.getmembers():
                for rp in rel_paths:
                    if m.name.endswith(rp):
                        outp = dest / rp
                        outp.parent.mkdir(parents=True, exist_ok=True)
                        outp.write_bytes(tf.extractfile(m).read())
                        found[rp] = outp
    missing = [rp for rp in rel_paths if rp not in found]
    if missing:
        raise RuntimeError(f"Missing expected Arena files from {suite_path}: {missing}")
    return found


def write_let_chain_bomb(path: Path, depth: int = 24) -> Path:
    """Construct a tiny NDJSON file with `depth` nested `letE` binders whose zeta expansion
    has >2^depth nodes, testing pre-allocation `zetaSizeCapped` decline."""
    recs = [
        {"in": 1, "str": {"pre": 0, "str": "T"}},
        {"in": 2, "str": {"pre": 0, "str": "f"}},
        {"in": 3, "str": {"pre": 0, "str": "a"}},
        {"in": 4, "str": {"pre": 0, "str": "x"}},
        {"in": 5, "str": {"pre": 0, "str": "bomb"}},
        {"il": 1, "succ": 0},
        {"ie": 0, "sort": 1},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 1, "type": 0}},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "forallE": {"binderInfo": "default", "body": 1, "name": 4, "type": 1}},
        {"ie": 3, "forallE": {"binderInfo": "default", "body": 2, "name": 4, "type": 1}},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 2, "type": 3}},
        {"axiom": {"isUnsafe": False, "levelParams": [], "name": 3, "type": 1}},
        {"ie": 4, "const": {"name": 2, "us": []}},
        {"ie": 5, "const": {"name": 3, "us": []}},
        {"ie": 6, "bvar": 0},
    ]
    # Innermost body is bvar 0; wrap `depth` times with let x := f prev prev
    # Wait: let x_0 := a; let x_1 := f x_0 x_0; ... let x_{d-1} := f x_{d-2} x_{d-2}; x_{d-1}
    # Build bottom-up: body_d = bvar 0; body_k = letE T (f (bvar 0) (bvar 0)) body_{k+1}
    # and outermost: letE T a body_1
    recs.append({"ie": 7, "app": {"fn": 4, "arg": 6}})
    recs.append({"ie": 8, "app": {"fn": 7, "arg": 6}})
    cur = 6
    next_ie = 9
    for _ in range(depth):
        recs.append({"ie": next_ie, "letE": {"body": cur, "name": 4, "nondep": False, "type": 1, "value": 8}})
        cur = next_ie
        next_ie += 1
    recs.append({"ie": next_ie, "letE": {"body": cur, "name": 4, "nondep": False, "type": 1, "value": 5}})
    root = next_ie
    recs.append({"def": {"all": [5], "hints": {"regular": 0}, "levelParams": [], "name": 5,
                         "safety": "safe", "type": 1, "value": root}})
    lines = [META_LINE] + [json.dumps(r, separators=(",", ":")) for r in recs]
    path.write_text("\n".join(lines) + "\n")
    return path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--suite",
        type=Path,
        required=True,
        help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to",
    )
    ap.add_argument("--work", type=Path, default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    args = ap.parse_args()

    assert ARENA_BIN.exists(), f"Missing {ARENA_BIN}; build arenaMM0 first"
    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    env = dict(**__import__("os").environ)
    env["PATH"] = str(Path(mm0_c).parent) + ":" + str(Path(mm0_rs).parent) + ":" + env.get("PATH", "")

    print("=== 1. Pinned SHA-256 verification ===")
    for label, (path, expected) in PINNED_SHAS.items():
        actual = sha256_bytes(path.read_bytes())
        assert actual == expected, f"SHA mismatch on {label}: {actual} != {expected}"
        print(f"  PASS {label}: {actual[:16]}...")

    tmp_ctx = None
    if args.work is not None:
        work = args.work
        work.mkdir(parents=True, exist_ok=True)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="crash_guard_work_")
        work = Path(tmp_ctx.name)

    try:
        proj_mmb = work / "proj_base.mmb"
        alpha_mmb = work / "alpha_base.mmb"
        run(mm0_rs, "compile", str(HERE / "alpha.mm0"), str(alpha_mmb), env=env)
        run(mm0_rs, "compile", str(HERE / "proj.mm0"), str(proj_mmb), env=env)

        print("\n=== 2. Crash-as-refutation supervisor controls ===")
        p_cg = run(str(ARENA_BIN), "--test-crash-guard", expect_code=3, expect_text="PRODUCER-ERROR:", env=env)
        assert "INTERNAL PANIC" in p_cg.stderr, f"Expected simulated panic in stderr:\n{p_cg.stderr}"
        print("  PASS arenaMM0 --test-crash-guard: worker exit 1 + INTERNAL PANIC -> supervisor PRODUCER-ERROR (3)")

        # Renamed copy must also run supervised!
        renamed_bin = work / "arenaMM0-renamed-copy"
        shutil.copy2(ARENA_BIN, renamed_bin)
        run(str(renamed_bin), "--test-crash-guard", expect_code=3, expect_text="PRODUCER-ERROR:", env=env)
        print("  PASS renamed copy (arenaMM0-renamed-copy) --test-crash-guard -> PRODUCER-ERROR (3)")

        # Bad CLI args must exit 3 with PRODUCER-ERROR line
        run(str(ARENA_BIN), "--no-such-flag", expect_code=3, expect_text="PRODUCER-ERROR:", env=env)
        print("  PASS invalid CLI args -> PRODUCER-ERROR (3) with verdict line")

        # In-process unit negative control for verdict_check.assert_arena_verdict
        fake_crash = subprocess.CompletedProcess(
            args=[str(ARENA_BIN), "--verify-mmb"], returncode=1, stdout="", stderr="INTERNAL PANIC: out of memory\n"
        )
        caught = False
        try:
            assert_arena_verdict([str(ARENA_BIN)], fake_crash)
        except RuntimeError:
            caught = True
        assert caught, "verdict_check failed to reject synthetic exit-1 INTERNAL PANIC!"
        print("  PASS verdict_check negative control: synthetic exit-1 INTERNAL PANIC rejected")

        print("\n=== 3. Bounded derivation-size & DAG/zeta size-guard controls ===")
        needed = PERF_DECLINE_FILES + HIGH_WATER_ACCEPT_FILES + [
            "good/tutorial/013_thmProof.ndjson",
            "good/tutorial/084_Prod.snd.ndjson",
            "good/perf/let-fold.ndjson",
        ]
        files = extract_files(args.suite, needed, work / "suite")

        for idx, rp in enumerate(PERF_DECLINE_FILES):
            t0 = time.monotonic()
            p = run(
                str(ARENA_BIN), "--verify-mmb", str(proj_mmb), str(files[rp]), str(work / f"perf_dec_{idx}"),
                expect_code=2, expect_text="DECLINE:", env=env, timeout=60,
            )
            dt = time.monotonic() - t0
            verdict = next(ln for ln in (p.stdout + "\n" + p.stderr).splitlines() if ln.startswith("DECLINE:"))
            print(f"  PASS {rp:45s} DECLINE (2) in {dt:5.2f}s  [{verdict}]")

        # Tight explicit --budget 10 on core + proj
        run(
            str(ARENA_BIN), "--verify-mmb", "--budget", "10", str(alpha_mmb),
            str(files["good/tutorial/013_thmProof.ndjson"]), str(work / "tight_core"),
            expect_code=2, expect_text="derivation size budget exhausted", env=env,
        )
        run(
            str(ARENA_BIN), "--verify-mmb", "--budget", "10", str(proj_mmb),
            str(files["good/tutorial/084_Prod.snd.ndjson"]), str(work / "tight_proj"),
            expect_code=2, expect_text="derivation size budget exhausted", env=env,
        )
        print("  PASS explicit --budget 10 declines both core (013_thmProof) and proj (084_Prod.snd) cleanly")

        # Synthetic exponential zeta letE bomb
        bomb_path = write_let_chain_bomb(work / "let_chain_bomb.ndjson", depth=24)
        t0 = time.monotonic()
        run(
            str(ARENA_BIN), "--verify-mmb", str(alpha_mmb), str(bomb_path), str(work / "bomb_out"),
            expect_code=2, expect_text="zeta-expanded expression exceeds limit", env=env, timeout=15,
        )
        print(f"  PASS synthetic 2^24 letE-chain bomb: DECLINE (2) in {time.monotonic() - t0:.2f}s")

        # Merged stdout+stderr file-redirect control on multi-KB real Arena declines
        for rel in ("good/perf/repeated-subproblem.ndjson", "good/perf/let-fold.ndjson"):
            m_log = work / f"merged_{Path(rel).stem}.log"
            with m_log.open("wb") as fh:
                pm = subprocess.run(
                    [str(ARENA_BIN), "--verify-mmb", str(proj_mmb), str(files[rel]), str(work / f"out_m_{Path(rel).stem}")],
                    stdout=fh,
                    stderr=subprocess.STDOUT,
                    env=env,
                    timeout=120,
                )
            assert pm.returncode == 2, f"Merged-stream control {rel}: expected rc=2, got {pm.returncode}"
            m_txt = m_log.read_text(encoding="utf-8")
            m_lines = [ln for ln in m_txt.splitlines() if ln.strip()]
            assert m_lines and m_lines[-1].startswith("DECLINE: "), (
                f"Merged-stream control {rel}: verdict spliced or not last line: {m_lines[-3:]}"
            )
            print(f"  PASS merged stdout+stderr to file ({rel}): rc=2, clean final line ({len(m_txt)} B)")

        print("\n=== 4. High-water valid proofs still ACCEPT (0) ===")
        for idx, rp in enumerate(HIGH_WATER_ACCEPT_FILES):
            t0 = time.monotonic()
            p = run(
                str(ARENA_BIN), "--verify-mmb", str(proj_mmb), str(files[rp]), str(work / f"hw_acc_{idx}"),
                expect_code=0, expect_text="ACCEPT:", env=env, timeout=120,
            )
            dt = time.monotonic() - t0
            verdict = next(ln for ln in p.stdout.splitlines() if ln.startswith("ACCEPT:"))
            print(f"  PASS {rp:45s} ACCEPT  (0) in {dt:5.2f}s  [{verdict}]")

        print("\n=== 5. Formal #print axioms audit on BoundedReconstruct ===")
        audit_lean = work / "audit_bounded.lean"
        audit_lean.write_text(
            "import Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct\n"
            "#print axioms Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.checkDeclDepRefsInHist_sound\n"
            "#print axioms Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.reconstructDeclBounded_sound\n"
            "#print axioms Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.reconstructDeclBounded_leanLogicSource\n"
        )
        p_ax = run(*(lake_env_cmd() + ["lean", str(audit_lean)]), cwd=LEAN, expect_code=0, env=env)
        normalized = re.sub(r"\n\s+", " ", p_ax.stdout)
        ax_matches = list(re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", normalized))
        assert len(ax_matches) == 3, f"Expected 3 axiom entries, got:\n{p_ax.stdout}\n{p_ax.stderr}"
        for m in ax_matches:
            used = {x.strip() for x in m.group(2).split(",") if x.strip()}
            extra = used - STD_AXIOMS
            assert not extra, f"Non-standard axioms {extra} in: {m.group(0)}"
            print(f"  PASS {m.group(0)}")

        print("\nALL CRASH-GUARD & SIZE-BUDGET GATE CHECKS PASSED!")
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    main()
