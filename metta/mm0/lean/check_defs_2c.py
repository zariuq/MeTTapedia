#!/usr/bin/env python3
"""Package 2c Item 2 verification gate: safe non-mutual Lean definitions (delta unfolding).

Verifies using the compiled native `arenaMM0` binary, stock `mm0-rs`, and stock `mm0-c`:
  1. All 25 good core `def`/`thm` tutorials (013_thmProof + 24 good def/thm tutorials from
     001_basicDef through 032_peano3):
       - `arenaMM0 --verify-mmb` exits 0 (direct MMB emission, fixed-library replay,
         license check, and stock `mm0-c` against independently generated spec);
       - `arenaMM0 --replay-claims` exits 0;
       - `arenaMM0 --check-license` exits 0;
       - stock `mm0-c` independently accepts `out.mmb` against `out_joined.mm0`;
       - theorem count equals `1 * (#defs) + 2 * (#thms)`.
  2. All 5 bad `def`/`thm` tutorials (002_badDef, 009_forallSortBad, 010_nonTypeType,
     019_tut06_bad01, 132_dup_defs):
       - NEVER accepted (exit 0) and NEVER producer-error (exit 3);
       - malformed exports (019, 132) exit 1 (REJECT); ill-typed defs (002, 009, 010) exit 2 (DECLINE).
  3. Forged `equation` world-hypothesis negative control:
       - Construct a stock-`mm0-c`-valid relative MMB citing an altered `equation` world fact for
         `constType` in `006_betaReduction`;
       - Confirm stock `mm0-c` accepts the relative MMB against the altered spec;
       - Confirm BOTH `arenaMM0 --check-license` AND `arenaMM0 --replay-claims` REFUSE (exit 1).
  4. Unsupported definition variants (`unsafe`, `partial`, mutual `all: [1, 2]`, and unsafe `opaque`):
       - Both `arena_statements.lean` and `arenaMM0` DECLINE (exit 2), never REJECT or ACCEPT.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
Tools: stock `mm0-c` and `mm0-rs` (MM0 repository) on PATH.
"""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys
import tarfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
ARENA_BIN = LEAN / ".lake/build/bin/arenaMM0"

GOOD_DEF_TUTORIALS = [
    "001_basicDef",
    "003_arrowType",
    "004_dependentType",
    "005_constType",
    "006_betaReduction",
    "007_betaReduction2",
    "008_forallSortWhnf",
    "013_thmProof",
    "015_levelComp1",
    "016_levelComp2",
    "017_levelComp3",
    "018_levelParams",
    "020_levelComp4",
    "021_levelComp5",
    "022_imax1",
    "023_imax2",
    "024_levelMaxComm",
    "025_levelMaxAssoc",
    "026_levelMaxIdem",
    "027_levelMaxAbsorb",
    "028_inferVar",
    "029_defEqLambda",
    "030_peano1",
    "031_peano2",
    "032_peano3",
]

BAD_DEF_TUTORIALS = {
    "002_badDef": 2,
    "009_forallSortBad": 2,
    "010_nonTypeType": 2,
    "019_tut06_bad01": 1,
    "132_dup_defs": 1,
}


def run(*cmd, cwd=HERE, stdin=None, expect_code=0, expect_text=None):
    from verdict_check import assert_arena_verdict
    proc = subprocess.run(cmd, cwd=cwd, input=stdin, text=True, capture_output=True)
    assert_arena_verdict(cmd, proc)
    combined = proc.stdout + proc.stderr
    if expect_code is not None:
        if isinstance(expect_code, tuple):
            ok = proc.returncode in expect_code
        else:
            ok = proc.returncode == expect_code
        if not ok:
            raise RuntimeError(
                f"unexpected exit code {proc.returncode} (expected {expect_code}) from {cmd}\n{combined}"
            )
    if expect_text is not None and expect_text not in combined:
        raise RuntimeError(
            f"expected substring {expect_text!r} not found in output of {cmd}\n{combined}"
        )
    return proc


def load_tutorials(suite_path: Path, extract_dir: Path) -> dict[str, Path]:
    extract_dir.mkdir(parents=True, exist_ok=True)
    needed = set(GOOD_DEF_TUTORIALS) | set(BAD_DEF_TUTORIALS.keys())
    found: dict[str, Path] = {}
    if suite_path.is_file():
        with tarfile.open(suite_path, "r:*") as tf:
            for m in tf.getmembers():
                if not m.name.endswith(".ndjson"):
                    continue
                stem = Path(m.name).stem
                if stem in needed:
                    dest = extract_dir / f"{stem}.ndjson"
                    dest.write_bytes(tf.extractfile(m).read())
                    found[stem] = dest
    else:
        for p in suite_path.rglob("*.ndjson"):
            if p.stem in needed:
                found[p.stem] = p
    missing = sorted(needed - set(found.keys()))
    if missing:
        raise RuntimeError(f"missing tutorials from suite {suite_path}: {missing}")
    return found


def count_expected_claims(ndjson_path: Path) -> tuple[int, int, int]:
    n_def = 0
    n_thm = 0
    for ln in ndjson_path.read_text(encoding="utf-8").splitlines():
        obj = json.loads(ln)
        if "def" in obj:
            n_def += 1
        elif "thm" in obj:
            n_thm += 1
    return n_def, n_thm, n_def + 2 * n_thm


def verify_defs(suite_path: Path, work: Path):
    if not ARENA_BIN.exists():
        raise RuntimeError(f"native binary not found at {ARENA_BIN}; build with `lake build arenaMM0`")

    work.mkdir(parents=True, exist_ok=True)
    core_text = (HERE / "core.mm0").read_text(encoding="utf-8")
    alpha_text = (HERE / "alpha.mm0").read_text(encoding="utf-8")
    (work / "core.mm0").write_text(core_text, encoding="utf-8")
    (work / "alpha.mm0").write_text(alpha_text, encoding="utf-8")
    base_mm1 = work / "base.mm1"
    base_mmb = work / "base.mmb"
    base_joined = work / "base_joined.mm0"
    base_mm1.write_text(alpha_text, encoding="utf-8")
    base_joined.write_text(alpha_text.replace('import "core.mm0";', core_text), encoding="utf-8")
    run("mm0-rs", "compile", "-W", str(base_mm1), str(base_mmb), cwd=work)
    run("mm0-c", str(base_mmb), stdin=base_joined.read_text(encoding="utf-8"), cwd=work)
    print("[PASS] base core.mm0 + alpha.mm0 compiled (mm0-rs -W) and verified (stock mm0-c)")

    tutorials = load_tutorials(suite_path, work / "ndjson")

    print(f"\n=== 1. Verifying all {len(GOOD_DEF_TUTORIALS)} good def/thm tutorials ===")
    total_bytes = 0
    total_claims = 0
    for name in GOOD_DEF_TUTORIALS:
        ndjson = tutorials[name]
        n_def, n_thm, exp_claims = count_expected_claims(ndjson)
        out_dir = work / "good" / name
        if out_dir.exists():
            shutil.rmtree(out_dir)
        t0 = time.perf_counter()
        p_ver = run(
            str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(ndjson), str(out_dir),
            cwd=LEAN, expect_code=0, expect_text="ACCEPT: stock mm0-c and licenses verified"
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        mmb_path = out_dir / "out.mmb"
        spec_path = out_dir / "out_joined.mm0"
        run(
            str(ARENA_BIN), "--replay-claims", str(mmb_path), str(ndjson),
            cwd=LEAN, expect_code=0, expect_text=f"VERIFIED: {exp_claims} public MM0 claims"
        )
        run(
            str(ARENA_BIN), "--check-license", str(mmb_path), str(ndjson),
            cwd=LEAN, expect_code=0, expect_text="ACCEPT: LICENSE OK:"
        )
        run("mm0-c", str(mmb_path), stdin=spec_path.read_text(encoding="utf-8"), cwd=out_dir, expect_code=0)
        binary_lines = [ln for ln in p_ver.stdout.splitlines() if ln.startswith("BINARY\t")]
        if len(binary_lines) != exp_claims:
            raise RuntimeError(
                f"{name}: expected {exp_claims} BINARY lines ({n_def} def + 2*{n_thm} thm), got {len(binary_lines)}"
            )
        apps = sum(int(re.search(r"applications=(\d+)", ln).group(1)) for ln in binary_lines)
        mmb_size = mmb_path.stat().st_size
        total_bytes += mmb_size
        total_claims += exp_claims
        print(
            f"  [PASS GOOD] {name:20s}: {n_def} def, {n_thm} thm -> {exp_claims:2d} claims, "
            f"{apps:5d} apps, {mmb_size:6d} B, {elapsed_ms:6.1f} ms"
        )
    print(f"[PASS] All {len(GOOD_DEF_TUTORIALS)}/{len(GOOD_DEF_TUTORIALS)} good tutorials verified ({total_claims} claims, {total_bytes} MMB bytes total)")

    print(f"\n=== 2. Verifying all {len(BAD_DEF_TUTORIALS)} bad def/thm tutorials ===")
    for name, exp_code in BAD_DEF_TUTORIALS.items():
        ndjson = tutorials[name]
        out_dir = work / "bad" / name
        if out_dir.exists():
            shutil.rmtree(out_dir)
        exp_label = "REJECT:" if exp_code == 1 else "DECLINE:"
        p_bad = run(
            str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(ndjson), str(out_dir),
            cwd=LEAN, expect_code=exp_code, expect_text=exp_label
        )
        if "ACCEPT:" in (p_bad.stdout + p_bad.stderr) or "PRODUCER-ERROR:" in (p_bad.stdout + p_bad.stderr):
            raise RuntimeError(f"bad tutorial {name} leaked ACCEPT/PRODUCER-ERROR:\n{p_bad.stdout}\n{p_bad.stderr}")
        print(f"  [PASS BAD ] {name:20s}: exit={exp_code} ({p_bad.stderr.strip()})")

    print("\n=== 3. Forged `equation` world-hypothesis negative control (006_betaReduction) ===")
    ndjson_006 = tutorials["006_betaReduction"]
    forge_dir = work / "forged_equation"
    if forge_dir.exists():
        shutil.rmtree(forge_dir)
    forge_dir.mkdir(parents=True, exist_ok=True)
    (forge_dir / "core.mm0").write_text(core_text, encoding="utf-8")
    (forge_dir / "alpha.mm0").write_text(alpha_text, encoding="utf-8")
    # First produce the real MM1 for 006_betaReduction so we get exact name/expression terms
    real_mm1 = forge_dir / "real_006.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(ndjson_006), str(real_mm1), cwd=LEAN, expect_code=0)
    real_mm1_text = real_mm1.read_text(encoding="utf-8")
    eq_match = re.search(r"\(equation E zero \(constant (\([^$]+\)) nil\)", real_mm1_text)
    if not eq_match:
        raise RuntimeError(f"could not locate equation hypothesis in 006_betaReduction MM1:\n{real_mm1_text}")
    const_type_name = eq_match.group(1)

    # Control 3a: Build a stock-mm0-c-valid relative MMB where `betaReduction` genuinely USES a
    #             forged `equation` hypothesis (`constType ≡ Prop : Type`)!
    #             Stock mm0-c accepts relative to the forged spec, while BOTH `--check-license`
    #             and `--replay-claims` MUST REFUSE (exit 1) against 006_betaReduction.ndjson!
    forged_use_mm1 = forge_dir / "forged_use.mm1"
    forged_use_mmb = forge_dir / "forged_use.mmb"
    forged_use_mm0 = forge_dir / "forged_use.mm0"
    first_thm_block = real_mm1_text.split("\npub theorem _dbetaReduction")[0]
    first_spec_block = (work / "good" / "006_betaReduction" / "out_joined.mm0").read_text(encoding="utf-8")
    first_spec_prefix = first_spec_block.split("\ntheorem _dbetaReduction")[0]
    forged_eq_claim = f"(equation E zero (constant {const_type_name} nil) (univ base) (univ (succ base)))"
    forged_use_mm1.write_text(
        first_thm_block + "\n"
        "pub theorem _dbetaReduction (E: world)\n"
        f"  (h_forged: $ {forged_eq_claim} $):\n"
        f"  $ (eq E zero empty (constant {const_type_name} nil) (univ base) (univ (succ base))) $ =\n"
        "  '(extra h_forged levelsNil (instConst instNil) (instSort instBase) (instSort (instSucc instBase)));\n",
        encoding="utf-8",
    )
    forged_use_mm0.write_text(
        first_spec_prefix + "\n"
        "theorem _dbetaReduction (E: world):\n"
        f"  $ {forged_eq_claim} $ >\n"
        f"  $ (eq E zero empty (constant {const_type_name} nil) (univ base) (univ (succ base))) $;\n",
        encoding="utf-8",
    )
    run("mm0-rs", "compile", "-W", str(forged_use_mm1), str(forged_use_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(forged_use_mmb), stdin=forged_use_mm0.read_text(encoding="utf-8"), cwd=forge_dir, expect_code=0)
    p_fu_lic = run(
        str(ARENA_BIN), "--check-license", str(forged_use_mmb), str(ndjson_006),
        cwd=LEAN, expect_code=1, expect_text="REJECT:"
    )
    p_fu_rep = run(
        str(ARENA_BIN), "--replay-claims", str(forged_use_mmb), str(ndjson_006),
        cwd=LEAN, expect_code=1, expect_text="REJECT:"
    )
    print(
        f"  [PASS FORGED 3a] forged equation USED in proof: stock mm0-c accepted relative MMB; "
        f"--check-license REFUSED ({p_fu_lic.stderr.strip()}); "
        f"--replay-claims REFUSED ({p_fu_rep.stderr.strip()})"
    )

    # Control 3b: Same exact conclusion as real `betaReduction`, plus an altered forged `equation`
    #             hypothesis alongside the real hypotheses -> stock mm0-c accepts relative spec,
    #             BOTH `--check-license` and `--replay-claims` REFUSE (exit 1)!
    forged_extra_mm1 = forge_dir / "forged_extra.mm1"
    forged_extra_mmb = forge_dir / "forged_extra.mmb"
    forged_extra_mm0 = forge_dir / "forged_extra.mm0"
    forged_extra_mm1_text = real_mm1_text.replace(
        "(h1: $ (equation E ",
        f"(h_forged: $ {forged_eq_claim} $)\n  (h1: $ (equation E ",
        1,
    )
    forged_extra_mm0_text = first_spec_block.replace(
        "  $ (equation E ",
        f"  $ {forged_eq_claim} $ >\n  $ (equation E ",
        1,
    )
    forged_extra_mm1.write_text(forged_extra_mm1_text, encoding="utf-8")
    forged_extra_mm0.write_text(forged_extra_mm0_text, encoding="utf-8")
    run("mm0-rs", "compile", str(forged_extra_mm1), str(forged_extra_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(forged_extra_mmb), stdin=forged_extra_mm0_text, cwd=forge_dir, expect_code=0)
    p_fe_lic = run(
        str(ARENA_BIN), "--check-license", str(forged_extra_mmb), str(ndjson_006),
        cwd=LEAN, expect_code=1, expect_text="unlicensed world hypothesis"
    )
    p_fe_rep = run(
        str(ARENA_BIN), "--replay-claims", str(forged_extra_mmb), str(ndjson_006),
        cwd=LEAN, expect_code=1, expect_text="REJECT:"
    )
    print(
        f"  [PASS FORGED 3b] forged equation on exact betaReduction conclusion: stock mm0-c accepted relative MMB; "
        f"--check-license REFUSED ({p_fe_lic.stderr.strip()}); "
        f"--replay-claims REFUSED ({p_fe_rep.stderr.strip()})"
    )

    print("\n=== 4. Unsupported definition variants decline controls ===")
    meta_line = tutorials["001_basicDef"].read_text(encoding="utf-8").splitlines()[0]
    unsupported_cases = [
        (
            "unsafe_def",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d"}}',
                '{"il":1,"succ":0}',
                '{"ie":0,"sort":0}',
                '{"ie":1,"sort":1}',
                '{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"unsafe","type":1,"value":0}}',
            ]) + "\n",
            "unsupported definition safety 'unsafe'",
        ),
        (
            "partial_def",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d"}}',
                '{"il":1,"succ":0}',
                '{"ie":0,"sort":0}',
                '{"ie":1,"sort":1}',
                '{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"partial","type":1,"value":0}}',
            ]) + "\n",
            "unsupported definition safety 'partial'",
        ),
        (
            "mutual_def",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d1"}}',
                '{"in":2,"str":{"pre":0,"str":"d2"}}',
                '{"il":1,"succ":0}',
                '{"ie":0,"sort":0}',
                '{"ie":1,"sort":1}',
                '{"def":{"all":[1,2],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":1,"value":0}}',
            ]) + "\n",
            "unsupported mutual definition",
        ),
        (
            "unsafe_opaque",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"o"}}',
                '{"il":1,"succ":0}',
                '{"ie":0,"sort":0}',
                '{"ie":1,"sort":1}',
                '{"opaque":{"all":[1],"isUnsafe":true,"levelParams":[],"name":1,"type":1,"value":0}}',
            ]) + "\n",
            "unsupported unsafe opaque",
        ),
    ]
    for tag, content, substr in unsupported_cases:
        p_in = work / f"decline_{tag}.ndjson"
        p_in.write_text(content, encoding="utf-8")
        p_dec = run(
            str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(p_in), str(work / f"dec_{tag}"),
            cwd=LEAN, expect_code=2, expect_text=substr
        )
        print(f"  [PASS DECLINE] {tag:15s}: exit=2 ({p_dec.stderr.strip()})")

    print("\nALL PACKAGE 2c ITEM 2 DEFINITION CHECKS PASSED.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--suite",
        type=Path,
        required=True,
        help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to",
    )
    parser.add_argument("--work", type=Path, default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    args = parser.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_defs_2c_")
        args.work = Path(work_tmp.name)
    verify_defs(args.suite.resolve(), args.work.resolve())


if __name__ == "__main__":
    main()
