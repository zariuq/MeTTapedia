#!/usr/bin/env python3
"""Package 2c Item 3 verification gate: safe Lean axioms + proof irrelevance.

Verifies using the compiled native `arenaMM0` binary, `arena_statements.lean`,
stock `mm0-rs`, and stock `mm0-c`:
  1. All 3 good core-fragment archive axiom files (`level-index-out-of-order`,
     `sparse-name-index`, `107_proofIrrelevanceUnderBinder`) plus a synthetic
     universe-polymorphic axiom cited by a downstream theorem:
       - `arenaMM0 --verify-mmb` exits 0;
       - `arenaMM0 --replay-claims` exits 0 (purely from binary + NDJSON);
       - `arenaMM0 --check-license` exits 0;
       - stock `mm0-c` accepts `out.mmb` against `out_joined.mm0`;
       - `arena_statements.lean` refuses without `--mmb` (never infers sort levels!)
         and accepts with `--mmb out.mmb`, matching `stock mm0-c`;
       - theorem count equals `1 * (#axioms) + 1 * (#defs) + 2 * (#thms)`.
  2. Non-type axiom DECLINE controls (exit 2):
       - archive `bad/tutorial/011_nonTypeAxiom.ndjson`;
       - synthetic lambda-type axiom (`axiom badLam : fun (p : Prop) => p`).
  3. Unsupported / malformed axiom controls:
       - `isUnsafe: true` DECLINEs (exit 2);
       - duplicate axiom name and duplicate level parameter REJECT (exit 1).
  4. Negative license and sort-pattern controls (each accepted by stock `mm0-c`
     relative to its forged spec, REFUSED exit 1 by `--check-license` and
     `--replay-claims`):
       - 4a: theorem citing an undeclared axiom (`has` absent from history);
       - 4b: theorem citing an admitted axiom with altered `has` type;
       - 4c: theorem citing a forged `equation` for an admitted axiom;
       - 4d: axiom MMB with altered `T` or non-sort conclusion (also refused by
         `arena_statements.lean --mmb`).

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
import tarfile
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
ARENA_BIN = LEAN / ".lake/build/bin/arenaMM0"

GOOD_ARCHIVE_AXIOMS = [
    ("level-index-out-of-order", "good/other/level-index-out-of-order.ndjson"),
    ("sparse-name-index", "good/other/sparse-name-index.ndjson"),
    ("107_proofIrrelevanceUnderBinder", "good/tutorial/107_proofIrrelevanceUnderBinder.ndjson"),
]

BAD_ARCHIVE_AXIOM = ("011_nonTypeAxiom", "bad/tutorial/011_nonTypeAxiom.ndjson")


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


def load_archive_files(suite_path: Path, extract_dir: Path) -> dict[str, Path]:
    extract_dir.mkdir(parents=True, exist_ok=True)
    wanted = {suffix: label for label, suffix in GOOD_ARCHIVE_AXIOMS + [BAD_ARCHIVE_AXIOM]}
    found: dict[str, Path] = {}
    if suite_path.is_file():
        with tarfile.open(suite_path, "r:*") as tf:
            for m in tf.getmembers():
                for suffix, label in wanted.items():
                    if m.name.endswith(suffix):
                        dest = extract_dir / f"{label}.ndjson"
                        dest.write_bytes(tf.extractfile(m).read())
                        found[label] = dest
    else:
        for suffix, label in wanted.items():
            matches = list(suite_path.rglob(Path(suffix).name))
            if matches:
                found[label] = matches[0]
    missing = sorted(set(wanted.values()) - set(found.keys()))
    if missing:
        raise RuntimeError(f"missing archive files from suite {suite_path}: {missing}")
    return found


def count_expected_claims(ndjson_path: Path) -> tuple[int, int, int, int]:
    n_ax = 0
    n_def = 0
    n_thm = 0
    for ln in ndjson_path.read_text(encoding="utf-8").splitlines():
        obj = json.loads(ln)
        if "axiom" in obj:
            n_ax += 1
        elif "def" in obj:
            n_def += 1
        elif "thm" in obj:
            n_thm += 1
    return n_ax, n_def, n_thm, n_ax + n_def + 2 * n_thm


def join_spec(spec_text: str, core_text: str, alpha_text: str) -> str:
    alpha_joined = alpha_text.replace('import "core.mm0";', core_text)
    include = 'import "alpha.mm0";'
    if spec_text.count(include) != 1:
        raise ValueError("unexpected import structure in generated .mm0")
    return spec_text.replace(include, alpha_joined)


def verify_axioms(suite_path: Path, work: Path):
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

    archive = load_archive_files(suite_path, work / "ndjson")
    meta_line = archive["sparse-name-index"].read_text(encoding="utf-8").splitlines()[0]

    # Synthetic universe-polymorphic axiom + downstream theorem citing it:
    #   axiom polyAx.{u} : Sort (succ u) -> Prop
    #   theorem usePoly.{u} : polyAx.{u} (Sort u) -> polyAx.{u} (Sort u) := fun h => h
    poly_ndjson = work / "ndjson" / "synthetic_poly_axiom_thm.ndjson"
    poly_ndjson.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"u"}}',
            '{"in":2,"str":{"pre":0,"str":"polyAx"}}',
            '{"in":3,"str":{"pre":0,"str":"usePoly"}}',
            '{"in":4,"str":{"pre":0,"str":"x"}}',
            '{"in":5,"str":{"pre":0,"str":"h"}}',
            '{"il":1,"param":1}',
            '{"il":2,"succ":1}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"sort":1}',
            '{"ie":2,"sort":2}',
            '{"ie":3,"forallE":{"binderInfo":"default","body":0,"name":4,"type":2}}',
            '{"axiom":{"isUnsafe":false,"levelParams":[1],"name":2,"type":3}}',
            '{"ie":4,"const":{"name":2,"us":[1]}}',
            '{"ie":5,"app":{"arg":1,"fn":4}}',
            '{"ie":6,"bvar":0}',
            '{"ie":7,"lam":{"binderInfo":"default","body":6,"name":5,"type":5}}',
            '{"ie":8,"forallE":{"binderInfo":"default","body":5,"name":5,"type":5}}',
            '{"thm":{"all":[3],"levelParams":[1],"name":3,"type":8,"value":7}}',
        ]) + "\n",
        encoding="utf-8",
    )

    good_cases = [(label, archive[label]) for label, _ in GOOD_ARCHIVE_AXIOMS] + [
        ("synthetic_poly_axiom_thm", poly_ndjson),
    ]

    print(f"\n=== 1. Verifying all {len(good_cases)} good core-fragment axiom cases ===")
    total_bytes = 0
    total_claims = 0
    for name, ndjson in good_cases:
        n_ax, n_def, n_thm, exp_claims = count_expected_claims(ndjson)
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

        # Statement generator NEVER infers axiom levels without --mmb, and matches exactly with --mmb!
        stmt_no_mmb = out_dir / "stmt_no_mmb.mm0"
        run(
            "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
            str(ndjson), str(stmt_no_mmb),
            cwd=LEAN, expect_code=3, expect_text="missing or ill-scoped producer sort level"
        )
        stmt_with_mmb = out_dir / "stmt_with_mmb.mm0"
        run(
            "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
            "--mmb", str(mmb_path), str(ndjson), str(stmt_with_mmb),
            cwd=LEAN, expect_code=0, expect_text=f"ACCEPT: wrote {exp_claims} public MM0 statements"
        )
        stmt_joined = join_spec(stmt_with_mmb.read_text(encoding="utf-8"), core_text, alpha_text)
        run("mm0-c", str(mmb_path), stdin=stmt_joined, cwd=out_dir, expect_code=0)

        binary_lines = [ln for ln in p_ver.stdout.splitlines() if ln.startswith("BINARY\t")]
        if len(binary_lines) != exp_claims:
            raise RuntimeError(
                f"{name}: expected {exp_claims} BINARY lines ({n_ax} ax + {n_def} def + 2*{n_thm} thm), got {len(binary_lines)}"
            )
        apps = sum(int(re.search(r"applications=(\d+)", ln).group(1)) for ln in binary_lines)
        mmb_size = mmb_path.stat().st_size
        total_bytes += mmb_size
        total_claims += exp_claims
        print(
            f"  [PASS GOOD] {name:31s}: {n_ax} ax, {n_def} def, {n_thm} thm -> {exp_claims:2d} claims, "
            f"{apps:5d} apps, {mmb_size:6d} B, {elapsed_ms:6.1f} ms"
        )
    print(f"[PASS] All {len(good_cases)}/{len(good_cases)} good axiom cases verified ({total_claims} claims, {total_bytes} MMB bytes)")

    print("\n=== 2. Verifying non-type axiom DECLINE controls (exit 2) ===")
    bad_lam_ndjson = work / "ndjson" / "synthetic_bad_lambda_axiom.ndjson"
    bad_lam_ndjson.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"badLam"}}',
            '{"in":2,"str":{"pre":0,"str":"p"}}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"bvar":0}',
            '{"ie":2,"lam":{"binderInfo":"default","body":1,"name":2,"type":0}}',
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":2}}',
        ]) + "\n",
        encoding="utf-8",
    )
    for label, path in [("011_nonTypeAxiom", archive["011_nonTypeAxiom"]), ("synthetic_bad_lambda_axiom", bad_lam_ndjson)]:
        out_dir = work / "bad" / label
        if out_dir.exists():
            shutil.rmtree(out_dir)
        p_dec = run(
            str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(path), str(out_dir),
            cwd=LEAN, expect_code=2, expect_text="DECLINE:"
        )
        if "ACCEPT:" in (p_dec.stdout + p_dec.stderr) or "PRODUCER-ERROR:" in (p_dec.stdout + p_dec.stderr):
            raise RuntimeError(f"non-type axiom {label} leaked ACCEPT/PRODUCER-ERROR")
        print(f"  [PASS NON-TYPE] {label:26s}: exit=2 ({p_dec.stderr.strip()})")

    print("\n=== 3. Unsupported & malformed axiom controls ===")
    unsafe_ax = work / "ndjson" / "unsafe_axiom.ndjson"
    unsafe_ax.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"uAx"}}',
            '{"ie":0,"sort":0}',
            '{"axiom":{"isUnsafe":true,"levelParams":[],"name":1,"type":0}}',
        ]) + "\n",
        encoding="utf-8",
    )
    p_uns = run(
        str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(unsafe_ax), str(work / "bad/unsafe_ax"),
        cwd=LEAN, expect_code=2, expect_text="unsupported unsafe axiom"
    )
    run(
        "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
        str(unsafe_ax), str(work / "bad/unsafe_ax.mm0"),
        cwd=LEAN, expect_code=2, expect_text="unsupported unsafe axiom"
    )
    print(f"  [PASS DECLINE] unsafe_axiom               : exit=2 ({p_uns.stderr.strip()})")

    dup_name_ax = work / "ndjson" / "dup_name_axiom.ndjson"
    dup_name_ax.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"dupAx"}}',
            '{"ie":0,"sort":0}',
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
        ]) + "\n",
        encoding="utf-8",
    )
    p_dup = run(
        str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(dup_name_ax), str(work / "bad/dup_name_ax"),
        cwd=LEAN, expect_code=1, expect_text="duplicate declaration name"
    )
    print(f"  [PASS REJECT ] dup_name_axiom             : exit=1 ({p_dup.stderr.strip()})")

    dup_lvl_ax = work / "ndjson" / "dup_lvl_axiom.ndjson"
    dup_lvl_ax.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"u"}}',
            '{"in":2,"str":{"pre":0,"str":"dupLvlAx"}}',
            '{"ie":0,"sort":0}',
            '{"axiom":{"isUnsafe":false,"levelParams":[1,1],"name":2,"type":0}}',
        ]) + "\n",
        encoding="utf-8",
    )
    p_dlvl = run(
        str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(dup_lvl_ax), str(work / "bad/dup_lvl_ax"),
        cwd=LEAN, expect_code=1, expect_text="duplicate universe parameter"
    )
    print(f"  [PASS REJECT ] dup_lvl_axiom              : exit=1 ({p_dlvl.stderr.strip()})")

    print("\n=== 4. Negative license and sort-pattern controls ===")
    forge_dir = work / "forged_axioms"
    if forge_dir.exists():
        shutil.rmtree(forge_dir)
    forge_dir.mkdir(parents=True, exist_ok=True)
    (forge_dir / "core.mm0").write_text(core_text, encoding="utf-8")
    (forge_dir / "alpha.mm0").write_text(alpha_text, encoding="utf-8")

    # Export: `axiom myProp : Prop` then `thm useMyProp : myProp -> myProp := fun h => h`
    ax_thm_ndjson = forge_dir / "ax_then_thm.ndjson"
    ax_thm_ndjson.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"myProp"}}',
            '{"in":2,"str":{"pre":0,"str":"useMyProp"}}',
            '{"in":3,"str":{"pre":0,"str":"h"}}',
            '{"ie":0,"sort":0}',
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
            '{"ie":1,"const":{"name":1,"us":[]}}',
            '{"ie":2,"bvar":0}',
            '{"ie":3,"lam":{"binderInfo":"default","body":2,"name":3,"type":1}}',
            '{"ie":4,"forallE":{"binderInfo":"default","body":1,"name":3,"type":1}}',
            '{"thm":{"all":[2],"levelParams":[],"name":2,"type":4,"value":3}}',
        ]) + "\n",
        encoding="utf-8",
    )
    # Also export with ONLY `useMyProp` (dropping `myProp` axiom!)
    thm_only_ndjson = forge_dir / "thm_without_axiom.ndjson"
    thm_only_ndjson.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"myProp"}}',
            '{"in":2,"str":{"pre":0,"str":"useMyProp"}}',
            '{"in":3,"str":{"pre":0,"str":"h"}}',
            '{"ie":0,"sort":0}',
            '{"ie":1,"const":{"name":1,"us":[]}}',
            '{"ie":2,"bvar":0}',
            '{"ie":3,"lam":{"binderInfo":"default","body":2,"name":3,"type":1}}',
            '{"ie":4,"forallE":{"binderInfo":"default","body":1,"name":3,"type":1}}',
            '{"thm":{"all":[2],"levelParams":[],"name":2,"type":4,"value":3}}',
        ]) + "\n",
        encoding="utf-8",
    )
    # First prove the valid `ax_then_thm` so we get exact MM1/spec terms
    real_ax_mm1 = forge_dir / "real_ax_thm.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(ax_thm_ndjson), str(real_ax_mm1), cwd=LEAN, expect_code=0)
    run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(ax_thm_ndjson), str(forge_dir / "real_vmmb"), cwd=LEAN, expect_code=0)
    real_ax_mm1_text = real_ax_mm1.read_text(encoding="utf-8")
    real_ax_spec_text = (forge_dir / "real_vmmb" / "out_joined.mm0").read_text(encoding="utf-8")
    has_match = re.search(r"\(has E (\([^$]+\)) zero \(univ base\)\)", real_ax_mm1_text)
    if not has_match:
        raise RuntimeError(f"could not locate has hypothesis in real_ax_thm.mm1:\n{real_ax_mm1_text}")
    myprop_name = has_match.group(1)

    # Control 4a: Undeclared axiom `has` — drop `myProp` theorem from MM1, keep `useMyProp__prop` and `useMyProp`
    #             citing `(has E myProp zero (univ base))`. Stock mm0-c accepts relative to spec with that `has`,
    #             while BOTH `--check-license` and `--replay-claims` REFUSE against `thm_without_axiom.ndjson`!
    thm_blocks_mm1 = real_ax_mm1_text.split("\npub theorem _duseMyProp__prop", 1)[1]
    c4a_mm1 = forge_dir / "c4a_undeclared_ax.mm1"
    c4a_mmb = forge_dir / "c4a_undeclared_ax.mmb"
    c4a_mm0 = forge_dir / "c4a_undeclared_ax.mm0"
    c4a_mm1.write_text('import "alpha.mm0";\n\npub theorem _duseMyProp__prop' + thm_blocks_mm1, encoding="utf-8")
    thm_blocks_mm0 = real_ax_spec_text.split("\ntheorem _duseMyProp__prop", 1)[1]
    c4a_mm0.write_text(base_joined.read_text(encoding="utf-8") + "\ntheorem _duseMyProp__prop" + thm_blocks_mm0, encoding="utf-8")
    run("mm0-rs", "compile", "-W", str(c4a_mm1), str(c4a_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(c4a_mmb), stdin=c4a_mm0.read_text(encoding="utf-8"), cwd=forge_dir, expect_code=0)
    p_4a_lic = run(str(ARENA_BIN), "--check-license", str(c4a_mmb), str(thm_only_ndjson), cwd=LEAN, expect_code=1, expect_text="unlicensed world hypothesis")
    p_4a_rep = run(str(ARENA_BIN), "--replay-claims", str(c4a_mmb), str(thm_only_ndjson), cwd=LEAN, expect_code=1, expect_text="REJECT:")
    print(f"  [PASS CTRL 4a] undeclared axiom has       : stock mm0-c accepted relative MMB; --check-license & --replay-claims REFUSED")

    # Control 4b: Altered `has` type for admitted axiom `myProp` (`Type` instead of `Prop`!)
    #             Stock mm0-c accepts relative to forged spec, BOTH `--check-license` and `--replay-claims` REFUSE!
    c4b_mm1 = forge_dir / "c4b_altered_has.mm1"
    c4b_mmb = forge_dir / "c4b_altered_has.mmb"
    c4b_mm0 = forge_dir / "c4b_altered_has.mm0"
    altered_has = f"(has E {myprop_name} zero (univ (succ base)))"
    c4b_mm1.write_text(
        real_ax_mm1_text.replace(
            f"(h0: $ (has E {myprop_name} zero (univ base)) $)",
            f"(h_forged: $ {altered_has} $)\n  (h0: $ (has E {myprop_name} zero (univ base)) $)",
        ),
        encoding="utf-8",
    )
    c4b_mm0.write_text(
        real_ax_spec_text.replace(
            f"  $ (has E {myprop_name} zero (univ base)) $ >",
            f"  $ {altered_has} $ >\n  $ (has E {myprop_name} zero (univ base)) $ >",
        ),
        encoding="utf-8",
    )
    run("mm0-rs", "compile", str(c4b_mm1), str(c4b_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(c4b_mmb), stdin=c4b_mm0.read_text(encoding="utf-8"), cwd=forge_dir, expect_code=0)
    run(str(ARENA_BIN), "--check-license", str(c4b_mmb), str(ax_thm_ndjson), cwd=LEAN, expect_code=1, expect_text="unlicensed world hypothesis")
    run(str(ARENA_BIN), "--replay-claims", str(c4b_mmb), str(ax_thm_ndjson), cwd=LEAN, expect_code=1, expect_text="REJECT:")
    print(f"  [PASS CTRL 4b] altered axiom has type     : stock mm0-c accepted relative MMB; --check-license & --replay-claims REFUSED")

    # Control 4c-i: Forged `equation` for admitted axiom `myProp` GENUINELY USED via `extra`!
    forged_ax_eq = f"(equation E zero (constant {myprop_name} nil) (univ base) (univ (succ base)))"
    first_ax_mm1 = real_ax_mm1_text.split("\npub theorem _duseMyProp__prop", 1)[0]
    first_ax_spec = real_ax_spec_text.split("\ntheorem _duseMyProp__prop", 1)[0]
    c4c1_mm1 = forge_dir / "c4c1_forged_ax_eq_used.mm1"
    c4c1_mmb = forge_dir / "c4c1_forged_ax_eq_used.mmb"
    c4c1_mm0 = forge_dir / "c4c1_forged_ax_eq_used.mm0"
    c4c1_mm1.write_text(
        first_ax_mm1 + "\n"
        "pub theorem _duseMyProp__prop (E: world)\n"
        f"  (h_forged: $ {forged_ax_eq} $):\n"
        f"  $ (eq E zero empty (constant {myprop_name} nil) (univ base) (univ (succ base))) $ =\n"
        "  '(extra h_forged levelsNil (instConst instNil) (instSort instBase) (instSort (instSucc instBase)));\n\n"
        "pub theorem _duseMyProp (E: world)\n"
        f"  (h_forged: $ {forged_ax_eq} $):\n"
        f"  $ (eq E zero empty (constant {myprop_name} nil) (univ base) (univ (succ base))) $ =\n"
        "  '(extra h_forged levelsNil (instConst instNil) (instSort instBase) (instSort (instSucc instBase)));\n",
        encoding="utf-8",
    )
    c4c1_mm0.write_text(
        first_ax_spec + "\n"
        "theorem _duseMyProp__prop (E: world):\n"
        f"  $ {forged_ax_eq} $ >\n"
        f"  $ (eq E zero empty (constant {myprop_name} nil) (univ base) (univ (succ base))) $;\n\n"
        "theorem _duseMyProp (E: world):\n"
        f"  $ {forged_ax_eq} $ >\n"
        f"  $ (eq E zero empty (constant {myprop_name} nil) (univ base) (univ (succ base))) $;\n",
        encoding="utf-8",
    )
    run("mm0-rs", "compile", "-W", str(c4c1_mm1), str(c4c1_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(c4c1_mmb), stdin=c4c1_mm0.read_text(encoding="utf-8"), cwd=forge_dir, expect_code=0)
    run(str(ARENA_BIN), "--check-license", str(c4c1_mmb), str(ax_thm_ndjson), cwd=LEAN, expect_code=1, expect_text="REJECT:")
    run(str(ARENA_BIN), "--replay-claims", str(c4c1_mmb), str(ax_thm_ndjson), cwd=LEAN, expect_code=1, expect_text="REJECT:")
    print(f"  [PASS CTRL 4c1] forged equation USED on ax: stock mm0-c accepted relative MMB; --check-license & --replay-claims REFUSED")

    # Control 4c-ii: Forged `equation` for admitted axiom `myProp` on exact `useMyProp` conclusion
    c4c_mm1 = forge_dir / "c4c_forged_ax_eq.mm1"
    c4c_mmb = forge_dir / "c4c_forged_ax_eq.mmb"
    c4c_mm0 = forge_dir / "c4c_forged_ax_eq.mm0"
    c4c_mm1.write_text(
        real_ax_mm1_text.replace(
            f"(h0: $ (has E {myprop_name} zero (univ base)) $)",
            f"(h_forged: $ {forged_ax_eq} $)\n  (h0: $ (has E {myprop_name} zero (univ base)) $)",
            1,
        ),
        encoding="utf-8",
    )
    c4c_mm0.write_text(
        real_ax_spec_text.replace(
            f"  $ (has E {myprop_name} zero (univ base)) $ >",
            f"  $ {forged_ax_eq} $ >\n  $ (has E {myprop_name} zero (univ base)) $ >",
            1,
        ),
        encoding="utf-8",
    )
    run("mm0-rs", "compile", str(c4c_mm1), str(c4c_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(c4c_mmb), stdin=c4c_mm0.read_text(encoding="utf-8"), cwd=forge_dir, expect_code=0)
    run(str(ARENA_BIN), "--check-license", str(c4c_mmb), str(ax_thm_ndjson), cwd=LEAN, expect_code=1, expect_text="unlicensed world hypothesis")
    run(str(ARENA_BIN), "--replay-claims", str(c4c_mmb), str(ax_thm_ndjson), cwd=LEAN, expect_code=1, expect_text="REJECT:")
    print(f"  [PASS CTRL 4c2] forged equation exact conc: stock mm0-c accepted relative MMB; --check-license & --replay-claims REFUSED")

    # Control 4d: Independent sort-pattern matching controls (`matchAxiomFormation?`)!
    #   4d-i: Altered `T` — NDJSON declares `axiom foo : Type`, MMB proves `Prop ≡ Prop : Type`.
    #   4d-ii: Non-sort RHS — NDJSON declares `axiom badLam : fun p:Prop => p`, MMB proves
    #          `(fun p:Prop => p) ≡ (fun p:Prop => p) : (Prop -> Prop)` (valid MM0 proof, NOT `univ _`).
    ax_type_ndjson = forge_dir / "ax_type.ndjson"
    ax_type_ndjson.write_text(
        "\n".join([
            meta_line,
            '{"in":1,"str":{"pre":0,"str":"foo"}}',
            '{"il":1,"succ":0}',
            '{"ie":0,"sort":1}',
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
        ]) + "\n",
        encoding="utf-8",
    )
    c4d1_mm1 = forge_dir / "c4d1_altered_T.mm1"
    c4d1_mmb = forge_dir / "c4d1_altered_T.mmb"
    c4d1_mm0 = forge_dir / "c4d1_altered_T.mm0"
    c4d1_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem foo (E: world):\n"
        "  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $ =\n"
        "  '(sortEq levelZero);\n",
        encoding="utf-8",
    )
    c4d1_mm0.write_text(
        base_joined.read_text(encoding="utf-8") + "\n"
        "theorem foo (E: world):\n"
        "  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $;\n",
        encoding="utf-8",
    )
    run("mm0-rs", "compile", "-W", str(c4d1_mm1), str(c4d1_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(c4d1_mmb), stdin=c4d1_mm0.read_text(encoding="utf-8"), cwd=forge_dir, expect_code=0)
    run(str(ARENA_BIN), "--check-license", str(c4d1_mmb), str(ax_type_ndjson), cwd=LEAN, expect_code=1, expect_text="does not match")
    run(str(ARENA_BIN), "--replay-claims", str(c4d1_mmb), str(ax_type_ndjson), cwd=LEAN, expect_code=1, expect_text="does not match")
    run(
        "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
        "--mmb", str(c4d1_mmb), str(ax_type_ndjson), str(forge_dir / "c4d1_out.mm0"),
        cwd=LEAN, expect_code=1, expect_text="does not match"
    )
    print(f"  [PASS CTRL 4d1] altered axiom T           : stock mm0-c accepted forged MMB; --check-license, --replay-claims & arena_statements --mmb REFUSED")

    c4d2_mm1 = forge_dir / "c4d2_nonsort_rhs.mm1"
    c4d2_mmb = forge_dir / "c4d2_nonsort_rhs.mmb"
    c4d2_mm0 = forge_dir / "c4d2_nonsort_rhs.mm0"
    c4d2_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem badLam (E: world) {x0: expr}:\n"
        "  $ (eq E zero empty (lam x0 (univ base) x0) (lam x0 (univ base) x0) (pi x0 (univ base) (univ base))) $ =\n"
        "  '(lamEq (sortEq levelZero) (var here));\n",
        encoding="utf-8",
    )
    c4d2_mm0.write_text(
        base_joined.read_text(encoding="utf-8") + "\n"
        "theorem badLam (E: world) {x0: expr}:\n"
        "  $ (eq E zero empty (lam x0 (univ base) x0) (lam x0 (univ base) x0) (pi x0 (univ base) (univ base))) $;\n",
        encoding="utf-8",
    )
    run("mm0-rs", "compile", "-W", str(c4d2_mm1), str(c4d2_mmb), cwd=forge_dir, expect_code=0)
    run("mm0-c", str(c4d2_mmb), stdin=c4d2_mm0.read_text(encoding="utf-8"), cwd=forge_dir, expect_code=0)
    run(str(ARENA_BIN), "--check-license", str(c4d2_mmb), str(bad_lam_ndjson), cwd=LEAN, expect_code=1, expect_text="does not match")
    run(str(ARENA_BIN), "--replay-claims", str(c4d2_mmb), str(bad_lam_ndjson), cwd=LEAN, expect_code=1, expect_text="does not match")
    run(
        "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
        "--mmb", str(c4d2_mmb), str(bad_lam_ndjson), str(forge_dir / "c4d2_out.mm0"),
        cwd=LEAN, expect_code=1, expect_text="does not match"
    )
    print(f"  [PASS CTRL 4d2] non-sort axiom conclusion : stock mm0-c accepted forged MMB; --check-license, --replay-claims & arena_statements --mmb REFUSED")

    print("\nALL PACKAGE 2c ITEM 3 AXIOM CHECKS PASSED.")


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
        work_tmp = tempfile.TemporaryDirectory(prefix="check_axioms_2c_")
        args.work = Path(work_tmp.name)
    verify_axioms(args.suite.resolve(), args.work.resolve())


if __name__ == "__main__":
    main()
