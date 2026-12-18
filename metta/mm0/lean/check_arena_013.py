#!/usr/bin/env python3
"""End-to-end Package 1 reproducer for Arena tutorial 013 (013_thmProof.ndjson).

Verifies:
  1. Pinned SHA-256 of metta/mm0/lean/arena/013_thmProof.ndjson.
  2. Independent public statement generation (arena_statements.lean, no proof producer).
  3. Automatic core-fragment derivation reconstruction & alpha compilation (arena_mm0.lean).
  4. Stock mm0-rs compile -W and stock mm0-c verification against independent statements.
  5. Lean admission-license verification via checkWorldFacts / World.reflect_constant.
  6. Formalized SpecParserSoundness verification (with internal dummies) + Transform MMB/MMU checks.
  7. All 6 Package-1 negative controls, all 3 alpha negative controls, and 5 decline controls.
  8. Existing 25-result baseline gate (check.py without --update).
  9. Single-process per-stage benchmark (NDJSON decode, statement gen, reconstruction,
     MM1 emission, mm0-rs, stock mm0-c) with bytes, steps, and reused references.

Inputs (command-line options; the gate reads no fixed local locations):
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
  --transform  Optional directory with the Transform-calculus checkers `mmb_tcalc` and
               `mm0_tcalc`; when given, every produced MMB is also checked by them.
Tools: stock `mm0-c` and `mm0-rs` (MM0 repository) on PATH.
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import sys
import time

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "lean/mettapedia"
INPUT_NDJSON = HERE / "arena/013_thmProof.ndjson"
EXPECTED_SHA256 = "4368d1189e8d4b9f1d26aec79856d3700d74b73d67d4693ee4454d87a1289688"


def lake_env_cmd() -> list[str]:
    """`GATE_LEAN_PATH`, when set, runs `lean` with that `LEAN_PATH` instead of `lake env`."""
    override = os.environ.get("GATE_LEAN_PATH")
    if override:
        return ["env", f"LEAN_PATH={override}"]
    return ["lake", "env"]


def run(*cmd, cwd=HERE, stdin=None, expect_code=0, expect_text=None):
    from verdict_check import assert_arena_verdict
    proc = subprocess.run(cmd, cwd=cwd, input=stdin, text=True, capture_output=True)
    assert_arena_verdict(cmd, proc)
    combined = proc.stdout + proc.stderr
    if expect_code is not None:
        if isinstance(expect_code, tuple):
            ok = proc.returncode in expect_code
        elif expect_code == "nonzero":
            ok = proc.returncode != 0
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


def analyze_mmu(mmu_text: str):
    """Parse MMU S-expressions and return per-theorem step counts and reused :let refs."""
    stack = [[]]
    for tok in re.findall(r"[()]|[^\s()]+", mmu_text):
        if tok == "(":
            stack.append([])
        elif tok == ")":
            node = stack.pop()
            stack[-1].append(node)
        else:
            stack[-1].append(tok)
    [decls] = stack
    stats = {}
    for decl in decls:
        if decl[0] != "theorem":
            continue
        _, name, _binders, hyps, _concl, locals_, proof = decl
        let_refs = Counter()
        let_defs = 0
        app_steps = 0

        def walk(node):
            nonlocal let_defs, app_steps
            if isinstance(node, str):
                let_refs[node] += 1
                return
            if node[0] == ":let":
                let_defs += 1
                _, _key, val, body = node
                walk(val)
                walk(body)
                return
            app_steps += 1
            for child in node[2:]:
                walk(child)

        walk(proof)
        hyp_names = {h for h, _ in hyps}
        reused = {k: v for k, v in let_refs.items() if k not in hyp_names and v > 1}
        stats[name] = {
            "hypotheses": len(hyps),
            "dummies": len(locals_),
            "dag_steps": app_steps,
            "let_bindings": let_defs,
            "reused_refs": sum(v - 1 for v in reused.values()),
            "reused_nodes": len(reused),
        }
    return stats


def join_spec(spec_text: str, core_text: str, alpha_text: str) -> str:
    alpha_joined = alpha_text.replace('import "core.mm0";', core_text)
    include = 'import "alpha.mm0";'
    if spec_text.count(include) != 1:
        raise ValueError("unexpected import structure in generated .mm0")
    return spec_text.replace(include, alpha_joined)


def verify_all(work: Path, transform: Path | None, bench_iters: int, skip_baseline: bool):
    work.mkdir(parents=True, exist_ok=True)

    # 1. Verify pinned SHA-256 of 013_thmProof.ndjson
    actual_sha = hashlib.sha256(INPUT_NDJSON.read_bytes()).hexdigest()
    if actual_sha != EXPECTED_SHA256:
        raise RuntimeError(f"SHA-256 mismatch: got {actual_sha}, expected {EXPECTED_SHA256}")
    print(f"[PASS] SHA-256 verified: {actual_sha}")

    core_text = (HERE / "core.mm0").read_text()
    alpha_text = (HERE / "alpha.mm0").read_text()
    (work / "core.mm0").write_text(core_text)
    (work / "alpha.mm0").write_text(alpha_text)
    base_mm1 = work / "base.mm1"
    base_mmb = work / "base.mmb"
    base_joined = work / "base_joined.mm0"
    base_mm1.write_text(alpha_text)
    base_joined.write_text(alpha_text.replace('import "core.mm0";', core_text))
    run("mm0-rs", "compile", "-W", base_mm1, base_mmb, cwd=work)
    run("mm0-c", base_mmb, stdin=base_joined.read_text(), cwd=work)
    print("[PASS] core.mm0 + alpha.mm0 compiled (mm0-rs -W) and verified (stock mm0-c)")

    # 2. Deliverable 1: Independent public statement generator
    stmt_mm0 = work / "013_thmProof.mm0"
    p_stmt = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        str(INPUT_NDJSON), str(stmt_mm0), cwd=LEAN
    )
    print(f"[PASS] Independent statements: {p_stmt.stdout.strip()}")
    spec_text = stmt_mm0.read_text()
    joined_spec_text = join_spec(spec_text, core_text, alpha_text)
    joined_spec = work / "013_joined.mm0"
    joined_spec.write_text(joined_spec_text)

    # 3. Deliverable 2 & 3: Automated proof production + alpha compilation
    out_mm1 = work / "013_thmProof.mm1"
    p_prove = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--prove", str(base_mmb), str(INPUT_NDJSON), str(out_mm1), cwd=LEAN
    )
    for line in p_prove.stdout.strip().splitlines():
        print(f"       {line}")

    # 4. Deliverable 4: Stock mm0-rs + stock mm0-c + license check + formalized spec + Transform
    out_mmb = work / "013_thmProof.mmb"
    out_mmu = work / "013_thmProof.mmu"
    run("mm0-rs", "compile", "-W", out_mm1, out_mmb, cwd=work)
    run("mm0-rs", "compile", "-W", out_mm1, out_mmu, cwd=work)
    run("mm0-c", out_mmb, stdin=joined_spec_text, cwd=work)
    print("[PASS] Stock mm0-c accepted 013_thmProof.mmb against independent 013_thmProof.mm0")

    p_lic = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--check-license", str(out_mmb), str(INPUT_NDJSON), cwd=LEAN
    )
    print(f"[PASS] {p_lic.stdout.strip()}")

    p_spec = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--spec", str(out_mmb), str(joined_spec), str(INPUT_NDJSON), cwd=LEAN
    )
    print(f"[PASS] {p_spec.stdout.strip()}")

    mmu_stats = analyze_mmu(out_mmu.read_text())
    print(f"[INFO] MMU DAG stats: {json.dumps(mmu_stats)}")
    print(f"[INFO] Sizes: mm1={out_mm1.stat().st_size} B, mmb={out_mmb.stat().st_size} B, mmu={out_mmu.stat().st_size} B")

    if transform:
        for tool, art in [("mmb_tcalc", out_mmb), ("mm0_tcalc", out_mmu)]:
            p_t = run(str(transform / tool), str(art), str(joined_spec), cwd=work)
            print(f"[PASS] {tool}: {p_t.stdout.strip()}")

    # 5. Deliverable 5: All 6 Package-1 negative controls
    print("\n=== Running 6 Package-1 negative controls ===")

    def mm0c_reason(proc):
        for ln in (proc.stderr + "\n" + proc.stdout).splitlines():
            if ln.startswith("at ") or "mismatch" in ln or "error" in ln or "disjoint" in ln:
                return ln.strip()
        return (proc.stderr.strip() or proc.stdout.strip())[:120]

    def expect_spec_fail(tag: str, old: str, new: str, mm0c_substr: str, count: int = 1):
        if joined_spec_text.count(old) < count:
            raise RuntimeError(f"[{tag}] pattern not found {count}x in spec: {old!r}")
        altered = work / f"neg_{tag}.mm0"
        altered_text = joined_spec_text.replace(old, new, count)
        altered.write_text(altered_text)
        p1 = run("mm0-c", out_mmb, stdin=altered_text, cwd=work, expect_code="nonzero", expect_text=mm0c_substr)
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
            "--spec", str(out_mmb), str(altered), str(INPUT_NDJSON),
            cwd=LEAN, expect_code="nonzero", expect_text="MM0 specification or proof mismatch"
        )
        print(f"[PASS NEG] {tag}: stock mm0-c refused ({mm0c_reason(p1)}) & SpecParserSoundness refused")

    # Neg 1: Changed binder dependency (lam x1 x0 x1 -> lam x1 x0 x0 in pImpliesP)
    expect_spec_fail(
        "1_changed_binder_dep",
        "(lam x0 (univ base) (lam x1 x0 x1)) (lam x0 (univ base) (lam x1 x0 x1))",
        "(lam x0 (univ base) (lam x1 x0 x0)) (lam x0 (univ base) (lam x1 x0 x0))",
        "at _dpImpliesP:",
    )

    # Neg 2: Changed proof body (thmProof body argument pi x1 x0 x0 -> x0 in both v positions)
    expect_spec_fail(
        "2_changed_proof_body",
        "nil) (pi x1 x0 x0)))",
        "nil) x0))",
        "at _dthmProof:",
        count=2,
    )

    # Neg 3: Changed type (pImpliesP type -> univ base; thmProof type -> univ base; and pImpliesP__prop sort -> univ (succ base))
    expect_spec_fail(
        "3a_changed_type_pImpliesP",
        "(pi x0 (univ base) (pi x1 x0 x0))) $;",
        "(univ base)) $;",
        "at _dpImpliesP: unify failure",
    )
    expect_spec_fail(
        "3b_changed_type_thmProof",
        "(pi x0 (univ base) (pi x1 (pi x2 x0 x0) (pi x2 x0 x0)))) $;",
        "(univ base)) $;",
        "at _dthmProof: unify failure",
    )
    expect_spec_fail(
        "3c_changed_formation_sort_pImpliesP",
        "(pi x0 (univ base) (pi x1 x0 x0)) (univ base)) $;",
        "(pi x0 (univ base) (pi x1 x0 x0)) (univ (succ base))) $;",
        "at _dpImpliesP__prop: expression mismatch",
    )

    # Neg 4: pImpliesP dropped
    # 4a: Drop has-hypothesis in thmProof statement -> stock mm0-c refuses original MMB
    has_line = [ln for ln in spec_text.splitlines() if "(has E " in ln][0]
    expect_spec_fail(
        "4a_pImpliesP_hyp_dropped",
        has_line + "\n",
        "",
        "at _dthmProof: hypothesis number mismatch",
    )
    # 4b: Drop pImpliesP declaration from NDJSON -> reconstructor refuses/declines undeclared constant
    lines = INPUT_NDJSON.read_text().splitlines()
    dropped_ndjson = work / "neg_4b_dropped_pImpliesP.ndjson"
    dropped_ndjson.write_text("\n".join(ln for ln in lines if '"thm":{"all":[1],' not in ln) + "\n")
    p_4b = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--prove", str(base_mmb), str(dropped_ndjson), str(work / "neg_4b.mm1"),
        cwd=LEAN, expect_code=2, expect_text="undeclared constant 'pImpliesP'"
    )
    print(f"[PASS NEG] 4b_pImpliesP_decl_dropped: reconstructor declined ({p_4b.stderr.strip()})")

    # Neg 5: pImpliesP's type altered
    # 5a: Alter pImpliesP's type in thmProof's has-hypothesis against original MMB -> stock mm0-c refuses
    expect_spec_fail(
        "5a_pImpliesP_type_altered_in_spec",
        "zero (pi x0 (univ base) (pi x1 x0 x0))) $ >",
        "zero (univ base)) $ >",
        "at _dthmProof:",
    )
    # 5b: Build a valid relative MMB where the second theorem genuinely USES an altered has-hypothesis
    #     for pImpliesP (stock mm0-c accepts relative to that altered hypothesis;
    #     checkWorldFacts / World.reflect_constant REFUSES it!)
    pimp_name_term = re.search(r"\(has E (\([^$]+\)) zero", has_line).group(1)
    forged_mm1 = work / "neg_5b_forged_has.mm1"
    forged_mmb = work / "neg_5b_forged_has.mmb"
    forged_mm0 = work / "neg_5b_forged_has.mm0"
    forged_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem _dpImpliesP (E: world) {x0 x1: expr}:\n"
        "  $ (eq E zero empty (lam x0 (univ base) (lam x1 x0 x1)) (lam x0 (univ base) (lam x1 x0 x1)) (pi x0 (univ base) (pi x1 x0 x0))) $ =\n"
        "  '(lamEq (sortEq levelZero) (lamEq (var here) (var here)));\n\n"
        "pub theorem _dthmProof (E: world)\n"
        f"  (h0: $ (has E {pimp_name_term} zero (univ base)) $):\n"
        f"  $ (eq E zero empty (constant {pimp_name_term} nil) (constant {pimp_name_term} nil) (univ base)) $ =\n"
        "  '(constEq h0 levelsNil (instSort instBase));\n"
    )
    forged_mm0.write_text(
        base_joined.read_text() + "\n"
        "theorem _dpImpliesP (E: world) {x0 x1: expr}:\n"
        "  $ (eq E zero empty (lam x0 (univ base) (lam x1 x0 x1)) (lam x0 (univ base) (lam x1 x0 x1)) (pi x0 (univ base) (pi x1 x0 x0))) $;\n\n"
        "theorem _dthmProof (E: world):\n"
        f"  $ (has E {pimp_name_term} zero (univ base)) $ >\n"
        f"  $ (eq E zero empty (constant {pimp_name_term} nil) (constant {pimp_name_term} nil) (univ base)) $;\n"
    )
    run("mm0-rs", "compile", "-W", forged_mm1, forged_mmb, cwd=work)
    run("mm0-c", forged_mmb, stdin=forged_mm0.read_text(), cwd=work)
    # Also craft a forged MMB whose conclusion IS thmProof's exact conclusion, carrying an altered has-type!
    forged_lic_mm1 = work / "neg_5b_forged_lic.mm1"
    forged_lic_mmb = work / "neg_5b_forged_lic.mmb"
    thm_text = out_mm1.read_text()
    forged_lic_text = thm_text.replace(
        "(h0: $ (has E ",
        f"(h_forged: $ (has E {pimp_name_term} zero (univ base)) $)\n  (h0: $ (has E ",
        1,
    )
    forged_lic_mm1.write_text(forged_lic_text)
    # Compile without -W only because h_forged is intentionally an extra forged assumption alongside h0
    run("mm0-rs", "compile", forged_lic_mm1, forged_lic_mmb, cwd=work)
    p_5b = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--check-license", str(forged_lic_mmb), str(INPUT_NDJSON),
        cwd=LEAN, expect_code=1, expect_text="unlicensed world hypothesis"
    )
    print(f"[PASS NEG] 5b_pImpliesP_type_altered_license: relative forged-has MMB accepted by mm0-c, REFUSED by checkWorldFacts/World.reflect_constant ({p_5b.stderr.strip()})")

    # Neg 6: thmProof's proof replayed against a mismatched statement
    pimp_stmt = [blk for blk in spec_text.split("\n\n") if blk.startswith("theorem _dpImpliesP ")][0]
    thm_stmt = [blk for blk in spec_text.split("\n\n") if blk.startswith("theorem _dthmProof ")][0]
    # Replay thmProof's MMB proof against pImpliesP's conclusion (with thmProof's signature/hyp)
    mismatched_thm = thm_stmt.split("$ >\n")[0] + "$ >\n  $ (eq E zero empty (lam x0 (univ base) (lam x1 x0 x1)) (lam x0 (univ base) (lam x1 x0 x1)) (pi x0 (univ base) (pi x1 x0 x0))) $;"
    neg6_spec = join_spec(spec_text.replace(thm_stmt, mismatched_thm, 1), core_text, alpha_text)
    neg6_path = work / "neg_6_replayed_mismatch.mm0"
    neg6_path.write_text(neg6_spec)
    p_6 = run("mm0-c", out_mmb, stdin=neg6_spec, cwd=work, expect_code="nonzero", expect_text="at _dthmProof:")
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--spec", str(out_mmb), str(neg6_path), str(INPUT_NDJSON),
        cwd=LEAN, expect_code="nonzero", expect_text="MM0 specification or proof mismatch"
    )
    print(f"[PASS NEG] 6_thmProof_replayed_mismatch: stock mm0-c refused ({mm0c_reason(p_6)}) & SpecParserSoundness refused")

    # 6. Condition 1(c): All 3 alpha negative controls (each refused by stock mm0-c AND mm0-rs!)
    print("\n=== Running 3 alpha negative controls (Condition 1c) ===")

    # Alpha neg 1: Capturing rename where new name x1 is free in body x1
    # (a) mm0-rs refuses capturing alphaLamRename directly (DV violation)
    a1_mm1 = work / "alpha_neg1_capture.mm1"
    a1_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem capture_rename {x0 x1: expr}:\n"
        "  $ alpha (lam x0 (univ base) x1) (lam x1 (univ base) x1) $ =\n"
        "  '(! alphaLamRename $ x0 $ $ x1 $ $ univ base $ $ x1 $ $ x1 $ (! substFresh $ x0 $ $ x1 $ $ x1 $));\n"
    )
    run("mm0-rs", "compile", "-W", a1_mm1, work / "alpha_neg1.mmb",
        cwd=work, expect_code="nonzero", expect_text="disjoint variable violation at alphaLamRename")
    # (b) Stock mm0-c refuses a forged MMB that bypasses mm0-rs and directly invokes Thm 79 (alphaLamRename) with capturing (y, b) = (x1, x1)
    a1_valid_mm1 = work / "alpha_neg1_valid.mm1"
    a1_valid_mmb = work / "alpha_neg1_valid.mmb"
    a1_valid_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem rename_test {x0 x1 x2: expr}:\n"
        "  $ alpha (lam x0 (univ base) x2) (lam x1 (univ base) x2) $ =\n"
        "  '(! alphaLamRename $ x0 $ $ x1 $ $ univ base $ $ x2 $ $ x2 $ (! substFresh $ x0 $ $ x1 $ $ x2 $));\n"
    )
    run("mm0-rs", "compile", "-W", a1_valid_mm1, a1_valid_mmb, cwd=work)
    a1_bad_spec = (
        base_joined.read_text() + "\n"
        "theorem rename_test {x0 x1 x2: expr}:\n"
        "  $ alpha (lam x0 (univ base) x1) (lam x1 (univ base) x1) $;\n"
    )
    # Forge MMB by rewriting URef 2 -> URef 1 and Ref 2 -> Ref 1 in the last theorem
    raw_mmb = bytearray(a1_valid_mmb.read_bytes())
    _, _, _, _, _, nthms, _, p_thms, p_proof = struct.unpack_from("<4sBBHIIIII", raw_mmb, 0)
    nargs, _, p_args = struct.unpack_from("<HHI", raw_mmb, p_thms + (nthms - 1) * 8)
    u_start = p_args + nargs * 8
    pos = p_proof
    last_thm_pos = None
    while pos < len(raw_mmb):
        b = raw_mmb[pos]
        cmd, sz = b & 0x3F, (b >> 6) & 3
        if cmd == 0:
            break
        val, hdr = (
            (0, 1) if sz == 0 else
            (raw_mmb[pos + 1], 2) if sz == 1 else
            (struct.unpack_from("<H", raw_mmb, pos + 1)[0], 3) if sz == 2 else
            (struct.unpack_from("<I", raw_mmb, pos + 1)[0], 5)
        )
        if cmd == 0x06:
            last_thm_pos = pos
        pos += val if val else hdr
    for i in range(u_start, u_start + 32):
        if raw_mmb[i] == 0x72 and raw_mmb[i + 1] == 0x02:
            raw_mmb[i + 1] = 0x01
    for i in range(last_thm_pos + 2, pos):
        if raw_mmb[i] == 0x52 and raw_mmb[i + 1] == 0x02:
            raw_mmb[i + 1] = 0x01
    a1_forged_mmb = work / "alpha_neg1_forged_dv.mmb"
    a1_forged_mmb.write_bytes(raw_mmb)
    p_a1_dv = run("mm0-c", a1_forged_mmb, stdin=a1_bad_spec, cwd=work, expect_code="nonzero",
                  expect_text="at rename_test: disjoint variable violation")
    p_a1_c = run("mm0-c", a1_valid_mmb, stdin=a1_bad_spec, cwd=work, expect_code="nonzero",
                 expect_text="at rename_test:")
    print(f"[PASS ALPHA NEG 1] capturing rename: mm0-rs DV violation + stock mm0-c forged MMB ({mm0c_reason(p_a1_dv)}) + stock mm0-c spec check ({mm0c_reason(p_a1_c)})")

    # Alpha neg 2: Non-alpha pair pi x0 (univ base) (pi x1 x0 x0) vs pi x0 (univ base) (pi x1 x1 x1)
    a2_valid_mm1 = work / "alpha_neg2_valid.mm1"
    a2_valid_mmb = work / "alpha_neg2_valid.mmb"
    a2_valid_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem nonalpha_test {x0 x1 x2: expr}:\n"
        "  $ alpha (pi x0 (univ base) (pi x1 x0 x0)) (pi x0 (univ base) (pi x2 x0 x0)) $ =\n"
        "  '(alphaPiCong alphaRefl (alphaPiRename substFresh));\n"
    )
    run("mm0-rs", "compile", "-W", a2_valid_mm1, a2_valid_mmb, cwd=work)
    a2_bad_spec = (
        base_joined.read_text() + "\n"
        "theorem nonalpha_test {x0 x1 x2: expr}:\n"
        "  $ alpha (pi x0 (univ base) (pi x1 x0 x0)) (pi x0 (univ base) (pi x1 x1 x1)) $;\n"
    )
    p_a2_c = run("mm0-c", a2_valid_mmb, stdin=a2_bad_spec, cwd=work, expect_code="nonzero",
                 expect_text="at nonalpha_test:")
    a2_attempt_mm1 = work / "alpha_neg2_attempt.mm1"
    a2_attempt_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem nonalpha_attempt {x0 x1: expr}:\n"
        "  $ alpha (pi x0 (univ base) (pi x1 x0 x0)) (pi x0 (univ base) (pi x1 x1 x1)) $ =\n"
        "  '(alphaPiCong alphaRefl (alphaPiCong alphaRefl alphaRefl));\n"
    )
    run("mm0-rs", "compile", "-W", a2_attempt_mm1, work / "alpha_neg2_attempt.mmb",
        cwd=work, expect_code="nonzero", expect_text="failed to unify")
    print(f"[PASS ALPHA NEG 2] non-alpha pair (pi x A (pi y x x) vs pi x A (pi y y y)): mm0-rs refused + stock mm0-c refused ({mm0c_reason(p_a2_c)})")

    # Alpha neg 3: eqAlpha at a non-alpha type
    a3_attempt_mm1 = work / "alpha_neg3_attempt.mm1"
    a3_attempt_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem eqalpha_bad_type (E: world) {x0 x1: expr}:\n"
        "  $ eq E zero empty (lam x0 (univ base) (lam x1 x0 x1)) (lam x0 (univ base) (lam x1 x0 x1)) (pi x0 (univ base) (pi x1 x0 x1)) $ =\n"
        "  '(eqAlpha (lamEq (sortEq levelZero) (lamEq (var here) (var here))) alphaRefl alphaRefl (alphaPiCong alphaRefl (alphaPiCong alphaRefl alphaRefl)));\n"
    )
    run("mm0-rs", "compile", "-W", a3_attempt_mm1, work / "alpha_neg3_attempt.mmb",
        cwd=work, expect_code="nonzero", expect_text="failed to unify")
    expect_spec_fail(
        "alpha3_eqAlpha_non_alpha_type",
        "(pi x0 (univ base) (pi x1 (pi x2 x0 x0) (pi x2 x0 x0)))) $;",
        "(pi x0 (univ base) (pi x1 (pi x2 x0 x0) (pi x2 x0 x1)))) $;",
        "at _dthmProof:",
    )
    print("[PASS ALPHA NEG 3] eqAlpha at non-alpha type: mm0-rs refused + stock mm0-c refused")

    # 6b. Package 1 Correction: 4 Positive Variation Controls + Strict 4-Way Outcome Separation
    print("\n=== Running 4 positive variation controls (all must ACCEPT via stock mm0-c) ===")
    base_013_lines = lines  # 26 lines from 013_thmProof.ndjson
    meta_line = lines[0]

    pos_cases = [
        (
            "pos1_useAgain",
            base_013_lines + [
                '{"in":10,"str":{"pre":0,"str":"useAgain"}}',
                '{"const":{"name":4,"us":[]},"ie":14}',
                '{"thm":{"all":[10],"levelParams":[],"name":10,"type":10,"value":14}}',
            ],
            3,
        ),
        (
            "pos2_same_constant_cited_twice",
            base_013_lines + [
                '{"in":10,"str":{"pre":0,"str":"useTwice"}}',
                '{"const":{"name":4,"us":[]},"ie":14}',
                '{"app":{"arg":7,"fn":14},"ie":15}',   # thmProof p  (under [h, f, p])
                '{"app":{"arg":2,"fn":15},"ie":16}',   # thmProof p f
                '{"app":{"arg":16,"fn":15},"ie":17}',  # thmProof p (thmProof p f)
                '{"app":{"arg":1,"fn":17},"ie":18}',   # thmProof p (thmProof p f) h
                '{"ie":19,"lam":{"binderInfo":"default","body":18,"name":3,"type":2}}',
                '{"ie":20,"lam":{"binderInfo":"default","body":19,"name":5,"type":3}}',
                '{"ie":21,"lam":{"binderInfo":"default","body":20,"name":2,"type":0}}',
                '{"thm":{"all":[10],"levelParams":[],"name":10,"type":10,"value":21}}',
            ],
            3,
        ),
        (
            "pos3_nested_domain_cited_under_ho_binders",
            base_013_lines + [
                '{"in":10,"str":{"pre":0,"str":"underHO"}}',
                '{"bvar":3,"ie":14}',
                '{"forallE":{"binderInfo":"default","body":14,"name":3,"type":7},"ie":15}',
                '{"forallE":{"binderInfo":"default","body":15,"name":5,"type":8},"ie":16}',
                '{"forallE":{"binderInfo":"default","body":16,"name":5,"type":9},"ie":17}',
                '{"forallE":{"binderInfo":"default","body":17,"name":2,"type":0},"ie":18}',
                '{"const":{"name":4,"us":[]},"ie":19}',
                '{"app":{"arg":14,"fn":19},"ie":20}',  # thmProof p (under [h, f, g, p])
                '{"app":{"arg":2,"fn":20},"ie":21}',   # thmProof p f
                '{"app":{"arg":21,"fn":7},"ie":22}',   # g (thmProof p f)
                '{"app":{"arg":22,"fn":20},"ie":23}',  # thmProof p (g (thmProof p f))
                '{"app":{"arg":1,"fn":23},"ie":24}',   # thmProof p (g (thmProof p f)) h
                '{"ie":25,"lam":{"binderInfo":"default","body":24,"name":3,"type":7}}',
                '{"ie":26,"lam":{"binderInfo":"default","body":25,"name":5,"type":8}}',
                '{"ie":27,"lam":{"binderInfo":"default","body":26,"name":5,"type":9}}',
                '{"ie":28,"lam":{"binderInfo":"default","body":27,"name":2,"type":0}}',
                '{"thm":{"all":[10],"levelParams":[],"name":10,"type":18,"value":28}}',
            ],
            3,
        ),
        (
            "pos4_three_decl_chain",
            [
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"step1"}}',
                '{"in":2,"str":{"pre":0,"str":"p"}}',
                '{"in":3,"str":{"pre":0,"str":"f"}}',
                '{"in":4,"str":{"pre":0,"str":"h"}}',
                '{"in":5,"str":{"pre":0,"str":"g"}}',
                '{"in":6,"str":{"pre":0,"str":"step2"}}',
                '{"in":7,"str":{"pre":0,"str":"step3"}}',
                '{"ie":0,"sort":0}',
                '{"bvar":0,"ie":1}',
                '{"bvar":1,"ie":2}',
                '{"bvar":2,"ie":3}',
                '{"bvar":3,"ie":4}',
                # ie 5: p -> p at depth 1
                '{"forallE":{"binderInfo":"default","body":2,"name":4,"type":1},"ie":5}',
                # ie 6: p -> p at depth 2
                '{"forallE":{"binderInfo":"default","body":3,"name":4,"type":2},"ie":6}',
                # ie 7: (p -> p) -> (p -> p) at depth 1
                '{"forallE":{"binderInfo":"default","body":6,"name":3,"type":5},"ie":7}',
                # ie 8: forall p, (p -> p) -> p -> p (type of step1 and step3)
                '{"forallE":{"binderInfo":"default","body":7,"name":2,"type":0},"ie":8}',
                # step1 value: lam p f h, f h
                '{"app":{"arg":1,"fn":2},"ie":9}',
                '{"ie":10,"lam":{"binderInfo":"default","body":9,"name":4,"type":2}}',
                '{"ie":11,"lam":{"binderInfo":"default","body":10,"name":3,"type":5}}',
                '{"ie":12,"lam":{"binderInfo":"default","body":11,"name":2,"type":0}}',
                '{"thm":{"all":[1],"levelParams":[],"name":1,"type":8,"value":12}}',
                # step2 type: forall p, ((p -> p) -> (p -> p)) -> (p -> p) -> p -> p
                '{"forallE":{"binderInfo":"default","body":4,"name":4,"type":3},"ie":13}',
                '{"forallE":{"binderInfo":"default","body":13,"name":3,"type":6},"ie":14}',
                '{"forallE":{"binderInfo":"default","body":14,"name":5,"type":7},"ie":15}',
                '{"forallE":{"binderInfo":"default","body":15,"name":2,"type":0},"ie":16}',
                # step2 value: lam p g f h, step1 p (g (step1 p f)) h
                '{"const":{"name":1,"us":[]},"ie":17}',
                '{"app":{"arg":4,"fn":17},"ie":18}',
                '{"app":{"arg":2,"fn":18},"ie":19}',
                '{"app":{"arg":19,"fn":3},"ie":20}',
                '{"app":{"arg":20,"fn":18},"ie":21}',
                '{"app":{"arg":1,"fn":21},"ie":22}',
                '{"ie":23,"lam":{"binderInfo":"default","body":22,"name":4,"type":3}}',
                '{"ie":24,"lam":{"binderInfo":"default","body":23,"name":3,"type":6}}',
                '{"ie":25,"lam":{"binderInfo":"default","body":24,"name":5,"type":7}}',
                '{"ie":26,"lam":{"binderInfo":"default","body":25,"name":2,"type":0}}',
                '{"thm":{"all":[6],"levelParams":[],"name":6,"type":16,"value":26}}',
                # step3 value: lam p f h, step2 p (lam k : p -> p, k) f h  (cites step2 only, passes binder arg!)
                '{"const":{"name":6,"us":[]},"ie":27}',
                '{"app":{"arg":3,"fn":27},"ie":28}',   # step2 p (under [h, f, p])
                # lam k : (p -> p at depth 3), k
                '{"ie":29,"lam":{"binderInfo":"default","body":1,"name":5,"type":13}}',
                '{"app":{"arg":29,"fn":28},"ie":30}',  # step2 p (lam k, k)
                '{"app":{"arg":2,"fn":30},"ie":31}',   # step2 p (lam k, k) f
                '{"app":{"arg":1,"fn":31},"ie":32}',   # step2 p (lam k, k) f h
                '{"ie":33,"lam":{"binderInfo":"default","body":32,"name":4,"type":2}}',
                '{"ie":34,"lam":{"binderInfo":"default","body":33,"name":3,"type":5}}',
                '{"ie":35,"lam":{"binderInfo":"default","body":34,"name":2,"type":0}}',
                '{"thm":{"all":[7],"levelParams":[],"name":7,"type":8,"value":35}}',
            ],
            3,
        ),
    ]

    for tag, content_lines, expected_decls in pos_cases:
        pos_dir = work / tag
        pos_dir.mkdir(exist_ok=True)
        pos_in = pos_dir / f"{tag}.ndjson"
        pos_in.write_text("\n".join(content_lines) + "\n")
        pos_mm0 = pos_dir / f"{tag}.mm0"
        pos_mm1 = pos_dir / f"{tag}.mm1"
        pos_mmb = pos_dir / f"{tag}.mmb"
        pos_mmu = pos_dir / f"{tag}.mmu"
        pos_joined = pos_dir / f"{tag}_joined.mm0"
        (pos_dir / "core.mm0").write_text(core_text)
        (pos_dir / "alpha.mm0").write_text(alpha_text)
        # End-to-end --verify command checks ACCEPT (exit 0) directly
        p_ver = run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
            "--verify", str(base_mmb), str(HERE / "core.mm0"), str(HERE / "alpha.mm0"),
            str(pos_in), str(pos_dir / "e2e"),
            cwd=LEAN, expect_code=0, expect_text=f"ACCEPT: stock mm0-c and licenses verified {expected_decls} declaration(s)"
        )
        # Also run independent statement gen + prove + mm0-rs -W + stock mm0-c + formalized spec + Transform
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
            str(pos_in), str(pos_mm0), cwd=LEAN, expect_code=0, expect_text="ACCEPT:"
        )
        pos_joined_text = join_spec(pos_mm0.read_text(), core_text, alpha_text)
        pos_joined.write_text(pos_joined_text)
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
            "--prove", str(base_mmb), str(pos_in), str(pos_mm1),
            cwd=LEAN, expect_code=0, expect_text="ACCEPT:"
        )
        run("mm0-rs", "compile", "-W", pos_mm1, pos_mmb, cwd=pos_dir)
        run("mm0-rs", "compile", "-W", pos_mm1, pos_mmu, cwd=pos_dir)
        run("mm0-c", pos_mmb, stdin=pos_joined_text, cwd=pos_dir)
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
            "--spec", str(pos_mmb), str(pos_joined), str(pos_in),
            cwd=LEAN, expect_code=0, expect_text="ACCEPT: FORMALIZED SPEC OK:"
        )
        if transform:
            for tool, art in [("mmb_tcalc", pos_mmb), ("mm0_tcalc", pos_mmu)]:
                run(str(transform / tool), str(art), str(pos_joined), cwd=pos_dir)
        pos_stats = analyze_mmu(pos_mmu.read_text())
        print(f"[PASS POS] {tag}: ACCEPT (exit 0) via stock mm0-c + reflect_constant_apart + SpecParserSoundness; stats={json.dumps(pos_stats)}")

    # 6c. Strict 4-way outcome separation controls
    print("\n=== Running strict 4-way outcome separation controls ===")
    # (a) Witness-check failure MUST exit 3 with PRODUCER-ERROR (NEVER REJECT!)
    p_pe1 = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--test-producer-error", str(INPUT_NDJSON),
        cwd=LEAN, expect_code=3, expect_text="PRODUCER-ERROR:"
    )
    if "REJECT:" in (p_pe1.stdout + p_pe1.stderr):
        raise RuntimeError("witness-check failure leaked REJECT label!")
    print(f"[PASS OUTCOME] witness-check failure: exit=3 ({p_pe1.stderr.strip()})")

    # (b) Mismatched base MMB inventory MUST exit 3 with PRODUCER-ERROR (NEVER REJECT!)
    bad_base_mm1 = work / "bad_base.mm1"
    bad_base_mmb = work / "bad_base.mmb"
    bad_base_mm1.write_text("sort s;\n")
    run("mm0-rs", "compile", "-W", bad_base_mm1, bad_base_mmb, cwd=work)
    p_pe2 = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--prove", str(bad_base_mmb), str(INPUT_NDJSON), str(work / "bad_base_out.mm1"),
        cwd=LEAN, expect_code=3, expect_text="PRODUCER-ERROR:"
    )
    if "REJECT:" in (p_pe2.stdout + p_pe2.stderr):
        raise RuntimeError("base inventory failure leaked REJECT label!")
    print(f"[PASS OUTCOME] base inventory mismatch: exit=3 ({p_pe2.stderr.strip()})")

    # (c) Malformed NDJSON MUST exit 1 with REJECT:
    malformed_ndjson = work / "reject_malformed.ndjson"
    malformed_ndjson.write_text("{not valid json\n")
    p_rej = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--verify", str(base_mmb), str(HERE / "core.mm0"), str(HERE / "alpha.mm0"),
        str(malformed_ndjson), str(work / "rej_e2e"),
        cwd=LEAN, expect_code=1, expect_text="REJECT:"
    )
    print(f"[PASS OUTCOME] malformed NDJSON: exit=1 ({p_rej.stderr.strip()})")

    # 7. Decline controls (unsupported syntax & exhausted fuel MUST decline with exit code 2, not reject!)
    print("\n=== Running 6 decline controls ===")
    meta_line = lines[0]

    decline_cases = [
        (
            "unsupported_version",
            '{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"githash":"0","version":"4.36.0"}}}\n',
            "unsupported lean4export NDJSON format version '3.2.0'",
        ),
        (
            "unsupported_proj",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d"}}',
                '{"ie":0,"sort":0}',
                '{"ie":1,"proj":{"typeName":1,"idx":0,"struct":0}}',
                '{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}',
            ]) + "\n",
            "unsupported expression constructor 'proj'",
        ),
        (
            "natVal_without_Nat",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d"}}',
                '{"ie":0,"sort":0}',
                '{"ie":1,"natVal":"42"}',
                '{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}',
            ]) + "\n",
            "Nat literal requires admitted Nat inductive",
        ),
        (
            "unsupported_strVal",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d"}}',
                '{"ie":0,"sort":0}',
                '{"ie":1,"strVal":"hello"}',
                '{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}',
            ]) + "\n",
            "unsupported expression constructor 'strVal'",
        ),
        (
            "unsupported_unsafe_opaque_decl",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d"}}',
                '{"ie":0,"sort":0}',
                '{"opaque":{"all":[1],"isUnsafe":true,"levelParams":[],"name":1,"type":0,"value":0}}',
            ]) + "\n",
            "unsupported unsafe opaque",
        ),
        (
            "unsupported_unsafe_def",
            "\n".join([
                meta_line,
                '{"in":1,"str":{"pre":0,"str":"d"}}',
                '{"ie":0,"sort":0}',
                '{"def":{"all":[1],"hints":"abbrev","levelParams":[],"name":1,"safety":"unsafe","type":0,"value":0}}',
            ]) + "\n",
            "unsupported definition safety 'unsafe'",
        ),
    ]
    for tag, content, substr in decline_cases:
        p_in = work / f"decline_{tag}.ndjson"
        p_in.write_text(content)
        p_dec = run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
            str(p_in), str(work / f"decline_{tag}.mm0"),
            cwd=LEAN, expect_code=2, expect_text=substr
        )
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
            "--prove", str(base_mmb), str(p_in), str(work / f"decline_{tag}.mm1"),
            cwd=LEAN, expect_code=2, expect_text=substr
        )
        print(f"[PASS DECLINE] {tag}: exit=2 ({p_dec.stderr.strip()})")

    # Decline 5: Exhausted search fuel
    p_fuel = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--prove", "--fuel", "2", str(base_mmb), str(INPUT_NDJSON), str(work / "decline_fuel.mm1"),
        cwd=LEAN, expect_code=2, expect_text="search fuel exhausted"
    )
    print(f"[PASS DECLINE] exhausted_fuel: exit=2 ({p_fuel.stderr.strip()})")

    # 7b. Package 2c Item 1: Non-Prop theorem formation control (`theorem t : Type := Prop`)
    #     - Producer (--prove and --verify-mmb): DECLINE (exit 2) with specific formation reason
    #       (never REJECT without a refutation theorem, and distinct from fuel/unsupported).
    #     - Independent statements + replay (--replay-claims, --check-license, stock mm0-c):
    #       REFUSE (exit 1) a value-only certificate proving only `Prop : Type`.
    print("\n=== Running non-Prop theorem formation control (sortAsTheorem: Type := Prop) ===")
    sort_dir = work / "sort_as_theorem"
    sort_dir.mkdir(exist_ok=True)
    (sort_dir / "core.mm0").write_text(core_text)
    (sort_dir / "alpha.mm0").write_text(alpha_text)
    sort_ndjson = sort_dir / "sortAsTheorem.ndjson"
    sort_ndjson.write_text("\n".join([
        meta_line,
        '{"in":1,"str":{"pre":0,"str":"t"}}',
        '{"il":1,"succ":0}',
        '{"ie":0,"sort":0}',
        '{"ie":1,"sort":1}',
        '{"thm":{"all":[1],"levelParams":[],"name":1,"type":1,"value":0}}',
    ]) + "\n")
    # Producer side MUST decline with specific formation reason
    p_sort_prove = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--prove", str(base_mmb), str(sort_ndjson), str(sort_dir / "sort.mm1"),
        cwd=LEAN, expect_code=2, expect_text="formation not established:"
    )
    p_sort_vmmb = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--verify-mmb", str(base_mmb), str(sort_ndjson), str(sort_dir / "vmmb_out"),
        cwd=LEAN, expect_code=2, expect_text="formation not established:"
    )
    # Independent statements require BOTH `t__prop` (`Type : Prop`) and `t` (`Prop : Type`)
    sort_stmt_mm0 = sort_dir / "sortAsTheorem.mm0"
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        str(sort_ndjson), str(sort_stmt_mm0),
        cwd=LEAN, expect_code=0, expect_text="ACCEPT: wrote 2 public MM0 statements"
    )
    sort_stmt_text = sort_stmt_mm0.read_text()
    if "theorem _dt__prop " not in sort_stmt_text or "theorem _dt " not in sort_stmt_text:
        raise RuntimeError(f"sortAsTheorem.mm0 missing _dt__prop or _dt:\n{sort_stmt_text}")
    sort_joined_text = join_spec(sort_stmt_text, core_text, alpha_text)
    # Value-only MMB proves `Prop : Type` validly against a value-only spec,
    # yet MUST be REFUSED by stock mm0-c, --replay-claims, and --check-license against real spec!
    sort_val_mm1 = sort_dir / "sort_value_only.mm1"
    sort_val_mmb = sort_dir / "sort_value_only.mmb"
    sort_val_only_mm0 = sort_dir / "sort_value_only_joined.mm0"
    sort_val_mm1.write_text(
        'import "alpha.mm0";\n'
        "pub theorem _dt (E: world):\n"
        "  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $ =\n"
        "  '(sortEq levelZero);\n"
    )
    sort_val_only_mm0.write_text(
        base_joined.read_text() + "\n"
        "theorem _dt (E: world):\n"
        "  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $;\n"
    )
    run("mm0-rs", "compile", "-W", sort_val_mm1, sort_val_mmb, cwd=sort_dir)
    run("mm0-c", sort_val_mmb, stdin=sort_val_only_mm0.read_text(), cwd=sort_dir)
    p_sort_mm0c = run("mm0-c", sort_val_mmb, stdin=sort_joined_text, cwd=sort_dir, expect_code="nonzero")
    p_sort_replay = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--replay-claims", str(sort_val_mmb), str(sort_ndjson),
        cwd=LEAN, expect_code=1, expect_text="REJECT:"
    )
    p_sort_lic = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--check-license", str(sort_val_mmb), str(sort_ndjson),
        cwd=LEAN, expect_code=1, expect_text="REJECT:"
    )
    print(f"[PASS FORMATION] sortAsTheorem: producer DECLINE ({p_sort_prove.stderr.strip()}); "
          f"--verify-mmb DECLINE ({p_sort_vmmb.stderr.strip()}); "
          f"value-only MMB REFUSED by stock mm0-c ({mm0c_reason(p_sort_mm0c)}), "
          f"--replay-claims ({p_sort_replay.stderr.strip()}), --check-license ({p_sort_lic.stderr.strip()})")

    # 8. Deliverable 6: Persistent-process per-stage benchmark
    print(f"\n=== Running single-process per-stage benchmark ({bench_iters} iterations + 1 warmup) ===")
    bench_dir = work / "bench"
    bench_dir.mkdir(exist_ok=True)
    p_bench = run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_mm0.lean",
        "--bench", str(base_mmb), str(INPUT_NDJSON),
        str(HERE / "core.mm0"), str(HERE / "alpha.mm0"),
        str(bench_dir), str(bench_iters),
        cwd=LEAN
    )
    print(p_bench.stdout.strip())

    # Also measure direct mm0-rs and stock mm0-c without the ~5.5 GiB Lean interpreter fork() PTE copy
    bench_spec_bytes = (bench_dir / "bench_joined.mm0").read_bytes()
    bench_mm1 = str(bench_dir / "bench.mm1")
    bench_mmb = str(bench_dir / "bench.mmb")

    def direct_bench(label, fn):
        fn()  # warmup
        samples = []
        for _ in range(bench_iters):
            t0 = time.perf_counter_ns()
            fn()
            samples.append((time.perf_counter_ns() - t0) / 1e6)
        samples.sort()
        n = len(samples)
        med = samples[n // 2]
        p90 = samples[min(n - 1, (9 * n) // 10)]
        print(f"DIRECT_TIMING\t{label}\tmedian_ms={med:.3f}\tp90_ms={p90:.3f}\tmin_ms={samples[0]:.3f}\tmax_ms={samples[-1]:.3f}\tn={n}")

    direct_bench("5_mm0_rs_compile_direct", lambda: subprocess.run(
        ["mm0-rs", "compile", "-W", bench_mm1, bench_mmb], check=True, capture_output=True
    ))
    direct_bench("6_stock_mm0_c_direct", lambda: subprocess.run(
        ["mm0-c", bench_mmb], input=bench_spec_bytes, check=True, capture_output=True
    ))

    # 9. Baseline 25-result gate (check.py without --update)
    if not skip_baseline:
        print("\n=== Re-verifying existing 25-result gate (check.py without --update) ===")
        cmd = ["lake", "env", "python3", str(HERE / "check.py")]
        if transform:
            cmd += ["--transform", str(transform)]
        p_base = run(*cmd, cwd=LEAN)
        for line in p_base.stdout.strip().splitlines()[-10:]:
            print(f"       {line}")
        print("[PASS] 25-result baseline gate (check.py without --update) green!")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    parser.add_argument("--transform", type=Path, help="directory containing mmb_tcalc and mm0_tcalc")
    parser.add_argument("--iters", type=int, default=31, help="measured iterations for single-process benchmark")
    parser.add_argument("--skip-baseline", action="store_true", help="skip re-running 25-result check.py")
    args = parser.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_arena_013_")
        args.work = Path(work_tmp.name)
    verify_all(args.work.resolve(), args.transform.resolve() if args.transform else None, args.iters, args.skip_baseline)


if __name__ == "__main__":
    main()
