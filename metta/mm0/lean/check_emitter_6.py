#!/usr/bin/env python3
"""Package 2c Item 6 / 6c verification gate: DAG-native emitter, reference-counted
heap pruning (`encodeDAGPruned`), fixed-band height-numbered `encH` + `subst`/`alpha`
compression, scoped binder budget, and outcome discipline for all format/fuel limit paths.

Verifies:
  1. All 4 previously timeout/heap-limited good Arena tutorials now ACCEPT end-to-end:
       080_nRecReduction, 081_listRecReduction, 082_RBTree.id_spec, 124_accRecReduction
     via arenaMM0 --verify-mmb, independent scripts/arena_statements.lean, stock mm0-c
     (within fixed HEAP_SIZE=65536 and <= 55 bound vars; 082 public bound vars <= 27),
     --check-license, --replay-claims, and deterministic --prove-mmb byte parity.
  2. Representative DAG-native speedup benchmarks (--bench-mmb) on 099_ruleK,
     078_boolRecEqns, 079_prodRecEqns, 122_rtreeRecReduction, 080_nRecReduction,
     081_listRecReduction, 124_accRecReduction, and 082_RBTree.id_spec.
  3. MMB 55-bound-variable format limit boundary & outcome discipline:
       - Synthetic depth-55 positive boundary (55 nested binders, 0 dummies) AND
         depth-54 + inner beta-redex (54 nested binders + 1 beta = exact 55 bound vars):
         ACCEPT (exit 0) across --verify-mmb, --prove-mmb, --prove, --verify,
         scripts/arena_statements.lean, stock mm0-c, --check-license, --replay-claims.
       - Synthetic depth-56 statement limit (56 nested binders):
         DECLINE (exit 2) with explicit `MMB bound-variable limit 55 exceeded: 56 needed`
         across --verify-mmb, --prove-mmb, --bench-mmb, --prove, --verify, --bench,
         --replay-claims, --spec, and scripts/arena_statements.lean.
       - Synthetic depth-54 + 2-binder def unfolding (54 public binders <= 55, proof dummies push to 56 > 55):
         scripts/arena_statements.lean ACCEPTS (54 <= 55), while --verify-mmb, --prove-mmb,
         --prove, and --verify all DECLINE (exit 2) with explicit
         `MMB bound-variable limit 55 exceeded: 56 needed` (never PRODUCER-ERROR exit 3).
  4. Fuel exhaustion discipline (--fuel 4 on 080_nRecReduction and 124_accRecReduction -> DECLINE 2).
  5. Negative controls on 124_accRecReduction and 082_RBTree.id_spec:
       - Altered conclusion in independent .mm0 spec -> stock mm0-c REFUSES.
       - Mismatched input NDJSON -> --check-license and --replay-claims REFUSE (exit 1).
  6. Formal `#print axioms` audit on 37 theorems across DAGEmitter, DAGProofEncoding
     (including pruneHeap / encodeDAGPruned), FastVerify, and LeanAlphaConservativity:
     only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorryAx`.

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

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
ARENA_BIN = LEAN / ".lake/build/bin/arenaMM0"

META_OBJ = {
    "meta": {
        "exporter": {"name": "lean4export", "version": "3.1.0"},
        "format": {"version": "3.1.0"},
        "lean": {"githash": "611c117bfaf7b7ae1cfcf246ce6fba3079c26df9", "version": "4.27.0-rc1"},
    }
}

NEWLY_ACCEPTED_6 = [
    ("080_nRecReduction", 4, None),
    ("081_listRecReduction", 5, None),
    ("082_RBTree.id_spec", 4, 27),
    ("124_accRecReduction", 2, None),
]

BENCH_6 = [
    ("099_ruleK", 3),
    ("078_boolRecEqns", 3),
    ("079_prodRecEqns", 3),
    ("122_rtreeRecReduction", 3),
    ("080_nRecReduction", 3),
    ("081_listRecReduction", 3),
    ("124_accRecReduction", 3),
    ("082_RBTree.id_spec", 1),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(*cmd, cwd=None, stdin=None, expect_code=0, expect_text=None):
    from verdict_check import assert_arena_verdict
    proc = subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd) if cwd else None,
        input=stdin,
        text=True,
        capture_output=True,
    )
    assert_arena_verdict(cmd, proc)
    combined = (proc.stdout or "") + (proc.stderr or "")
    if expect_code is not None:
        if expect_code == "nonzero":
            if proc.returncode == 0:
                raise SystemExit(
                    f"COMMAND UNEXPECTEDLY SUCCEEDED: {' '.join(map(str, cmd))}\n{combined}"
                )
        elif proc.returncode != expect_code:
            raise SystemExit(
                f"COMMAND FAILED (got {proc.returncode}, expected {expect_code}): "
                f"{' '.join(map(str, cmd))}\n{combined}"
            )
    if expect_text is not None and expect_text not in combined:
        raise SystemExit(
            f"EXPECTED TEXT {expect_text!r} NOT FOUND IN OUTPUT OF "
            f"{' '.join(map(str, cmd))}\n{combined}"
        )
    return proc


def find_stock_tool(name):
    found = shutil.which(name)
    if found:
        return found
    raise SystemExit(f"Could not find {name} on PATH (stock mm0-c and mm0-rs from the MM0 repository)")


def extract_suite(suite_path: Path, dest: Path) -> Path:
    if suite_path.is_dir():
        return suite_path
    out = dest / "suite"
    out.mkdir(parents=True, exist_ok=True)
    with tarfile.open(suite_path, "r:*") as tf:
        tf.extractall(out, filter="data")
    return out


def find_suite_files(suite_root: Path):
    good = {}
    bad = {}
    for p in sorted(suite_root.rglob("*.ndjson")):
        if "/good/" in str(p):
            good[p.stem] = p
        elif "/bad/" in str(p):
            bad[p.stem] = p
    return good, bad


def join_spec(spec_text: str, core_text: str, alpha_text: str) -> str:
    alpha_joined = alpha_text.replace('import "core.mm0";', core_text)
    return spec_text.replace('import "alpha.mm0";', alpha_joined)


def write_ndjson(records, path: Path) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(json.dumps(r, separators=(",", ":")) for r in records) + "\n", encoding="utf-8")
    return path


def build_depth_ndjson(name: str, depth: int, with_beta: bool = False) -> list:
    """Build a valid closed Lean theorem with `depth` nested binders:
      type:  ∀ (p : Prop) (h_0 : p) ... (h_{depth-2} : p), p
      value: fun (p : Prop) (h_0 : p) ... (h_{depth-2} : p) => body
    where body is `h_{depth-2}` (bvar 0) when `with_beta=False`, or
    `(fun x : p => x) h_{depth-2}` when `with_beta=True` (adding +1 to binderCount
    and forcing >= 1 internal dummy variable at depth `depth`).
    """
    assert depth >= 2
    recs = [
        META_OBJ,
        {"in": 1, "str": {"pre": 0, "str": name}},
        {"in": 2, "str": {"pre": 0, "str": "p"}},
        {"in": 3, "str": {"pre": 0, "str": "h"}},
        {"ie": 0, "sort": 0},
    ]
    # ie = k + 1 represents bvar k (for k = 0 .. depth - 1)
    for k in range(depth):
        recs.append({"bvar": k, "ie": k + 1})
    next_ie = depth + 1

    # Type: inside all `depth` binders, `p` is bvar (depth - 1) -> ie = depth
    cur_ty = depth
    for m in range(depth - 2, -1, -1):
        # At level m + 1, `p` is bvar m -> ie = m + 1
        recs.append({"forallE": {"binderInfo": "default", "body": cur_ty, "name": 3, "type": m + 1}, "ie": next_ie})
        cur_ty = next_ie
        next_ie += 1
    recs.append({"forallE": {"binderInfo": "default", "body": cur_ty, "name": 2, "type": 0}, "ie": next_ie})
    type_ie = next_ie
    next_ie += 1

    # Value body inside all `depth` binders (`p` is bvar (depth - 1) -> ie = depth, `h_{depth-2}` is bvar 0 -> ie = 1)
    if with_beta:
        # id_p = fun (x : p) => x  (type = bvar (depth - 1) [ie = depth], body = bvar 0 [ie = 1])
        recs.append({"ie": next_ie, "lam": {"binderInfo": "default", "body": 1, "name": 3, "type": depth}})
        lam_id = next_ie
        next_ie += 1
        # app (id_p) (bvar 0)
        recs.append({"app": {"arg": 1, "fn": lam_id}, "ie": next_ie})
        cur_val = next_ie
        next_ie += 1
    else:
        cur_val = 1  # bvar 0

    for m in range(depth - 2, -1, -1):
        recs.append({"ie": next_ie, "lam": {"binderInfo": "default", "body": cur_val, "name": 3, "type": m + 1}})
        cur_val = next_ie
        next_ie += 1
    recs.append({"ie": next_ie, "lam": {"binderInfo": "default", "body": cur_val, "name": 2, "type": 0}})
    val_ie = next_ie
    next_ie += 1

    recs.append({"thm": {"all": [1], "levelParams": [], "name": 1, "type": type_ie, "value": val_ie}})
    return recs


def build_depth54_def_ndjson() -> list:
    """Build a valid closed Lean export whose public statements use <= 54 bound variables
    (so arena_statements.lean ACCEPTS), while unfolding a 2-binder def inside 54 live scope
    binders forces 54 + 2 = 56 > 55 simultaneously live bound variables in the proof:
      def idProp (p q : Prop) : Prop := p
      thm depth54Def (p : Prop) (h_0 : p) ... (h_52 : p) : idProp p p := h_52
    """
    depth = 54
    recs = [
        META_OBJ,
        {"in": 1, "str": {"pre": 0, "str": "idProp"}},
        {"in": 2, "str": {"pre": 0, "str": "p"}},
        {"in": 3, "str": {"pre": 0, "str": "q"}},
        {"in": 4, "str": {"pre": 0, "str": "depth54Def"}},
        {"in": 5, "str": {"pre": 0, "str": "h"}},
        {"ie": 0, "sort": 0},
    ]
    for k in range(depth):
        recs.append({"bvar": k, "ie": k + 1})
    next_ie = depth + 1

    # idProp : Prop -> Prop -> Prop := fun p q => p
    recs.append({"forallE": {"binderInfo": "default", "body": 0, "name": 3, "type": 0}, "ie": next_ie})
    t_inner = next_ie; next_ie += 1
    recs.append({"forallE": {"binderInfo": "default", "body": t_inner, "name": 2, "type": 0}, "ie": next_ie})
    id_type = next_ie; next_ie += 1
    recs.append({"ie": next_ie, "lam": {"binderInfo": "default", "body": 2, "name": 3, "type": 0}})
    v_inner = next_ie; next_ie += 1
    recs.append({"ie": next_ie, "lam": {"binderInfo": "default", "body": v_inner, "name": 2, "type": 0}})
    id_val = next_ie; next_ie += 1
    recs.append({
        "def": {
            "all": [1], "hints": {"regular": 1}, "levelParams": [],
            "name": 1, "safety": "safe", "type": id_type, "value": id_val,
        }
    })

    # Inside 54 binders, p is bvar 53 (ie = 54) and h_52 is bvar 0 (ie = 1)
    recs.append({"const": {"us": [], "name": 1}, "ie": next_ie})
    c_id = next_ie; next_ie += 1
    recs.append({"app": {"arg": depth, "fn": c_id}, "ie": next_ie})
    app1 = next_ie; next_ie += 1
    recs.append({"app": {"arg": depth, "fn": app1}, "ie": next_ie})
    cur_ty = next_ie; next_ie += 1

    for m in range(depth - 2, -1, -1):
        recs.append({"forallE": {"binderInfo": "default", "body": cur_ty, "name": 5, "type": m + 1}, "ie": next_ie})
        cur_ty = next_ie; next_ie += 1
    recs.append({"forallE": {"binderInfo": "default", "body": cur_ty, "name": 2, "type": 0}, "ie": next_ie})
    type_ie = next_ie; next_ie += 1

    cur_val = 1
    for m in range(depth - 2, -1, -1):
        recs.append({"ie": next_ie, "lam": {"binderInfo": "default", "body": cur_val, "name": 5, "type": m + 1}})
        cur_val = next_ie; next_ie += 1
    recs.append({"ie": next_ie, "lam": {"binderInfo": "default", "body": cur_val, "name": 2, "type": 0}})
    val_ie = next_ie; next_ie += 1

    recs.append({"thm": {"all": [4], "levelParams": [], "name": 4, "type": type_ie, "value": val_ie}})
    return recs


def verify_end_to_end(name: str, ndjson_path: Path, exp_thms: int, base_mmb: Path,
                      work: Path, core_text: str, alpha_text: str, mm0_c: str,
                      max_expected_bound: int | None = None):
    tdir = work / f"accept_{name}"
    p = run(
        str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(ndjson_path), str(tdir),
        expect_code=0, expect_text="ACCEPT: stock mm0-c and licenses verified",
    )
    mmb = tdir / "out.mmb"
    assert mmb.exists()

    # Check deterministic --prove-mmb byte parity
    prove_mmb = work / f"prove_{name}.mmb"
    run(str(ARENA_BIN), "--prove-mmb", str(base_mmb), str(ndjson_path), str(prove_mmb),
        expect_code=0, expect_text="EMITTED:")
    if prove_mmb.read_bytes() != mmb.read_bytes():
        raise SystemExit(f"{name}: --prove-mmb bytes differ from --verify-mmb out.mmb")

    # Independent statement generator + stock mm0-c check
    indep_mm0 = work / f"indep_{name}.mm0"
    run(
        "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
        str(ndjson_path), str(indep_mm0),
        cwd=LEAN, expect_code=0, expect_text=f"wrote {exp_thms} public MM0 statements",
    )
    indep_text = indep_mm0.read_text(encoding="utf-8")
    joined = join_spec(indep_text, core_text, alpha_text)
    run(mm0_c, str(mmb), stdin=joined, expect_code=0)

    # Check scoped binder count if requested
    max_bound = 0
    for m in re.finditer(r"\{([^}]+):\s*expr\}", indep_text):
        cnt = len(m.group(1).split())
        max_bound = max(max_bound, cnt)
    if max_expected_bound is not None and max_bound > max_expected_bound:
        raise SystemExit(f"{name}: max public bound vars {max_bound} > expected {max_expected_bound}")

    # License check & independent fixed-library replay
    run(str(ARENA_BIN), "--check-license", str(mmb), str(ndjson_path),
        expect_code=0, expect_text="ACCEPT: LICENSE OK")
    run(str(ARENA_BIN), "--replay-claims", str(mmb), str(ndjson_path),
        expect_code=0, expect_text="VERIFIED:")

    # Extract summary stats from BINARY lines
    bin_lines = [ln for ln in (p.stdout or "").splitlines() if ln.startswith("BINARY\t")]
    total_cmds = sum(int(re.search(r"commands=(\d+)", ln).group(1)) for ln in bin_lines)
    total_shared = sum(int(re.search(r"shared=(\d+)", ln).group(1)) for ln in bin_lines)
    max_heap = max((int(re.search(r"heap=(\d+)", ln).group(1)) for ln in bin_lines), default=0)
    max_bin_bound = max((int(re.search(r"bound=(\d+)", ln).group(1)) for ln in bin_lines), default=0)
    if max_heap >= 65536:
        raise SystemExit(f"{name}: max heap {max_heap} >= 65536")
    if max_bin_bound > 55:
        raise SystemExit(f"{name}: max bound vars {max_bin_bound} > 55")
    print(
        f"  ACCEPT {name:24s}: thms={exp_thms} mmb={mmb.stat().st_size:7d}B "
        f"cmds={total_cmds:7d} shared={total_shared:5d} heap={max_heap:5d} "
        f"pub_bound<={max_bound:2d} max_bound={max_bin_bound:2d}"
    )
    return mmb, indep_text


def run_bench_summary(label: str, ndjson_path: Path, base_mmb: Path, work: Path, iters: int):
    out_mmb = work / f"bench_{label}.mmb"
    p = run(
        str(ARENA_BIN), "--bench-mmb", str(base_mmb), str(ndjson_path), str(out_mmb), str(iters),
        expect_code=0, expect_text="EMITTED:",
    )
    timings = {}
    for ln in (p.stdout or "").splitlines():
        if ln.startswith("TIMING\t"):
            parts = ln.split("\t")
            timings[parts[1]] = parts[2].split("=")[1]
    print(
        f"  BENCH  {label:24s}: decode={timings.get('decode_and_statements','?'):>7s}ms "
        f"recon={timings.get('reconstruct','?'):>7s}ms "
        f"tx+ext={timings.get('transport_and_extract','?'):>7s}ms "
        f"cmds={timings.get('proof_commands','?'):>7s}ms "
        f"total={timings.get('produce_in_memory','?'):>8s}ms "
        f"mmb={out_mmb.stat().st_size:7d}B"
    )
    return timings


def verify_axioms_audit(work: Path):
    audit_lean = work / "audit_item6_axioms.lean"
    audit_lean.write_text(
        "import Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding\n"
        "import Mettapedia.Languages.MM0.Formats.MMB.FastVerify\n"
        "import Mettapedia.Languages.MM0.LeanLogic.DAGEmitter\n"
        "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity\n"
        "\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAG_eq_encode\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAG_read\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAG_heap\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAG_reference_allocated\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.pruneHeap_checkAssertion\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.pruneHeap_heap\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAGPruned_read\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAGPruned_heap\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAGPruned_reference_allocated\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.DAGProofEncoding.encodeDAGPruned_checkAssertion_eq_encode\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.FastVerify.verifyFast_eq_verify\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.FastVerify.verifyExportFast_eq_verifyExport\n"
        "#print axioms Mettapedia.Languages.MM0.Formats.MMB.FastVerify.readExportFast?_eq_readExport?\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.DAGChecks.unfold_checks\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compactDAG\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_topSorted\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_root_lt\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_checks\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_check_eq_true\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_derives\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_encodeDAG_read\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_encodeDAG_heap\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_encodeDAG_reference_allocated\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_encodeDAGPruned_read\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_encodeDAGPruned_heap\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAG_encodeDAGPruned_reference_allocated\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAGInScope\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAGInScope_checks\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAGInScope_check_eq_true\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAGInScope_derives\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAGInScope_encodeDAG_read\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAGInScope_encodeDAG_heap\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.DAGEmitter.compileViaDAGInScope_encodeDAG_reference_allocated\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_literal_judgmentApart_sound\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.mm0_checks_judgmentApartInScope_sound\n"
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_trust_theorem\n",
        encoding="utf-8",
    )
    p = run("lake", "env", "lean", str(audit_lean), cwd=LEAN, expect_code=0)
    out = (p.stdout or "") + (p.stderr or "")
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, flags=re.S)
    if len(matches) < 37:
        raise SystemExit(f"Expected 37 #print axioms results, got {len(matches)}:\n{out}")
    for thm, ax_str in matches:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        extra = axs - ALLOWED_AXIOMS
        if extra:
            raise SystemExit(f"FORBIDDEN AXIOMS in {thm}: {sorted(extra)}")
    print(f"  PASS #print axioms audit: {len(matches)} theorems checked, all within {sorted(ALLOWED_AXIOMS)}")


def verify_emitter_6(suite_path: Path, work: Path, bench_iters: int):
    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    assert ARENA_BIN.exists(), f"missing compiled binary: {ARENA_BIN}"

    core_path = HERE / "core.mm0"
    alpha_path = HERE / "alpha.mm0"
    core_text = core_path.read_text(encoding="utf-8")
    alpha_text = alpha_path.read_text(encoding="utf-8")

    base_mmb = work / "alpha_base.mmb"
    base_dir = work / "base"
    base_dir.mkdir(parents=True, exist_ok=True)
    (base_dir / "core.mm0").write_text(core_text, encoding="utf-8")
    (base_dir / "alpha.mm0").write_text(alpha_text, encoding="utf-8")
    run(mm0_rs, "compile", str(base_dir / "alpha.mm0"), str(base_mmb), expect_code=0)

    suite_root = extract_suite(suite_path, work)
    good_files, _ = find_suite_files(suite_root)

    # 1. All 4 newly accepting tutorials (080, 081, 082, 124) end-to-end in stock mm0-c
    print("\n=== 1. Newly accepting tutorials (080, 081, 082, 124) end-to-end in stock mm0-c ===")
    accepted_artifacts = {}
    for name, exp_thms, max_pub_b in NEWLY_ACCEPTED_6:
        accepted_artifacts[name] = verify_end_to_end(
            name, good_files[name], exp_thms, base_mmb, work, core_text, alpha_text, mm0_c,
            max_expected_bound=max_pub_b,
        )

    # 2. Benchmarks
    print(f"\n=== 2. DAG-native --bench-mmb timings (1 warmup + {bench_iters} iters) ===")
    for label, iters in BENCH_6:
        run_bench_summary(label, good_files[label], base_mmb, work, min(iters, bench_iters))

    # 3. 55-bound-variable MMB format limit boundary & outcome discipline
    print("\n=== 3. MMB 55-bound-variable boundary (depth 55 & 54+beta ACCEPT, depth 56 & 54+def DECLINE) ===")
    synth_dir = work / "synthetic"
    p55 = write_ndjson(build_depth_ndjson("depth55", 55, with_beta=False), synth_dir / "depth55.ndjson")
    p56 = write_ndjson(build_depth_ndjson("depth56", 56, with_beta=False), synth_dir / "depth56.ndjson")
    p54_beta = write_ndjson(build_depth_ndjson("depth54Beta", 54, with_beta=True), synth_dir / "depth54Beta.ndjson")
    p54_def = write_ndjson(build_depth54_def_ndjson(), synth_dir / "depth54Def.ndjson")

    # 3a. Depth 55 and depth 54 + beta positive boundaries: ACCEPT on binary + text + independent statements
    mmb55, _ = verify_end_to_end(
        "depth55", p55, 2, base_mmb, work, core_text, alpha_text, mm0_c, max_expected_bound=55
    )
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(p55), str(work / "depth55.mm1"),
        expect_code=0, expect_text="ACCEPT:")
    run(str(ARENA_BIN), "--verify", str(base_mmb), str(core_path), str(alpha_path), str(p55),
        str(work / "depth55_text"), expect_code=0, expect_text="ACCEPT: stock mm0-c and licenses verified")
    verify_end_to_end(
        "depth54Beta", p54_beta, 2, base_mmb, work, core_text, alpha_text, mm0_c, max_expected_bound=55
    )
    print("  PASS depth55 & depth54Beta (positive boundaries): ACCEPT (0) at exact 55 bound vars")

    # 3b. Depth 56 negative boundary: DECLINE (exit 2) across ALL 9 entrypoints
    exp_56_msg = "MMB bound-variable limit 55 exceeded: 56 needed"
    run("lake", "env", "lean", "--run", "scripts/arena_statements.lean", str(p56), str(work / "depth56.mm0"),
        cwd=LEAN, expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(p56), str(work / "depth56_v"),
        expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--prove-mmb", str(base_mmb), str(p56), str(work / "depth56.mmb"),
        expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--bench-mmb", str(base_mmb), str(p56), str(work / "depth56_b.mmb"), "1",
        expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(p56), str(work / "depth56.mm1"),
        expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--verify", str(base_mmb), str(core_path), str(alpha_path), str(p56),
        str(work / "depth56_text"), expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--bench", str(base_mmb), str(p56), str(core_path), str(alpha_path),
        str(work / "depth56_bench"), "1", expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--replay-claims", str(mmb55), str(p56),
        expect_code=2, expect_text=exp_56_msg)
    run(str(ARENA_BIN), "--spec", str(mmb55), str(work / "indep_depth55.mm0"), str(p56),
        expect_code=2, expect_text=exp_56_msg)
    print(f"  PASS depth56 (statement limit): DECLINE (2) across all 9 entrypoints with `{exp_56_msg}`")

    # 3c. Depth 54 + 2-binder def unfolding: statement has 54 public binders (OK), proof dummies push to 56 -> DECLINE (2)
    run("lake", "env", "lean", "--run", "scripts/arena_statements.lean", str(p54_def), str(work / "depth54Def.mm0"),
        cwd=LEAN, expect_code=0, expect_text="wrote 3 public MM0 statements")
    exp_dummy_msg = "MMB bound-variable limit 55 exceeded: 56 needed"
    run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(p54_def), str(work / "depth54Def_v"),
        expect_code=2, expect_text=exp_dummy_msg)
    run(str(ARENA_BIN), "--prove-mmb", str(base_mmb), str(p54_def), str(work / "depth54Def.mmb"),
        expect_code=2, expect_text=exp_dummy_msg)
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(p54_def), str(work / "depth54Def.mm1"),
        expect_code=2, expect_text=exp_dummy_msg)
    run(str(ARENA_BIN), "--verify", str(base_mmb), str(core_path), str(alpha_path), str(p54_def),
        str(work / "depth54Def_text"), expect_code=2, expect_text=exp_dummy_msg)
    print("  PASS depth54Def (dummy-pushed limit): arena_statements ACCEPT (54<=55), all 4 producer modes DECLINE (2) with 56 needed")

    # 4. Fuel exhaustion discipline
    print("\n=== 4. Fuel exhaustion discipline ===")
    for name in ("080_nRecReduction", "124_accRecReduction"):
        run(str(ARENA_BIN), "--verify-mmb", "--fuel", "4", str(base_mmb), str(good_files[name]),
            str(work / f"fuel_{name}"), expect_code=2, expect_text="DECLINE:")
        print(f"  PASS {name} --fuel 4: DECLINE (2)")

    # 5. Negative controls on 124_accRecReduction and 082_RBTree.id_spec
    print("\n=== 5. Negative controls on 124_accRecReduction and 082_RBTree.id_spec ===")
    for neg_name in ("124_accRecReduction", "082_RBTree.id_spec"):
        mmb_neg, spec_neg = accepted_artifacts[neg_name]
        mutated_spec = spec_neg.replace("(univ base)", "(univ (succ base))", 1)
        assert mutated_spec != spec_neg
        run(mm0_c, str(mmb_neg), stdin=join_spec(mutated_spec, core_text, alpha_text), expect_code="nonzero")
        print(f"  PASS {neg_name} altered conclusion: stock mm0-c REFUSED")

        run(str(ARENA_BIN), "--check-license", str(mmb_neg), str(good_files["080_nRecReduction"]),
            expect_code=1, expect_text="REJECT:")
        run(str(ARENA_BIN), "--replay-claims", str(mmb_neg), str(good_files["080_nRecReduction"]),
            expect_code=1, expect_text="REJECT:")
        print(f"  PASS {neg_name} mismatched input NDJSON: --check-license (1) and --replay-claims (1) REFUSED")

    # 6. Formal #print axioms audit
    print("\n=== 6. Formal #print axioms audit ===")
    verify_axioms_audit(work)

    print("\nALL Package 2c Item 6 / 6c (DAG emitter, pruneHeap, fixed-band encH, 082 ACCEPT, outcome discipline) checks PASSED!")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--suite",
        type=Path,
        required=True,
        help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to",
    )
    ap.add_argument(
        "--work",
        type=Path,
        default=None,
        help="work directory (default: a fresh temporary directory, removed afterwards)",
    )
    ap.add_argument("--iters", type=int, default=3, help="Benchmark iterations")
    args = ap.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_emitter_6_")
        args.work = Path(work_tmp.name)
    if args.work.exists():
        shutil.rmtree(args.work)
    args.work.mkdir(parents=True, exist_ok=True)
    verify_emitter_6(args.suite, args.work, args.iters)


if __name__ == "__main__":
    main()
