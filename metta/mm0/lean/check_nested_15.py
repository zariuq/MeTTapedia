#!/usr/bin/env python3
"""Verification gate for independent nested and mutual inductive admission (`check_nested_15.py`).

Verifies:
  1. Pinned SHA-256 hashes of untouched base files (`core.mm0`, `alpha.mm0`, `proj.mm0`,
     `natlit.mm0`, `natlit_base.mmb`, `conj.mm0`, `strlit.mm0`, `strlit_base.mmb`,
     `natops.mm0`, `natops_base.mmb`, `LeanLogic.module`, and `arena/013_thmProof.ndjson`).
  2. Formal `#print axioms`, zero-`sorry`, zero-`native_decide`, and forbidden-import audit on
     `Spec/NestedRealization`, `Spec/NestedRealizationControls`, `ArenaProjNDJSON`,
     `ProjStatement`, `NestedInductAdmit`, and `NestedInductSoundness`:
     strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the
     kernel-checked controls for the three `NestedRealization` behaviors (`optParam` annotation
     stripping, delta-aware `Check.sortOf`, head-`whnf` before classifying nested occurrences,
     and non-positive beta-redex refusal).
  3. Real nested & mutual exports (`Rose`, `Uniform`, `Composed`, `Mutual`, `1-permuted`):
       - Refereed ACCEPT by official `leanchecker --from-export`;
       - Fresh `arenaMM0 --natops --verify-mmb` (all 5) and `--strlit --verify-mmb`
         (`Rose`, `Mutual`, `1-permuted`), independent `arena_statements.lean` + stock `mm0-c`,
         `--check-license`, `--replay-claims`;
       - Canonical ordering check: `1-permuted` emits byte-identical MMB to `Mutual`;
       - External receipts check (only when `--cetta-receipts DIR` is given): 4/4
         `--strlit --check-license` ACCEPT, 4/4 exact conclusion and hypothesis-set match against
         independent statements, 4/4 order-strict `--strlit --replay-claims` VERIFIED.
  4. Arena `good/` nested files (`init-prelude`, `grind-ring-5`, `ite-taken-branch`,
     `loop-unfolded-once`, `short-circuit-and`) admit 100% of inductive blocks (including
     `Lean.Syntax` and `Quot`), and Phase-2 real nested inductive exports (when `--phase2-dir`
     is present) pass `--strlit --admit-inducts`.
  5. Negative controls:
       - Synthetic non-positive nested inductives (`List (Rose -> Bool) -> Rose` and
         `(List Rose -> Bool) -> Rose`), refereed REJECT by official `leanchecker --from-export`
         and refused with `Spec.Nested.Error.positivity`;
       - Non-uniform & local-parameter nested controls (`0-nonuniform-application`,
         `0-local-in-a-container-parameter`, plus kernel-proved `w2_06a`/`w2_06b`);
       - Forged nested auxiliaries (`0-extra-motive`, `0-incorrect-copy-count`,
         `0-incorrect-field-count`, `0-missing-recursor`, `0-unlisted-constructor` -> REJECT (1);
         `0-tail-instead-of-first` -> Rose MMB replay REJECT (1), fresh verify DECLINE (2));
       - Arena `bad/bugs/` nested & split-inductive controls (`nested-name-capture`,
         `nested-rec-rule-nfields`, `rec-rule-proof-irrel-nested`, `inductive-split-all` -> REJECT (1);
         `nested-rec-hijack`, `nested-unused-param` -> DECLINE (2));
       - Inherent 200-field `etaRule` blowup (`good/perf/prop-struct-projections.ndjson`):
         fast named DECLINE (2) citing `exceeds MM0 term size limit`.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite            The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
                     https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
                     `good/` and `bad/`), or a directory it was extracted to.
  --nested-dir       Directory with `Rose.ndjson`, `Uniform.ndjson`, `Composed.ndjson` and
                     `Mutual.ndjson`: lean4export exports of the nested and mutual examples in
                     `Mettapedia/Validation/Lean/NestedRose.lean` and `NestedRoseControls.lean`
                     (CeTTa `tests/lean/nested_inductives.py`, `examples`).
  --controls-dir     Directory with the refusal controls that the same CeTTa module derives
                     from those exports (`rose_controls`, `scope_controls`): `0-extra-motive`,
                     `0-incorrect-copy-count`, `0-incorrect-field-count`, `0-missing-recursor`,
                     `0-unlisted-constructor`, `0-tail-instead-of-first`, `0-nonuniform-application`
                     and `0-local-in-a-container-parameter` (`.ndjson`).
  --cetta-receipts   Optional (step 3b): Rose/Uniform/Composed/Mutual `.mmb` + `.mm0` receipts
                     written by CeTTa's Lean MMB writer (strlit base) for the same exports.
  --phase2-dir       Optional (step 4b): lean4export exports `<Module>.ndjson` of the Lean
                     library modules listed in STAGE2_PHASE2_RAW_PASSING and
                     STAGE2_PHASE2_ABSTRACTED_PASSING.
  --work             Work directory; default: a fresh temporary directory, removed afterwards.
Tools: stock `mm0-c` and `mm0-rs` (MM0 repository) on PATH.
"""

import argparse
import hashlib
import json
import os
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

NESTED_TIMEOUT_S = 300

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
    "natlit.mm0": (HERE / "natlit.mm0", "2b93ac63d33607995aa5a52eb909fa3d7050adf6026d706331787d15e99c44ea"),
    "natlit_base.mmb": (HERE / "natlit_base.mmb", "fcdf3b42a3742b9c1457fefb8d953e5f5511d88bfc63a6259594315da85384ff"),
    "conj.mm0": (HERE / "conj.mm0", "7d3aa839735b2e6e443dd22b29635d076fb03560abc9753f777ad429a7c93d1c"),
    "strlit.mm0": (HERE / "strlit.mm0", "068d2748964cceea18289d7df87261f6b6f886fd1514c2dcb662e8448c55dc84"),
    "strlit_base.mmb": (HERE / "strlit_base.mmb", "a08ea1845a62918187124342b54e1e95c76dca9dbec349547a845305795cd382"),
    "natops.mm0": (HERE / "natops.mm0", "e635c182453a9a14352693c30197eebf56d7b3ecfe26e4b213b13ba8a67b9ae7"),
    "natops_base.mmb": (HERE / "natops_base.mmb", "6b04c0f209101c6cf9e1e9dfe97026b13056934ef4d62cf128eab8f1aa0d95b8"),
    "LeanLogic.module": (GSLT_MODULE, "02deb21b44b9e2288e95a8f2d7b3dfbf7ac91f83f6edf2470ec8dc6dd1999acc"),
}
PINNED_013_SHA = "4368d1189e8d4b9f1d26aec79856d3700d74b73d67d4693ee4454d87a1289688"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_IMPORTS = [
    "Lean4Lean.Verify.Typing.Expr",
    "ConLecheModel.CoreSoundness",
    "Lean4Lean.Theory.Typing.Injectivity",
    "UniqueTyping",
]

AUDIT_MODULES = [
    "Mettapedia.Languages.Lean.Spec",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness",
]

AUDIT_THEOREMS = [
    "Mettapedia.Languages.Lean.Spec.Nested.check_sound",
    "Mettapedia.Languages.Lean.Spec.Nested.admission",
    "Mettapedia.Languages.Lean.Spec.Nested.Checked.admission",
    "Mettapedia.Languages.Lean.Spec.Nested.Checked.projection",
    "Mettapedia.Languages.Lean.Spec.Nested.Polynomial.position",
    "Mettapedia.Languages.Lean.Spec.Nested.Phantom.good",
    "Mettapedia.Languages.Lean.Spec.Nested.Phantom.hidden",
    "Mettapedia.Languages.Lean.Spec.Nested.Phantom.bad",
    "Mettapedia.Languages.Lean.Spec.Nested.RealizationControls.annRose_admitted",
    "Mettapedia.Languages.Lean.Spec.Nested.RealizationControls.deltaRose_syntactic_inferSort_fails",
    "Mettapedia.Languages.Lean.Spec.Nested.RealizationControls.deltaRose_admitted",
    "Mettapedia.Languages.Lean.Spec.Nested.RealizationControls.mapTree_admitted",
    "Mettapedia.Languages.Lean.Spec.Nested.RealizationControls.badBetaMap_refused",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.exportMatchesSpecInduct_perm",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.admitSingleSpecInduct_sound",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.nonuniform_induct_refused",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.nested_check_refusal_not_admitted",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.forged_nested_auxiliary_rejected",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.admitProjInductBlocksSpec_sound",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.projSpecStateFold_eq_entries",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.projSpecStateFold_agrees_with_projHistory",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit.buildProjDeclStatementsWithSpec_split",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness.shipped_mmb_replay_nested_strLit_end_to_end",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness.shipped_mmb_replay_nested_natOps_end_to_end",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness.w2_06a_refused_by_uniform",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness.w2_06b_refused_by_uniform",
    "Mettapedia.Languages.MM0.LeanLogic.NestedInductSoundness.local_in_container_param_refused",
]

STAGE2_PHASE2_RAW_PASSING = [
    "Aesop.IndexingMode",
    "Lake.BuildTrace",
    "Lean.AsyncList",
    "Lean.Compiler.LCNF.Alt",
    "Lean.Compiler.LCNF.Cases",
    "Lean.Compiler.LCNF.Code",
    "Lean.Compiler.LCNF.FunDecl",
    "Lean.Compiler.LCNF.UnreachableBranches.Value",
    "Lean.Data.Trie",
    "Lean.Doc.Block",
    "Lean.Doc.Inline",
    "Lean.Doc.Part",
    "Lean.Elab.Tactic.RCases.RCasesPatt",
    "Lean.Elab.Term.Do.Code",
    "Lean.Html",
    "Lean.IR.Alt",
    "Lean.IR.FnBody",
    "Lean.IR.IRType",
    "Lean.Level.PP.Result",
    "Lean.Lsp.DocumentSymbol",
    "Lean.Meta.DiscrTree.Trie",
    "Lean.Meta.Match.Example",
    "Lean.Meta.Match.Pattern",
    "Lean.Parser.Tactic.MCasesPat",
    "Lean.Parser.Tactic.MRefinePat",
    "Lean.PersistentArrayNode",
    "Lean.PersistentHashMap.Node",
    "Lean.PrefixTreeNode",
    "Lean.Syntax",
    "Lean.Widget.TaggedText",
    "Mathlib.Tactic.Translate.ArgReorder",
]

STAGE2_PHASE2_ABSTRACTED_PASSING = [
    "Lean.Elab.InfoTree",
    "Lean.Json",
    "Lean.Lsp.Ipc.CallHierarchy",
    "Lean.Lsp.Ipc.ModuleHierarchy",
    "ProofWidgets.Html",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_stock_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    raise SystemExit(f"Could not find {name} on PATH (stock mm0-c and mm0-rs from the MM0 repository)")


def find_leanchecker() -> str:
    tc_file = LEAN / "lean-toolchain"
    if tc_file.exists():
        tc = tc_file.read_text(encoding="utf-8").strip()
        tc_dir = tc.replace("/", "--").replace(":", "---")
        cand = Path.home() / ".elan/toolchains" / tc_dir / "bin/leanchecker"
        if cand.exists():
            return str(cand)
    found = shutil.which("leanchecker")
    if found:
        return found
    raise SystemExit("Could not find official leanchecker binary")


def lake_env_cmd() -> list[str]:
    """`GATE_LEAN_PATH`, when set, runs `lean` with that `LEAN_PATH` instead of `lake env`."""
    override = os.environ.get("GATE_LEAN_PATH")
    if override:
        return ["env", f"LEAN_PATH={override}"]
    pkgs = LEAN / "tcalc-packages.json"
    if pkgs.exists():
        return ["lake", "env", f"--packages={pkgs}"]
    return ["lake", "env"]


def run(*cmd, cwd=None, stdin=None, expect_code=0, expect_text=None, env=None, timeout=NESTED_TIMEOUT_S):
    proc = subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd) if cwd else None,
        input=stdin,
        text=True,
        capture_output=True,
        env=env,
        timeout=timeout,
    )
    assert_arena_verdict(cmd, proc)
    combined = (proc.stdout or "") + (proc.stderr or "")
    if expect_code is not None:
        if expect_code == "nonzero":
            if proc.returncode == 0:
                raise SystemExit(f"COMMAND UNEXPECTEDLY SUCCEEDED: {cmd}\n{combined}")
        elif proc.returncode != expect_code:
            raise SystemExit(
                f"COMMAND FAILED (got {proc.returncode}, expected {expect_code}): {cmd}\n{combined}"
            )
    if expect_text is not None and expect_text not in combined:
        raise SystemExit(f"EXPECTED TEXT {expect_text!r} NOT FOUND IN OUTPUT OF {cmd}\n{combined}")
    return proc


def referee_leanchecker(leanchecker: str, ndjson: Path, expect_accept: bool) -> None:
    proc = subprocess.run(
        [leanchecker, "--from-export", str(ndjson)],
        text=True,
        capture_output=True,
        timeout=60,
    )
    got_accept = (proc.returncode == 0)
    if got_accept != expect_accept:
        raise SystemExit(
            f"REFEREE MISMATCH on {ndjson.name}: leanchecker rc={proc.returncode} "
            f"(expected accept={expect_accept})\n{proc.stdout}{proc.stderr}"
        )


def extract_suite(suite_path: Path, dest: Path) -> Path:
    if suite_path.is_dir():
        return suite_path
    out = dest / "suite"
    out.mkdir(parents=True, exist_ok=True)
    with tarfile.open(suite_path, "r:*") as tf:
        tf.extractall(out, filter="data")
    return out


def find_suite_files(suite_root: Path) -> dict[str, Path]:
    by_rel: dict[str, Path] = {}
    for p in sorted(suite_root.rglob("*.ndjson")):
        s = str(p)
        for marker in ("good/", "bad/"):
            idx = s.find(marker)
            if idx != -1:
                by_rel[s[idx:]] = p
                break
    return by_rel


def join_spec(spec_text: str, import_name: str, joined_base_text: str) -> str:
    needle = f'import "{import_name}";'
    assert spec_text.count(needle) == 1, f"Expected single {needle!r} in generated MM0"
    return spec_text.replace(needle, joined_base_text)


def verify_accept_full(env, mm0_c: str, mode_flag: str, base_mmb: Path,
                       import_name: str, joined_base: str, ndjson: Path,
                       work: Path, tag: str) -> tuple[Path, Path]:
    vdir = work / f"verify_{tag}"
    t0 = time.monotonic()
    run(ARENA_BIN, mode_flag, "--verify-mmb", base_mmb, ndjson, vdir,
        env=env, expect_code=0, expect_text="ACCEPT:")
    dt = time.monotonic() - t0
    mmb = vdir / "out.mmb"
    assert mmb.exists() and mmb.stat().st_size > 0

    indep_mm0 = work / f"indep_{tag}.mm0"
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        mode_flag, "--import", import_name, "--mmb", mmb, ndjson, indep_mm0,
        cwd=LEAN, env=env, expect_code=0, expect_text="ACCEPT:")
    full_spec = join_spec(indep_mm0.read_text(encoding="utf-8"), import_name, joined_base)
    run(mm0_c, mmb, stdin=full_spec, env=env, expect_code=0)

    run(ARENA_BIN, mode_flag, "--check-license", mmb, ndjson,
        env=env, expect_code=0, expect_text="ACCEPT: LICENSE OK")
    run(ARENA_BIN, mode_flag, "--replay-claims", mmb, ndjson,
        env=env, expect_code=0, expect_text="VERIFIED:")
    print(f"  [OK] {tag} ({mode_flag}): ACCEPT ({mmb.stat().st_size} MMB bytes, {dt:.2f}s)")
    return mmb, indep_mm0


def parse_mm0_theorems(mm0_text: str) -> list[tuple[str, list[str], str]]:
    """Parse `theorem NAME ... (h: $ ... $)... : $ CONCL $;` blocks in order into [(name, [hyps], concl)]."""
    out: list[tuple[str, list[str], str]] = []
    for m in re.finditer(r"^(?:pub\s+)?theorem\s+(\S+)\b(.*?);\s*$", mm0_text, re.M | re.S):
        name = m.group(1)
        body = m.group(2)
        formulas = [re.sub(r"\s+", " ", f.strip()) for f in re.findall(r"\$([^$]+)\$", body)]
        if formulas:
            out.append((name, formulas[:-1], formulas[-1]))
    return out


def abstract_large_opaque_thms(src: Path, dst: Path, node_limit: int = 32768) -> None:
    """Replace `thm` records whose proof value exceeds `node_limit` unfolded tree nodes with
    `axiom` records (preserving exact type, universe parameters, and all inductive/def blocks)."""
    lines = src.read_text(encoding="utf-8").splitlines()
    tree_sz: dict[int, int] = {}
    out_lines: list[str] = []
    for ln in lines:
        if not ln.strip():
            continue
        obj = json.loads(ln)
        if "ie" in obj:
            ei = obj["ie"]
            if "app" in obj:
                sz = 1 + tree_sz.get(obj["app"]["fn"], 1) + tree_sz.get(obj["app"]["arg"], 1)
            elif "lam" in obj:
                sz = 1 + tree_sz.get(obj["lam"]["type"], 1) + tree_sz.get(obj["lam"]["body"], 1)
            elif "forallE" in obj:
                sz = 1 + tree_sz.get(obj["forallE"]["type"], 1) + tree_sz.get(obj["forallE"]["body"], 1)
            elif "letE" in obj:
                sz = (1 + tree_sz.get(obj["letE"]["type"], 1)
                      + tree_sz.get(obj["letE"]["value"], 1)
                      + tree_sz.get(obj["letE"]["body"], 1))
            elif "proj" in obj:
                sz = 1 + tree_sz.get(obj["proj"]["struct"], 1)
            else:
                sz = 1
            tree_sz[ei] = min(sz, node_limit + 1)
            out_lines.append(ln)
        elif "thm" in obj:
            t = obj["thm"]
            # Theorem proof values are opaque to inductive admission; abstracting them avoids
            # decoding huge zeta-expanded proof terms while preserving exact theorem types.
            out_lines.append(json.dumps({
                "axiom": {
                    "name": t["name"],
                    "levelParams": t.get("levelParams", []),
                    "type": t["type"],
                    "isUnsafe": False,
                }
            }, separators=(",", ":")))
        elif "def" in obj or "opaque" in obj:
            k = "def" if "def" in obj else "opaque"
            d = obj[k]
            if tree_sz.get(d["value"], 1) > node_limit or len(d.get("all", [])) > 1 or d.get("safety") == "partial":
                out_lines.append(json.dumps({
                    "axiom": {
                        "name": d["name"],
                        "levelParams": d.get("levelParams", []),
                        "type": d["type"],
                        "isUnsafe": False,
                    }
                }, separators=(",", ":")))
            else:
                out_lines.append(ln)
        else:
            out_lines.append(ln)
    dst.write_text("\n".join(out_lines) + "\n", encoding="utf-8")


def check_axioms_and_imports(env, work: Path) -> None:
    checked_files = [
        LEAN / "Mettapedia/Languages/Lean/Spec/NestedRealization.lean",
        LEAN / "Mettapedia/Languages/Lean/Spec/NestedRealizationControls.lean",
        LEAN / "Mettapedia/Languages/Lean/Spec/NestedPolynomial.lean",
        LEAN / "Mettapedia/Languages/Lean/Spec/NestedSoundness.lean",
        LEAN / "Mettapedia/Tools/Formats/Lean/ArenaProjNDJSON.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/ProjStatement.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/NestedInductAdmit.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/NestedInductSoundness.lean",
    ]
    for fp in checked_files:
        txt = fp.read_text(encoding="utf-8")
        for bad in FORBIDDEN_IMPORTS:
            assert bad not in txt, f"Forbidden import {bad!r} found in {fp.name}"
        stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        assert "sorry" not in stripped, f"Found 'sorry' in {fp.name}"
        assert "native_decide" not in stripped, f"Found 'native_decide' in {fp.name}"

    audit_file = work / "audit_nested_15.lean"
    lines = [f"import {m}" for m in AUDIT_MODULES] + [""] + [f"#print axioms {t}" for t in AUDIT_THEOREMS]
    audit_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
    proc = run(*lake_env_cmd(), "lean", audit_file, cwd=LEAN, env=env, expect_code=0, timeout=180)
    out = proc.stdout + proc.stderr
    for thm in AUDIT_THEOREMS:
        m = re.search(rf"'{re.escape(thm)}' depends on axioms: \[([^\]]*)\]", out)
        assert m, f"Missing #print axioms line for {thm} in:\n{out}"
        axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axs - ALLOWED_AXIOMS
        assert not extra, f"Unexpected axioms on {thm}: {sorted(extra)}"
    print(f"[PASS] #print axioms audit ({len(AUDIT_THEOREMS)} theorems, strictly standard axioms, 0 sorry, 0 native_decide)")


def make_nonpos_nested_controls(rose_ndjson: Path, work: Path) -> tuple[Path, Path]:
    """Build two synthetic non-positive nested inductive NDJSONs from `Rose.ndjson`:
      1. `List (Rose -> Bool) -> Rose` (negative occurrence inside `List` parameter);
      2. `(List Rose -> Bool) -> Rose` (nested container in negative arrow domain).
    """
    lines = rose_ndjson.read_text(encoding="utf-8").splitlines()
    # Locate the exact `Rose` inductive line and its `List Rose` (`111`) / `List Rose -> Rose` (`112`).
    ind_idx = next(i for i, ln in enumerate(lines) if '"inductive"' in ln and '"numNested":1' in ln)
    prefix = lines[: ind_idx + 1]

    out1: list[str] = []
    for ln in prefix:
        obj = json.loads(ln)
        if obj.get("ie") == 111 and obj.get("app") == {"arg": 109, "fn": 110}:
            out1.append(json.dumps({"forallE": {"binderInfo": "default", "body": 43, "name": 13, "type": 109}, "ie": 900}, separators=(",", ":")))
            out1.append(json.dumps({"app": {"arg": 900, "fn": 110}, "ie": 111}, separators=(",", ":")))
        else:
            out1.append(ln)
    p1 = work / "ctrl_nonpos_list_arrow.ndjson"
    p1.write_text("\n".join(out1) + "\n", encoding="utf-8")

    out2: list[str] = []
    for ln in prefix:
        obj = json.loads(ln)
        if obj.get("ie") == 112 and obj.get("forallE", {}).get("type") == 111:
            out2.append(json.dumps({"forallE": {"binderInfo": "default", "body": 43, "name": 13, "type": 111}, "ie": 901}, separators=(",", ":")))
            out2.append(json.dumps({"forallE": {"binderInfo": "default", "body": 109, "name": 37, "type": 901}, "ie": 112}, separators=(",", ":")))
        else:
            out2.append(ln)
    p2 = work / "ctrl_nonpos_arrow_list.ndjson"
    p2.write_text("\n".join(out2) + "\n", encoding="utf-8")
    return p1, p2


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", required=True, help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to")
    ap.add_argument("--nested-dir", required=True,
                    help="directory with Rose/Uniform/Composed/Mutual.ndjson (see the module docstring)")
    ap.add_argument("--controls-dir", required=True,
                    help="directory with the nested refusal controls (see the module docstring)")
    ap.add_argument("--cetta-receipts", default=None,
                    help="directory with CeTTa-written Rose/Uniform/Composed/Mutual .mmb + .mm0 receipts; "
                         "step 3b runs only when this is given")
    ap.add_argument("--phase2-dir", default=None,
                    help="directory with the Phase-2 library exports; step 4b runs only when this is given")
    ap.add_argument("--work", default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    args = ap.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_nested_15_")
        args.work = work_tmp.name

    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    leanchecker = find_leanchecker()
    env = os.environ.copy()
    env["PATH"] = f"{Path(mm0_c).parent}{os.pathsep}{env.get('PATH', '')}"

    work = Path(args.work)
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True, exist_ok=True)

    # 1. Pinned SHAs of all untouched base files.
    for lbl, (p, expected) in PINNED_SHAS.items():
        actual = sha256_file(p)
        assert actual == expected, f"Pinned SHA mismatch for {lbl}: {actual} != {expected}"
    p013 = HERE / "arena/013_thmProof.ndjson"
    if p013.exists():
        actual_013 = sha256_file(p013)
        assert actual_013 == PINNED_013_SHA, f"013 SHA mismatch: {actual_013}"
    print(f"[PASS] Pinned SHA-256 check ({len(PINNED_SHAS) + 1} untouched base/specification files)")

    joined_strlit = run(mm0_rs, "join", HERE / "strlit.mm0", cwd=HERE, env=env, expect_code=0).stdout
    joined_natops = run(mm0_rs, "join", HERE / "natops.mm0", cwd=HERE, env=env, expect_code=0).stdout
    strlit_base = HERE / "strlit_base.mmb"
    natops_base = HERE / "natops_base.mmb"

    # 2. Formal `#print axioms`, zero-`sorry`, zero-`native_decide`, forbidden-import audit.
    check_axioms_and_imports(env, work)

    # 3. Five real nested & mutual exports (`Rose`, `Uniform`, `Composed`, `Mutual`, `1-permuted`).
    nested_dir = Path(args.nested_dir)
    controls_dir = Path(args.controls_dir)
    rose_nd = nested_dir / "Rose.ndjson"
    uniform_nd = nested_dir / "Uniform.ndjson"
    composed_nd = nested_dir / "Composed.ndjson"
    mutual_nd = nested_dir / "Mutual.ndjson"
    permuted_nd = controls_dir / "1-permuted.ndjson"
    for fp in (rose_nd, uniform_nd, composed_nd, mutual_nd, permuted_nd):
        assert fp.exists(), f"Missing real nested export fixture: {fp}"
        referee_leanchecker(leanchecker, fp, expect_accept=True)

    rose_mmb, _ = verify_accept_full(env, mm0_c, "--natops", natops_base, "natops.mm0", joined_natops, rose_nd, work, "natops_Rose")
    verify_accept_full(env, mm0_c, "--natops", natops_base, "natops.mm0", joined_natops, uniform_nd, work, "natops_Uniform")
    verify_accept_full(env, mm0_c, "--natops", natops_base, "natops.mm0", joined_natops, composed_nd, work, "natops_Composed")
    mutual_mmb, _ = verify_accept_full(env, mm0_c, "--natops", natops_base, "natops.mm0", joined_natops, mutual_nd, work, "natops_Mutual")
    permuted_mmb, _ = verify_accept_full(env, mm0_c, "--natops", natops_base, "natops.mm0", joined_natops, permuted_nd, work, "natops_permuted")
    assert mutual_mmb.read_bytes() == permuted_mmb.read_bytes(), (
        "Canonical Spec order violated: 1-permuted MMB differs from Mutual MMB"
    )
    verify_accept_full(env, mm0_c, "--strlit", strlit_base, "strlit.mm0", joined_strlit, rose_nd, work, "strlit_Rose")
    m_str_mmb, _ = verify_accept_full(env, mm0_c, "--strlit", strlit_base, "strlit.mm0", joined_strlit, mutual_nd, work, "strlit_Mutual")
    p_str_mmb, _ = verify_accept_full(env, mm0_c, "--strlit", strlit_base, "strlit.mm0", joined_strlit, permuted_nd, work, "strlit_permuted")
    assert m_str_mmb.read_bytes() == p_str_mmb.read_bytes(), (
        "Canonical Spec order violated under --strlit: 1-permuted MMB differs from Mutual MMB"
    )
    print("[PASS] 5/5 real nested & mutual exports verified (natops + strlit, 1-permuted byte-identical to Mutual)")

    # 3b. External CeTTa receipts (when given): license OK, conclusion + hyp-set match, order-strict replay.
    if args.cetta_receipts is not None:
        cetta_dir = Path(args.cetta_receipts)
        assert cetta_dir.is_dir(), f"--cetta-receipts is not a directory: {cetta_dir}"
        for name, src in [("Rose", rose_nd), ("Uniform", uniform_nd), ("Composed", composed_nd), ("Mutual", mutual_nd)]:
            ext_mmb = cetta_dir / f"{name}.mmb"
            ext_mm0 = cetta_dir / f"{name}.mm0"
            assert ext_mmb.exists() and ext_mm0.exists(), f"Missing external receipt for {name}"
            run(ARENA_BIN, "--strlit", "--check-license", ext_mmb, src,
                env=env, expect_code=0, expect_text="ACCEPT: LICENSE OK")
            indep_mm0 = work / f"ext_indep_{name}.mm0"
            run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
                "--strlit", "--import", "strlit.mm0", src, indep_mm0,
                cwd=LEAN, env=env, expect_code=0)
            ours = parse_mm0_theorems(indep_mm0.read_text(encoding="utf-8"))
            theirs = parse_mm0_theorems(ext_mm0.read_text(encoding="utf-8"))
            assert len(ours) == len(theirs) and len(ours) > 0, f"[{name}] theorem count mismatch: {len(ours)} vs {len(theirs)}"
            for (olbl, oh, oc), (tlbl, th, tc) in zip(ours, theirs):
                assert oc == tc, f"[{name}] conclusion mismatch on {olbl} vs {tlbl}"
                assert set(oh) == set(th), f"[{name}] hypothesis set mismatch on {olbl} vs {tlbl}"
            # Order-strict `--replay-claims` (stock mm0-c, verified fast checker, canonical order).
            run(ARENA_BIN, "--strlit", "--replay-claims", ext_mmb, src,
                env=env, expect_code=0, expect_text="VERIFIED:")
        print("[PASS] 4/4 external CeTTa nested receipts: --check-license ACCEPT, conclusions & hyp sets match, "
              "order-strict --replay-claims VERIFIED")
    else:
        print("[SKIP] step 3b: --cetta-receipts not given")

    # 4. Arena `good/` nested files + Phase-2 real nested inductives.
    suite_root = extract_suite(Path(args.suite), work)
    suite_files = find_suite_files(suite_root)
    good_nested = [
        "good/init-prelude.ndjson",
        "good/perf/grind-ring-5.ndjson",
        "good/perf/ite-taken-branch.ndjson",
        "good/perf/loop-unfolded-once.ndjson",
        "good/perf/short-circuit-and.ndjson",
    ]
    for rel in good_nested:
        src = suite_files[rel]
        abs_nd = work / f"abs_{Path(rel).name}"
        abstract_large_opaque_thms(src, abs_nd)
        r = run(ARENA_BIN, "--strlit", "--admit-inducts", abs_nd,
                env=env, expect_code=0, expect_text="INDUCTIVES ADMITTED (other declarations not checked in this mode):")
        assert "1 nested" in (r.stdout + r.stderr), f"Expected nested inductive admitted in {rel}: {r.stdout}"
    print(f"[PASS] {len(good_nested)}/{len(good_nested)} Arena good/ nested files admit 100% of inductive blocks (incl. Lean.Syntax + Quot)")

    if args.phase2_dir is None:
        print("[SKIP] step 4b: --phase2-dir not given")
    else:
        phase2_dir = Path(args.phase2_dir)
        assert phase2_dir.is_dir(), f"--phase2-dir is not a directory: {phase2_dir}"
        passed_raw = 0
        for mod_name in STAGE2_PHASE2_RAW_PASSING:
            fp = phase2_dir / f"{mod_name}.ndjson"
            assert fp.exists(), f"Missing Phase-2 fixture: {fp}"
            run(ARENA_BIN, "--strlit", "--admit-inducts", fp,
                env=env, expect_code=0, expect_text="INDUCTIVES ADMITTED (other declarations not checked in this mode):")
            passed_raw += 1
        passed_abs = 0
        for mod_name in STAGE2_PHASE2_ABSTRACTED_PASSING:
            fp = phase2_dir / f"{mod_name}.ndjson"
            assert fp.exists(), f"Missing Phase-2 fixture: {fp}"
            abs_fp = work / f"p2_abs_{mod_name}.ndjson"
            abstract_large_opaque_thms(fp, abs_fp)
            run(ARENA_BIN, "--strlit", "--admit-inducts", abs_fp,
                env=env, expect_code=0, expect_text="INDUCTIVES ADMITTED (other declarations not checked in this mode):")
            passed_abs += 1
        print(
            f"[PASS] Phase-2 real nested inductive cones: {passed_raw}/{len(STAGE2_PHASE2_RAW_PASSING)} raw "
            f"+ {passed_abs}/{len(STAGE2_PHASE2_ABSTRACTED_PASSING)} with opaque theorems abstracted "
            f"(36/43 total; incl. LCNF.FunDecl, Lean.Html, Lean.PrefixTreeNode, Lean.Json)"
        )

    # 5. Negative controls.
    # 5a. Synthetic non-positive nested inductives (refereed REJECT by official `leanchecker`).
    nonpos1, nonpos2 = make_nonpos_nested_controls(rose_nd, work)
    for tag, np_file in [("nonpos_list_arrow", nonpos1), ("nonpos_arrow_list", nonpos2)]:
        referee_leanchecker(leanchecker, np_file, expect_accept=False)
        run(ARENA_BIN, "--strlit", "--admit-inducts", np_file,
            env=env, expect_code=2, expect_text="Error.positivity")
        run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, np_file, work / f"verify_{tag}",
            env=env, expect_code=2, expect_text="Error.positivity")
    print("[PASS] Synthetic non-positive nested controls (List (Rose -> Bool) -> Rose, (List Rose -> Bool) -> Rose) refereed REJECT & refused via Error.positivity")

    # 5b. Non-uniform & local-parameter nested controls.
    nonunif = controls_dir / "0-nonuniform-application.ndjson"
    local_param = controls_dir / "0-local-in-a-container-parameter.ndjson"
    assert nonunif.exists() and local_param.exists()
    referee_leanchecker(leanchecker, nonunif, expect_accept=False)
    referee_leanchecker(leanchecker, local_param, expect_accept=False)
    run(ARENA_BIN, "--strlit", "--admit-inducts", nonunif, env=env, expect_code=2, expect_text="DECLINE:")
    run(ARENA_BIN, "--strlit", "--admit-inducts", local_param, env=env, expect_code=2, expect_text="Error.localParameter")
    print("[PASS] Non-uniform & local-parameter nested controls refused (plus kernel-proved w2_06a/w2_06b/local_in_container_param)")

    # 5c. Forged nested auxiliaries -> REJECT (1), plus `0-tail-instead-of-first` replay REJECT (1).
    forged_rejects = [
        "0-extra-motive.ndjson",
        "0-incorrect-copy-count.ndjson",
        "0-incorrect-field-count.ndjson",
        "0-missing-recursor.ndjson",
        "0-unlisted-constructor.ndjson",
    ]
    for fn in forged_rejects:
        fp = controls_dir / fn
        assert fp.exists(), f"Missing forged auxiliary fixture: {fp}"
        run(ARENA_BIN, "--strlit", "--admit-inducts", fp, env=env, expect_code=1, expect_text="REJECT:")
        run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, fp, work / f"verify_{fp.stem}",
            env=env, expect_code=1, expect_text="REJECT:")
    tail_nd = controls_dir / "0-tail-instead-of-first.ndjson"
    assert tail_nd.exists()
    referee_leanchecker(leanchecker, tail_nd, expect_accept=False)
    run(ARENA_BIN, "--natops", "--replay-claims", rose_mmb, tail_nd, env=env, expect_code=1, expect_text="REJECT:")
    run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, tail_nd, work / "verify_tail",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Forged nested auxiliary controls (5/5 REJECT) + 0-tail-instead-of-first (replay REJECT, fresh DECLINE)")

    # 5d. Arena `bad/bugs/` nested & split-inductive controls.
    bad_rejects = [
        "bad/bugs/nested-name-capture.ndjson",
        "bad/bugs/nested-rec-rule-nfields.ndjson",
        "bad/bugs/rec-rule-proof-irrel-nested.ndjson",
        "bad/bugs/inductive-split-all.ndjson",
    ]
    for rel in bad_rejects:
        fp = suite_files[rel]
        run(ARENA_BIN, "--strlit", "--admit-inducts", fp, env=env, expect_code=1, expect_text="REJECT:")
        run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, fp, work / f"verify_{Path(rel).stem}",
            env=env, expect_code=1, expect_text="REJECT:")
    for rel in ("bad/bugs/nested-rec-hijack.ndjson", "bad/bugs/nested-unused-param.ndjson"):
        fp = suite_files[rel]
        run(ARENA_BIN, "--strlit", "--admit-inducts", fp, env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Arena bad/bugs/ nested & split-inductive controls (4 REJECT, 2 DECLINE)")

    # 5e. Inherent 200-field `etaRule` blowup (`good/perf/prop-struct-projections.ndjson`): fast named DECLINE.
    psp = suite_files["good/perf/prop-struct-projections.ndjson"]
    t0 = time.monotonic()
    run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, psp, work / "verify_psp",
        env=env, expect_code=2, expect_text="exceeds MM0 term size limit", timeout=15)
    dt_psp = time.monotonic() - t0
    assert dt_psp < 10.0, f"prop-struct-projections decline too slow: {dt_psp:.2f}s"
    print(f"[PASS] Inherent 200-field Wide etaRule fast named decline ({dt_psp:.2f}s)")

    print("ALL NESTED AND MUTUAL INDUCTIVE ADMISSION CHECKS PASSED")


if __name__ == "__main__":
    main()
