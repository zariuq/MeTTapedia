#!/usr/bin/env python3
"""Package 2c Item 7 verification gate: additive `proj.mm0` projection extension,
Option 6A `neverZero` (`ProjGuardPolicy.strictNeverZero`), literal constructor telescope
walks (`walkParams`, `walkFields`, `walkFieldsG` with `fstepFree`/`fstepProp`, `walkArgs`;
each step a product up to alpha-equivalence), `projBeta`, `structEta`, world-fact
licensing, and trust theorem.

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `LeanLogic.module`,
     hand-written `proj.mm0`, and byte-for-byte parity between `mm0-rs join proj.mm0`
     and `ProjSpecTables.leanProjBytes`.
  2. All 8 good Arena `proj` tutorials ACCEPT end-to-end:
       083_And.right, 084_Prod.snd, 085_PProd.snd, 086_PSigma.snd,
       089_projProp1, 091_projProp3, 098_projRed, 112_structEta
     across `arenaMM0 --verify-mmb`, independent `scripts/arena_statements.lean`,
     stock `mm0-c` (`0d414c0`), `--check-license`, `--replay-claims`, and
     deterministic `--prove-mmb` byte parity.
  3. Untouched `alpha.mm0` boundary: `arenaMM0 --verify-mmb alpha_base.mmb` on
     `083_And.right` cleanly DECLINES (exit 2).
  4. All 8 bad Arena `proj` tutorials MUST NOT ACCEPT (0/8 accepted, 0 PRODUCER-ERROR),
     with `094_projProp6` verified as headline must-not-accept control:
       087_projOutOfRange, 088_projNotStruct, 090_projProp2, 092_projProp4,
       093_projProp5, 094_projProp6, 096_projIndexData, 097_projIndexData2.
  5. Mandatory negative controls:
       N1. Forged `fstepFree` DV violation (`x` free in body `b`) refused by stock `mm0-rs`
           (exactly the `(x, b)` pair), with its positive `fstepProp` twin (the same step
           with the domain a proposition) accepted by stock `mm0-rs` and `mm0-c`.
       N2. Forged `structInfo` world hypothesis on a genuine `proj` export (accepted by
           stock `mm0-c` relative to forged `.mm0` spec) refused by stock `mm0-c` against
           independent spec AND refused (exit 1) by `--check-license` and `--replay-claims`.
       N3. Forged `structEtaInfo` world hypothesis claiming indexed `Eq` (`nI=1`) is
           eta-eligible on a genuine `proj` export (accepted by stock `mm0-c` relative to
           forged `.mm0` spec) refused by stock `mm0-c` against independent spec AND
           refused (exit 1) by `--check-license` and `--replay-claims`.
       N4. Altered conclusion in independent `.mm0` spec refused by stock `mm0-c`, and
           mismatched NDJSON refused (exit 1) by `--check-license` and `--replay-claims`,
           on both `086_PSigma.snd` and `112_structEta`.
       N5. End-to-end alpha-renaming: `projUnderLam : forall (a : Prop), a :=
           fun a => (hAA a).1` with `hAA : forall (a : Prop), And a a`, whose public
           statement uses the same variable
           for the lambda binder (hence the projection's parameters) and the first binder
           of `And.intro`'s telescope, ACCEPTED across `--verify-mmb`, independent
           statements, stock `mm0-c`, `--check-license` and `--replay-claims`.
       N6. Literal walk steps (`walkParamsCons`, `walkArgsCons`) whose telescope binder
           occurs free in the substituted argument: with the binder renamed apart
           (`alphaPiRename`) ACCEPTED by stock `mm0-rs` and `mm0-c`; the same proof
           without the renaming (`alphaRefl`, a DV violation) REFUSED by stock `mm0-rs`.
  6. Formal `#print axioms` audit across `ProjSpecTables`, `LeanProjAxiomSoundness`,
     `ProjStatement`, and `LeanProjConservativity`: strictly standard Lean axioms
     (`propext`, `Classical.choice`, `Quot.sound`), zero `sorryAx`.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --workdir    Work directory; default: a fresh temporary directory, removed afterwards.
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

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
# `ARENA_BIN` overrides the binary (default: Lake's build).
ARENA_BIN = Path(os.environ.get("ARENA_BIN", str(LEAN / ".lake/build/bin/arenaMM0")))
GSLT_MODULE = REPO / "metta/gslt/module/LeanLogic.module"

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "LeanLogic.module": (GSLT_MODULE, "02deb21b44b9e2288e95a8f2d7b3dfbf7ac91f83f6edf2470ec8dc6dd1999acc"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
}
PINNED_JOINED_PROJ_SHA = "2ae173832c8de94f8eeae21a812c73021ee1177b11dd51ff5b9b2b139ea4470f"

GOOD_PROJ_8 = [
    "083_And.right",
    "084_Prod.snd",
    "085_PProd.snd",
    "086_PSigma.snd",
    "089_projProp1",
    "091_projProp3",
    "098_projRed",
    "112_structEta",
]

BAD_PROJ_8 = [
    "087_projOutOfRange",
    "088_projNotStruct",
    "090_projProp2",
    "092_projProp4",
    "093_projProp5",
    "094_projProp6",
    "096_projIndexData",
    "097_projIndexData2",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

STRUCT_CONTROLS = "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.StructInfoControls."

AUDIT_THEOREMS = [
    "Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables.leanProjTheory_verified",
    "Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables.leanProjTheory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables.leanProjTheory_extends_leanAlpha",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness.all_axioms_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness.worldHyp_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness.g_leanProj_holds_semJudgment",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.extractStructInfos_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.checkProjDeclWorldFacts_licensed",
    STRUCT_CONTROLS + "literal_structInfo_licensed",
    STRUCT_CONTROLS + "defHeaded_former_structInfo_refused",
    STRUCT_CONTROLS + "defHeaded_ctor_structInfo_refused",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity.g_leanProj_eq_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity.mm0_proj_derivesAlpha_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity.mm0_proj_derives_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity.mm0_proj_checks_judgmentApart_sound",
    "Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity.shipped_mmb_replay_proj_trust_theorem",
]

META_OBJ = {
    "meta": {
        "exporter": {"name": "lean4export", "version": "3.1.0"},
        "format": {"version": "3.1.0"},
        "lean": {"githash": "611c117bfaf7b7ae1cfcf246ce6fba3079c26df9", "version": "4.27.0-rc1"},
    }
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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


def find_stock_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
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


def extract_suite(suite_path: Path, dest: Path) -> Path:
    if suite_path.is_dir():
        return suite_path
    out = dest / "suite"
    out.mkdir(parents=True, exist_ok=True)
    with tarfile.open(suite_path, "r:*") as tf:
        tf.extractall(out, filter="data")
    return out


def find_suite_files(suite_root: Path):
    good, bad = {}, {}
    for p in sorted(suite_root.rglob("*.ndjson")):
        if "/good/" in str(p):
            good[p.stem] = p
        elif "/bad/" in str(p):
            bad[p.stem] = p
    return good, bad


def join_proj_spec(spec_text: str, joined_proj_text: str) -> str:
    return spec_text.replace('import "proj.mm0";', joined_proj_text)


def build_forged_proj_fixture(work: Path, base_ndjson: Path) -> Path:
    """Build a minimal valid `proj` NDJSON reusing the real Lean-exported `Prod`, `And`,
    and indexed `Eq` (`nI=1 -> etaEligible=false`) inductive blocks from `112_structEta.ndjson`,
    followed by:
      - axiom P : Prop
      - axiom h : And P P
      - def projP : P := h.0@And
    """
    prefix_recs = []
    max_in = max_ie = 0
    and_in = prop_ie = None
    induct_seen = 0
    for line in base_ndjson.read_text(encoding="utf-8").splitlines():
        obj = json.loads(line)
        prefix_recs.append(obj)
        if "in" in obj:
            max_in = max(max_in, obj["in"])
            if obj.get("str", {}).get("str") == "And" and obj["str"]["pre"] == 0:
                and_in = obj["in"]
        if "ie" in obj:
            max_ie = max(max_ie, obj["ie"])
            if obj.get("sort") == 0 and prop_ie is None:
                prop_ie = obj["ie"]
        if "inductive" in obj:
            induct_seen += 1
            if induct_seen == 3:
                break
    assert and_in is not None and prop_ie is not None and induct_seen == 3
    n_p = max_in + 1
    n_h = max_in + 2
    n_proj = max_in + 3
    e_and = max_ie + 1
    e_p = max_ie + 2
    e_and_p = max_ie + 3
    e_and_pp = max_ie + 4
    e_h = max_ie + 5
    e_proj = max_ie + 6
    extra = [
        {"in": n_p, "str": {"pre": 0, "str": "P"}},
        {"in": n_h, "str": {"pre": 0, "str": "h"}},
        {"in": n_proj, "str": {"pre": 0, "str": "projP"}},
        {"axiom": {"name": n_p, "levelParams": [], "type": prop_ie, "isUnsafe": False}},
        {"ie": e_and, "const": {"name": and_in, "us": []}},
        {"ie": e_p, "const": {"name": n_p, "us": []}},
        {"ie": e_and_p, "app": {"fn": e_and, "arg": e_p}},
        {"ie": e_and_pp, "app": {"fn": e_and_p, "arg": e_p}},
        {"axiom": {"name": n_h, "levelParams": [], "type": e_and_pp, "isUnsafe": False}},
        {"ie": e_h, "const": {"name": n_h, "us": []}},
        {"ie": e_proj, "proj": {"typeName": and_in, "idx": 0, "struct": e_h}},
        {"def": {"name": n_proj, "levelParams": [], "type": e_p, "value": e_proj, "hints": "abbrev", "safety": "safe", "all": [n_proj]}},
    ]
    out = work / "forged_fixture.ndjson"
    out.write_text(
        "\n".join(json.dumps(r, separators=(",", ":")) for r in (prefix_recs + extra)) + "\n",
        encoding="utf-8",
    )
    return out


def build_alpha_rename_fixture(work: Path, base_ndjson: Path) -> Path:
    """`hAA : forall (a : Prop), And a a` and `projUnderLam : forall (a : Prop), a :=
    fun a => (hAA a).1`, over the real Lean-exported `Prod`, `And` and `Eq` blocks of
    `112_structEta.ndjson`. The public statement of `projUnderLam` uses one variable for the
    lambda binder `a` (hence for the projection's parameters `a a`) and for the first binder
    of `And.intro`'s declared type, so the literal walk of that type must rename its binders
    apart from the substituted parameters."""
    prefix_recs = []
    names = {}
    max_in = max_ie = 0
    and_in = prop_ie = None
    induct_seen = 0
    for line in base_ndjson.read_text(encoding="utf-8").splitlines():
        obj = json.loads(line)
        prefix_recs.append(obj)
        if "in" in obj:
            max_in = max(max_in, obj["in"])
            if "str" in obj and obj["str"]["pre"] == 0:
                names.setdefault(obj["str"]["str"], obj["in"])
            if obj.get("str", {}).get("str") == "And" and obj["str"]["pre"] == 0:
                and_in = obj["in"]
        if "ie" in obj:
            max_ie = max(max_ie, obj["ie"])
            if obj.get("sort") == 0 and prop_ie is None:
                prop_ie = obj["ie"]
        if "inductive" in obj:
            induct_seen += 1
            if induct_seen == 3:
                break
    assert and_in is not None and prop_ie is not None and induct_seen == 3
    extra = []

    def name_of(text: str) -> int:
        nonlocal max_in
        if text not in names:
            max_in += 1
            names[text] = max_in
            extra.append({"in": max_in, "str": {"pre": 0, "str": text}})
        return names[text]

    n_h = name_of("hAA")
    n_t = name_of("projUnderLam")
    n_a = name_of("a")
    ids = iter(range(max_ie + 1, max_ie + 11))
    e_b0, e_and, e_and_a, e_and_aa, e_hty, e_tty, e_h, e_ha, e_proj, e_val = ids
    extra += [
        {"ie": e_b0, "bvar": 0},
        {"ie": e_and, "const": {"name": and_in, "us": []}},
        {"ie": e_and_a, "app": {"fn": e_and, "arg": e_b0}},
        {"ie": e_and_aa, "app": {"fn": e_and_a, "arg": e_b0}},
        {"ie": e_hty, "forallE": {"name": n_a, "type": prop_ie, "body": e_and_aa,
                                  "binderInfo": "default"}},
        {"axiom": {"name": n_h, "levelParams": [], "type": e_hty, "isUnsafe": False}},
        {"ie": e_tty, "forallE": {"name": n_a, "type": prop_ie, "body": e_b0,
                                  "binderInfo": "default"}},
        {"ie": e_h, "const": {"name": n_h, "us": []}},
        {"ie": e_ha, "app": {"fn": e_h, "arg": e_b0}},
        {"ie": e_proj, "proj": {"typeName": and_in, "idx": 1, "struct": e_ha}},
        {"ie": e_val, "lam": {"name": n_a, "type": prop_ie, "body": e_proj,
                              "binderInfo": "default"}},
        {"def": {"name": n_t, "levelParams": [], "type": e_tty, "value": e_val,
                 "hints": "abbrev", "safety": "safe", "all": [n_t]}},
    ]
    out = work / "alpha_rename_fixture.ndjson"
    out.write_text(
        "\n".join(json.dumps(r, separators=(",", ":")) for r in (prefix_recs + extra)) + "\n",
        encoding="utf-8",
    )
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--suite",
        type=Path,
        required=True,
        help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to",
    )
    ap.add_argument(
        "--workdir",
        type=Path,
        default=None,
        help="work directory (default: a fresh temporary directory, removed afterwards)",
    )
    args = ap.parse_args()
    work_tmp = None
    if args.workdir is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_proj_7_")
        args.workdir = Path(work_tmp.name)

    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    assert ARENA_BIN.exists(), f"Missing {ARENA_BIN}; build arenaMM0 first"

    work = args.workdir.resolve()
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)

    # 1. Pinned SHA-256 verification and byte-for-byte joined parity
    print("=== 1. Pinned SHA-256 & `leanProjBytes` byte parity ===")
    for label, (path, expected) in PINNED_SHAS.items():
        actual = sha256_file(path)
        assert actual == expected, f"SHA mismatch on {label}: got {actual}, expected {expected}"
        print(f"  PIN OK  {label:18s} {actual}")

    joined_proj = run(mm0_rs, "join", "proj.mm0", cwd=HERE).stdout
    joined_sha = hashlib.sha256(joined_proj.encode("utf-8")).hexdigest()
    assert joined_sha == PINNED_JOINED_PROJ_SHA, (
        f"mm0-rs join proj.mm0 SHA mismatch: got {joined_sha}, expected {PINNED_JOINED_PROJ_SHA}"
    )
    joined_proj_file = work / "joined_proj.mm0"
    joined_proj_file.write_text(joined_proj, encoding="utf-8")
    parity_lean = f"""
import Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
#eval do
  let rs ← IO.FS.readBinFile "{joined_proj_file}"
  let leanBs : ByteArray := ⟨leanProjBytes.toArray⟩
  if rs != leanBs then
    throw (IO.userError s!"byte mismatch: rs={{rs.size}} lean={{leanBs.size}}")
  IO.println s!"PARITY OK: {{rs.size}} bytes"
"""
    run(*lake_env_cmd(), "lean", "--stdin", cwd=LEAN, stdin=parity_lean,
        expect_text="PARITY OK: 21366 bytes")
    print(f"  JOIN OK mm0-rs join proj.mm0 == ProjSpecTables.leanProjBytes ({len(joined_proj)} bytes, {joined_sha[:12]}...)")

    # Compile base MMBs
    proj_base = work / "proj_base.mmb"
    alpha_base = work / "alpha_base.mmb"
    run(mm0_rs, "compile", str(HERE / "proj.mm0"), str(proj_base))
    run(mm0_rs, "compile", str(HERE / "alpha.mm0"), str(alpha_base))

    suite_root = extract_suite(args.suite.resolve(), work)
    good_files, bad_files = find_suite_files(suite_root)

    # 2. All 8 good proj tutorials end-to-end
    print("\n=== 2. All 8 good Arena `proj` tutorials end-to-end ===")
    env_with_stock = None
    for name in GOOD_PROJ_8:
        p = good_files[name]
        vdir = work / "verify_good" / name
        r_ver = run(ARENA_BIN, "--verify-mmb", proj_base, p, vdir, expect_code=0, expect_text="ACCEPT:")
        mmb_path = vdir / "out.mmb"

        # Independent statement generator + stock mm0-c
        ind_mm0 = work / "ind_spec" / f"{name}.mm0"
        ind_mm0.parent.mkdir(parents=True, exist_ok=True)
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
            "--proj", "--import", "proj.mm0", "--mmb", mmb_path, p, ind_mm0,
            cwd=LEAN, expect_code=0, expect_text="ACCEPT:",
        )
        full_ind_spec = join_proj_spec(ind_mm0.read_text(encoding="utf-8"), joined_proj)
        run(mm0_c, mmb_path, stdin=full_ind_spec, expect_code=0)

        # License check & replay claims
        run(ARENA_BIN, "--check-license", mmb_path, p, expect_code=0, expect_text="ACCEPT: LICENSE OK")
        run(ARENA_BIN, "--replay-claims", mmb_path, p, expect_code=0, expect_text="VERIFIED:")

        # Deterministic --prove-mmb byte parity
        det1 = work / "det" / f"{name}_1.mmb"
        det2 = work / "det" / f"{name}_2.mmb"
        det1.parent.mkdir(parents=True, exist_ok=True)
        run(ARENA_BIN, "--prove-mmb", proj_base, p, det1, expect_code=0, expect_text="EMITTED:")
        run(ARENA_BIN, "--prove-mmb", proj_base, p, det2, expect_code=0, expect_text="EMITTED:")
        assert det1.read_bytes() == det2.read_bytes() == mmb_path.read_bytes(), f"Non-deterministic MMB on {name}"

        bin_lines = [ln for ln in r_ver.stdout.splitlines() if ln.startswith("BINARY\t")]
        print(f"  GOOD PASS  {name:18s} ({mmb_path.stat().st_size} bytes, {len(bin_lines)} thms, deterministic)")

    # 3. Untouched alpha.mm0 boundary
    print("\n=== 3. Untouched `alpha.mm0` boundary check ===")
    run(ARENA_BIN, "--verify-mmb", alpha_base, good_files["083_And.right"], work / "alpha_decline",
        expect_code=2, expect_text="DECLINE:")
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        good_files["083_And.right"], work / "alpha_decline.mm0",
        cwd=LEAN, expect_code=2, expect_text="DECLINE:",
    )
    print("  ALPHA BOUNDARY OK  083_And.right cleanly DECLINES (exit 2) under alpha_base.mmb and default arena_statements.lean")

    # 4. All 8 bad proj tutorials (headline: 094_projProp6)
    print("\n=== 4. All 8 bad Arena `proj` tutorials (headline: 094_projProp6) ===")
    for name in BAD_PROJ_8:
        p = bad_files[name]
        vdir = work / "verify_bad" / name
        r_bad = run(ARENA_BIN, "--verify-mmb", proj_base, p, vdir, expect_code=2, expect_text="DECLINE:")
        msg = (r_bad.stdout + r_bad.stderr).strip().splitlines()[-1]
        if name == "094_projProp6":
            assert "depends on non-Prop field" in msg, f"Unexpected 094_projProp6 diagnostic: {msg}"
        print(f"  BAD  PASS  {name:20s} rc=2  {msg}")

    # 5. Negative controls N1–N4
    print("\n=== 5. Mandatory controls (N1–N6) ===")

    # N1: Forged fstepFree DV violation (x occurs in body b), and its fstepProp twin.
    # The step renames the product's binder apart (`alphaPiRename`), so the only DV pair
    # at issue is `(x, b)`: `fstepFree` requires the body not to depend on the field.
    n1_dir = work / "ctrl_n1"
    n1_dir.mkdir(parents=True)
    for fn in ("core.mm0", "alpha.mm0", "proj.mm0"):
        shutil.copy2(HERE / fn, n1_dir / fn)
    n1_mm1 = n1_dir / "bad_fstepfree.mm1"
    n1_mm1.write_text(
        'import "proj.mm0";\n'
        'theorem forged_fstepFree_dv (E: world) {x0 x1: expr}:\n'
        '  $ fstep E zero empty (pi x0 (univ base) x0) (pi x1 (univ base) x1) $ =\n'
        '\'(fstepFree (alphaPiRename (substVar)));\n',
        encoding="utf-8",
    )
    r_n1 = run(mm0_rs, "compile", n1_mm1, n1_dir / "bad.mmb", expect_code="nonzero")
    n1_out = r_n1.stdout + r_n1.stderr
    assert "disjoint variable violation at fstepFree" in n1_out, n1_out
    assert "(x, b) -> (x1, x1)" in n1_out and "(x, r)" not in n1_out, n1_out
    n1_ok_mm1 = n1_dir / "ok_fstepprop.mm1"
    n1_ok_mm1.write_text(
        'import "proj.mm0";\n'
        'pub theorem fstepProp_twin (E: world) {x0 x1: expr}\n'
        '  (h1: $ eq E zero empty (univ base) (univ base) (univ base) $):\n'
        '  $ fstep E zero empty (pi x0 (univ base) x0) (pi x1 (univ base) x1) $ =\n'
        '\'(fstepProp (alphaPiRename (substVar)) h1);\n',
        encoding="utf-8",
    )
    run(mm0_rs, "compile", n1_ok_mm1, n1_dir / "ok.mmb", expect_code=0)
    n1_ok_spec = (
        'import "proj.mm0";\n'
        'theorem fstepProp_twin (E: world) {x0 x1: expr}:\n'
        '  $ eq E zero empty (univ base) (univ base) (univ base) $ >\n'
        '  $ fstep E zero empty (pi x0 (univ base) x0) (pi x1 (univ base) x1) $;\n'
    )
    run(mm0_c, n1_dir / "ok.mmb", stdin=join_proj_spec(n1_ok_spec, joined_proj), expect_code=0)
    print("  N1 PASS  Forged `fstepFree` DV violation (x, b) refused by stock mm0-rs; "
          "`fstepProp` twin accepted by stock mm0-rs + mm0-c")

    # Build genuine `proj` fixture for N2 (forged structInfo) and N3 (forged structEtaInfo)
    fixture_ndjson = build_forged_proj_fixture(work, good_files["112_structEta"])
    fix_vdir = work / "ctrl_fixture_clean"
    run(ARENA_BIN, "--verify-mmb", proj_base, fixture_ndjson, fix_vdir, expect_code=0, expect_text="ACCEPT:")
    fix_ind_mm0 = work / "ctrl_fixture_ind.mm0"
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--proj", "--import", "proj.mm0", "--mmb", fix_vdir / "out.mmb", fixture_ndjson, fix_ind_mm0,
        cwd=LEAN, expect_code=0, expect_text="ACCEPT:",
    )
    fix_ind_spec = join_proj_spec(fix_ind_mm0.read_text(encoding="utf-8"), joined_proj)
    run(mm0_c, fix_vdir / "out.mmb", stdin=fix_ind_spec, expect_code=0)

    # Extract exact clean statement header of `P`, `h`, and `projP` from `fix_ind_mm0`,
    # and build MM1 files injecting forged `structInfo` (N2) and forged `structEtaInfo` (N3).
    # Note: we write the exact clean proof of `P`, `h`, and `projP` (all tiny, <= 12 steps!)
    # and inject the forged hypothesis onto `P` (theorem #0).
    clean_blocks = fix_ind_mm0.read_text(encoding="utf-8")
    # Pull exact `has` and `structInfo` terms from the independently generated statement file
    m_p_decl = re.search(r"theorem _dP \(E: world\):\n  (\$ [^\n]+ \$);", clean_blocks)
    m_h_decl = re.search(r"theorem _dh \(E: world\)(?: \{[^}]+\})?:\n(.*?)\n  (\$ [^\n]+ \$);", clean_blocks, re.S)
    m_proj_decl = re.search(r"theorem _dprojP \(E: world\)(?: \{[^}]+\})?:\n(.*?)\n  (\$ [^\n]+ \$);", clean_blocks, re.S)
    assert m_p_decl and m_h_decl and m_proj_decl, f"Failed to parse fixture statements:\n{clean_blocks}"

    # Extract encoded names for Eq and Eq.refl and And from fixture statements / known encoding
    def enc_bits(n: int) -> str:
        s = "endBits"
        bits = []
        while n > 0:
            bits.append(n & 1)
            n >>= 1
        for b in reversed(bits):
            s = f"({'bitOne' if b else 'bitZero'} {s})"
        return s

    def enc_word_str(text: str) -> str:
        bs = text.encode("utf-8")
        val = 1
        for b in bs:
            val = (val << 8) | b
        return enc_bits(val)

    def enc_name(parts: list) -> str:
        cur = "anon"
        for part in parts:
            cur = f"(strName {cur} {enc_word_str(part)})"
        return cur

    # Exact tiny proof of `P`, `h`, `projP` in MM1 with an optional forged hypothesis injected into `P`:
    p_hyps_and_concl = m_p_decl.group(1)
    h_hyps_lines = [ln.strip() for ln in m_h_decl.group(1).splitlines() if ln.strip()]
    h_concl = m_h_decl.group(2)
    proj_hyps_lines = [ln.strip() for ln in m_proj_decl.group(1).splitlines() if ln.strip()]
    proj_concl = m_proj_decl.group(2)
    # Extract `projP` binders (e.g. `{x0 x1 x2 x3: expr}`)
    m_proj_bind = re.search(r"theorem _dprojP \(E: world\)( \{[^}]+\})?:", clean_blocks)
    proj_bind = m_proj_bind.group(1) or ""
    m_h_bind = re.search(r"theorem _dh \(E: world\)( \{[^}]+\})?:", clean_blocks)
    h_bind = m_h_bind.group(1) or ""

    # Identify exact hypothesis indices for `h` and `projP`
    proj_and_idx = None
    proj_p_idx = None
    proj_h_idx = None
    proj_si_idx = None
    name_and = enc_name(["And"])
    name_p = enc_name(["P"])
    name_h = enc_name(["h"])
    for idx, ln in enumerate(proj_hyps_lines, 1):
        if f"(has E {name_and} " in ln:
            proj_and_idx = f"h{idx}"
        elif f"(has E {name_p} " in ln:
            proj_p_idx = f"h{idx}"
        elif f"(has E {name_h} " in ln:
            proj_h_idx = f"h{idx}"
        elif f"(structInfo E {name_and} " in ln:
            proj_si_idx = f"h{idx}"
    assert all([proj_and_idx, proj_p_idx, proj_h_idx, proj_si_idx]), proj_hyps_lines

    def run_forged_hyp_control(tag: str, forged_hyp: str):
        cdir = work / f"ctrl_{tag}"
        cdir.mkdir(parents=True)
        for fn in ("core.mm0", "alpha.mm0", "proj.mm0"):
            shutil.copy2(HERE / fn, cdir / fn)
        h_and_i = next(f"h{i}" for i, ln in enumerate(h_hyps_lines, 1) if f"(has E {name_and} " in ln)
        h_p_i = next(f"h{i}" for i, ln in enumerate(h_hyps_lines, 1) if f"(has E {name_p} " in ln)
        mm0_body = (
            'import "proj.mm0";\n'
            f'theorem _dP (E: world):\n'
            f'  {forged_hyp} >\n'
            f'  {p_hyps_and_concl};\n\n'
            f'theorem _dh (E: world){h_bind}:\n'
            + "".join(f"  {ln}\n" for ln in h_hyps_lines)
            + f'  {h_concl};\n\n'
            f'theorem _dprojP (E: world){proj_bind}:\n'
            + "".join(f"  {ln}\n" for ln in proj_hyps_lines)
            + f'  {proj_concl};\n'
        )
        # Format hypotheses in MM1 `(h1: $ ... $)` form so proof terms reference them by name
        def fmt_mm1_hyps(lines):
            out_h = []
            for idx, ln in enumerate(lines, 1):
                body = ln[:-1].strip() if ln.endswith(">") else ln.strip()
                out_h.append(f"  (h{idx}: {body})")
            return "\n".join(out_h)

        # Build pure MM1 proof terms for `P`, `h`, `projP` with forged hypothesis injected on `P`.
        def mk_const_and(hyp_var):
            return (
                f"(constEq {hyp_var} (levelsNil) "
                f"(instPi (instSort (instBase)) (instPi (instSort (instBase)) (instSort (instBase)))))"
            )

        def mk_const_p(hyp_var):
            return f"(constEq {hyp_var} (levelsNil) (instSort (instBase)))"

        eq_p_h = mk_const_p(h_p_i)
        eq_and_h = mk_const_and(h_and_i)
        proof_h = f"(appEq (appEq {eq_and_h} {eq_p_h} (substFresh)) {eq_p_h} (substFresh))"

        eq_p = mk_const_p(proj_p_idx)
        eq_and = mk_const_and(proj_and_idx)
        eq_and_p = f"(appEq {eq_and} {eq_p} (substFresh))"
        eq_and_pp = f"(appEq {eq_and_p} {eq_p} (substFresh))"
        eq_h = (
            f"(constEq {proj_h_idx} (levelsNil) "
            "(instApp (instApp (instConst (instNil)) (instConst (instNil))) (instConst (instNil))))"
        )
        inst_ctor = (
            "(instPi (instSort (instBase)) "
            "(instPi (instSort (instBase)) "
            "(instPi (instVar) (instPi (instVar) "
            "(instApp (instApp (instConst (instNil)) (instVar)) (instVar))))))"
        )
        # Literal walk of `And.intro`'s declared type over the parameters `P P`: each step
        # renames the product's binder to a fresh dummy (`alphaPiRename`), as an MM0 theorem
        # application requires its bound variable to occur in no argument that does not
        # depend on it (the product itself included); the final step likewise.
        walk_a1 = (
            "(! alphaPiRename _ d0 _ _ _ (substPi (substFresh) (substPi (substVar) "
            "(substPi (substFresh) (substApp (substApp (substFresh) (substVar)) (substFresh))))))"
        )
        sub1 = (
            "(substPi (substFresh) "
            "(substPi (substVar) "
            "(substPi (substFresh) "
            "(substApp (substApp (substFresh) (substVar)) (substFresh)))))"
        )
        walk_a2 = (
            "(! alphaPiRename _ d1 _ _ _ (substPi (substFresh) (substPi (substVar) "
            "(substApp (substFresh) (substVar)))))"
        )
        sub2 = (
            "(substPi (substFresh) "
            "(substPi (substVar) "
            "(substApp (substFresh) (substVar))))"
        )
        final_alpha = "(! alphaPiRename _ d2 _ _ _ (substFresh))"
        proof_proj = (
            f"(projEqProp {proj_si_idx} (belowZero) (levelsNil) {inst_ctor} (instBase) "
            "(appCons (appCons (appNil))) (appNil) "
            f"{eq_and_pp} {eq_h} "
            f"(walkParamsCons {walk_a1} {sub1} (walkParamsCons {walk_a2} {sub2} (walkParamsNil))) "
            f"(walkFieldsGNil) {final_alpha} {eq_p} (levelZero))"
        )

        # Inject 3 private dummy binders .d0..d2 onto `projP`
        proj_bind_with_dummies = proj_bind.replace(": expr}", " .d0 .d1 .d2: expr}")
        mm1_pure = (
            'import "proj.mm0";\n'
            f'pub theorem _dP (E: world)\n'
            f'  (h1: {forged_hyp}):\n'
            f'  {p_hyps_and_concl} =\n'
            "'(sortEq (levelZero));\n\n"
            f'pub theorem _dh (E: world){h_bind}\n'
            + fmt_mm1_hyps(h_hyps_lines) + ":\n"
            + f'  {h_concl} =\n'
            f"'{proof_h};\n\n"
            f'pub theorem _dprojP (E: world){proj_bind_with_dummies}\n'
            + fmt_mm1_hyps(proj_hyps_lines) + ":\n"
            + f'  {proj_concl} =\n'
            f"'{proof_proj};\n"
        )
        forged_mm1 = cdir / f"forged_{tag}.mm1"
        forged_mmb = cdir / f"forged_{tag}.mmb"
        forged_mm1.write_text(mm1_pure, encoding="utf-8")
        run(mm0_rs, "compile", forged_mm1, forged_mmb, expect_code=0)

        # Stock mm0-c MUST accept relative to the forged spec...
        forged_full_spec = join_proj_spec(mm0_body, joined_proj)
        run(mm0_c, forged_mmb, stdin=forged_full_spec, expect_code=0)
        # ...and MUST refuse against the independent NDJSON spec!
        run(mm0_c, forged_mmb, stdin=fix_ind_spec, expect_code="nonzero")
        # Both --check-license and --replay-claims MUST REFUSE with exit 1!
        run(ARENA_BIN, "--check-license", forged_mmb, fixture_ndjson,
            expect_code=1, expect_text="unlicensed world hypothesis")
        run(ARENA_BIN, "--replay-claims", forged_mmb, fixture_ndjson,
            expect_code=1, expect_text="unlicensed world hypothesis")

    # N2: Forged structInfo
    bogus_nm = enc_name(["BogusStruct"])
    run_forged_hyp_control(
        "n2_structInfo",
        f"$ structInfo E {bogus_nm} {bogus_nm} zero zero zero zero (univ base) base $",
    )
    print("  N2 PASS  Forged `structInfo` world hypothesis accepted relative to forged spec, refused by independent mm0-c + --check-license (1) + --replay-claims (1)")

    # N3: Forged structEtaInfo on indexed Eq (nI=1 -> etaEligible=false)
    name_eq = enc_name(["Eq"])
    name_eq_refl = enc_name(["Eq", "refl"])
    run_forged_hyp_control(
        "n3_structEtaInfo",
        f"$ structEtaInfo E {name_eq} {name_eq_refl} (next zero) (next (next zero)) zero $",
    )
    print("  N3 PASS  Forged `structEtaInfo` (on indexed `Eq`) accepted relative to forged spec, refused by independent mm0-c + --check-license (1) + --replay-claims (1)")

    # N4: Altered conclusion & mismatched NDJSON on 086_PSigma.snd and 112_structEta
    for good_nm, other_nm in [("086_PSigma.snd", "084_Prod.snd"), ("112_structEta", "098_projRed")]:
        mmb_p = work / "verify_good" / good_nm / "out.mmb"
        spec_p = work / "ind_spec" / f"{good_nm}.mm0"
        spec_orig = spec_p.read_text(encoding="utf-8")
        # Flip the last `empty` in the last theorem's conclusion to `(univ base)`? Better: flip `base` -> `(succ base)` in conclusion
        idx = spec_orig.rfind("(proj ")
        assert idx != -1
        # Flip projection index `zero` <-> `(next zero)` inside the last conclusion
        tail = spec_orig[idx:]
        if "(next zero)" in tail:
            mut_tail = tail.replace("(next zero)", "zero", 1)
        else:
            mut_tail = tail.replace("zero", "(next zero)", 1)
        mut_spec = join_proj_spec(spec_orig[:idx] + mut_tail, joined_proj)
        run(mm0_c, mmb_p, stdin=mut_spec, expect_code="nonzero")
        run(ARENA_BIN, "--check-license", mmb_p, good_files[other_nm], expect_code=1)
        run(ARENA_BIN, "--replay-claims", mmb_p, good_files[other_nm], expect_code=1)
        print(f"  N4 PASS  {good_nm}: altered conclusion refused by mm0-c; mismatched {other_nm} refused (exit 1)")

    # N5: End-to-end alpha-renaming: the projection's parameters are the lambda's variable,
    # which the public statement names exactly as the first binder of `And.intro`'s type.
    ar_ndjson = build_alpha_rename_fixture(work, good_files["112_structEta"])
    ar_vdir = work / "ctrl_n5_verify"
    run(ARENA_BIN, "--verify-mmb", proj_base, ar_ndjson, ar_vdir,
        expect_code=0, expect_text="ACCEPT:")
    ar_mmb = ar_vdir / "out.mmb"
    ar_ind = work / "ctrl_n5_ind.mm0"
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--proj", "--import", "proj.mm0", "--mmb", ar_mmb, ar_ndjson, ar_ind,
        cwd=LEAN, expect_code=0, expect_text="ACCEPT:",
    )
    ar_txt = ar_ind.read_text(encoding="utf-8")
    m_ar = re.search(
        r"theorem _dprojUnderLam \(E: world\)(?: \{[^}]+\})?:\n(.*?)\n  (\$ [^\n]+ \$);", ar_txt, re.S
    )
    assert m_ar, ar_txt
    name_and_intro = enc_name(["And", "intro"])
    si_head = f"(structInfo E {name_and} {name_and_intro} "
    ar_si = [ln for ln in m_ar.group(1).splitlines() if si_head in ln]
    assert len(ar_si) == 1, m_ar.group(1)
    m_si_binder = re.search(r"\(pi (x\d+) \(univ base\)", ar_si[0])
    m_lam_binder = re.search(
        r"\$ \(eq E zero empty \(lam (x\d+) \(univ base\) \(proj ", m_ar.group(2)
    )
    assert m_si_binder and m_lam_binder, (ar_si[0], m_ar.group(2))
    assert m_si_binder.group(1) == m_lam_binder.group(1), (
        f"fixture does not exercise renaming: telescope binder {m_si_binder.group(1)} vs "
        f"lambda binder {m_lam_binder.group(1)}"
    )
    run(mm0_c, ar_mmb, stdin=join_proj_spec(ar_txt, joined_proj), expect_code=0)
    run(ARENA_BIN, "--check-license", ar_mmb, ar_ndjson,
        expect_code=0, expect_text="ACCEPT: LICENSE OK")
    run(ARENA_BIN, "--replay-claims", ar_mmb, ar_ndjson, expect_code=0, expect_text="VERIFIED:")
    print(f"  N5 PASS  projection under a lambda binding {m_si_binder.group(1)}, also the first "
          "binder of `And.intro`'s telescope: accepted end-to-end (verify-mmb, independent "
          "statements, mm0-c, license, replay)")

    # N6: A literal walk step whose telescope binder `x0` occurs free in the substituted
    # argument: renamed apart (`alphaPiRename`) it is accepted; the same proof without the
    # renaming (`alphaRefl`) violates the disjoint-variable conditions and is refused.
    n6_dir = work / "ctrl_n6"
    n6_dir.mkdir(parents=True)
    for fn in ("core.mm0", "alpha.mm0", "proj.mm0"):
        shutil.copy2(HERE / fn, n6_dir / fn)
    n6_stmts = {
        "walkParams_rename": (
            "$ walkParams E zero empty (next zero) (econs x0 enil) (pi x0 (univ base) x0) x0 $",
            "(walkParamsCons {alpha} (substVar) (walkParamsNil))",
        ),
        "walkArgs_rename": (
            "$ walkArgs E zero (push empty x0 (univ base)) (econs x0 enil) "
            "(pi x0 (univ base) x0) x0 $",
            "(walkArgsCons {alpha} (var (here)) (substVar) (walkArgsNil))",
        ),
    }
    renamed = "(! alphaPiRename _ d0 _ _ _ (substVar))"
    n6_ok_mm1 = 'import "proj.mm0";\n' + "".join(
        f"pub theorem {lbl} (E: world) {{x0 .d0: expr}}:\n"
        f"  {stmt} =\n'{pf.format(alpha=renamed)};\n"
        for lbl, (stmt, pf) in n6_stmts.items()
    )
    n6_spec = 'import "proj.mm0";\n' + "".join(
        f"theorem {lbl} (E: world) {{x0: expr}}:\n  {stmt};\n"
        for lbl, (stmt, _) in n6_stmts.items()
    )
    (n6_dir / "ok.mm1").write_text(n6_ok_mm1, encoding="utf-8")
    run(mm0_rs, "compile", n6_dir / "ok.mm1", n6_dir / "ok.mmb", expect_code=0)
    run(mm0_c, n6_dir / "ok.mmb", stdin=join_proj_spec(n6_spec, joined_proj), expect_code=0)
    for lbl, (stmt, pf) in n6_stmts.items():
        bad_mm1 = n6_dir / f"bad_{lbl}.mm1"
        bad_mm1.write_text(
            'import "proj.mm0";\n'
            f"pub theorem {lbl} (E: world) {{x0: expr}}:\n"
            f"  {stmt} =\n'{pf.format(alpha='(alphaRefl)')};\n",
            encoding="utf-8",
        )
        r_bad = run(mm0_rs, "compile", bad_mm1, n6_dir / f"bad_{lbl}.mmb", expect_code="nonzero")
        bad_out = r_bad.stdout + r_bad.stderr
        assert "disjoint variable violation" in bad_out, bad_out
    print("  N6 PASS  walk steps (walkParamsCons, walkArgsCons) with the binder free in the "
          "argument: renamed accepted by mm0-rs + mm0-c; unrenamed (DV violation) refused "
          "by mm0-rs")

    # 6. Formal `#print axioms` audit
    print("\n=== 6. Formal `#print axioms` audit ===")
    audit_src = (
        "import Mettapedia.Languages.MM0.LeanLogic.LeanProjConservativity\n"
        + "".join(f"#print axioms {t}\n" for t in AUDIT_THEOREMS)
    )
    r_ax = run(*lake_env_cmd(), "lean", "--stdin", cwd=LEAN, stdin=audit_src, expect_code=0)
    combined_ax = r_ax.stdout + r_ax.stderr
    for t in AUDIT_THEOREMS:
        m = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", combined_ax)
        if not m:
            if f"'{t}' does not depend on any axioms" in combined_ax:
                axs = set()
            else:
                raise SystemExit(f"Missing #print axioms output for {t}:\n{combined_ax}")
        else:
            axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms on {t}: {bad}"
        print(f"  AXIOMS OK  {t.split('.')[-1]:42s} {sorted(axs)}")

    print("\nALL ITEM 7 (`proj.mm0`) GATE CHECKS PASSED!")


if __name__ == "__main__":
    main()
