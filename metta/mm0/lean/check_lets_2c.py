#!/usr/bin/env python3
"""Package 2c Item 4 verification gate: `let` / zeta-reduction with certified obligations.

Verifies using the compiled native `arenaMM0` binary, `arena_statements.lean`,
stock `mm0-rs`, and stock `mm0-c`:
  1. All 3 good archive `let` tutorials (`033_letType`, `034_letTypeDep`, `035_letRed`):
       - `arenaMM0 --verify-mmb` exits 0;
       - `arenaMM0 --replay-claims` exits 0;
       - `arenaMM0 --check-license` exits 0;
       - stock `mm0-c` accepts `out.mmb` against `out_joined.mm0`;
       - `arena_statements.lean` matches stock `mm0-c` on `out.mmb`;
       - public theorem count equals `(#letObligations) + (#axioms) + (#defs) + 2*(#thms)`.
  2. Synthetic positive controls:
       - `let_under_simple_binder`: `fun (p : Prop) => let q : Prop := p; q`;
       - `let_under_ho_binder`: `fun (h : (p : Prop) → p → p) => let g : (p : Prop) → p → p := h; g`
         (nested `pi` binders inside the pushed scope type, exercising `ScopeRebase`);
       - `let_under_nested_binders_with_axiom`: 2-deep pushed scope + chained `let` + axiom citation;
       - `thm_with_let_in_type_and_proof`: `theorem` with `letE` in both `type` and `value`;
       - `let_ladder_sharing`: depth-6 binary diamond exercising DAG-sharing `zetaEnv`.
  3. MUST-NOT-ACCEPT control (`def badUnusedLet : Type := let x : Prop := Prop; Prop`):
       - `arenaMM0 --prove` and `arenaMM0 --verify-mmb` DECLINE (exit 2);
       - independent `arena_statements.lean` emits 2 public theorems (`__let0` + main);
       - value-only `.mmb` (proving only `Prop : Type`, valid against value-only spec) is
         REFUSED by stock `mm0-c` (non-zero, exit 255) against the real spec, and
         REFUSED (exit 1) by `--check-license` and `--replay-claims`.
  4. Ill-typed `let` under binder (`fun (p : Prop) => let x : Type := p; p`) DECLINEs (exit 2).
  5. Forged `let` claim controls (each accepted by stock `mm0-c` against its forged spec,
     REFUSED exit 1 by `--check-license` and `--replay-claims`):
       - 5a: wrong scope (`empty` instead of pushed binder scope) in `__let0`;
       - 5b: altered value/type in `__let0`;
       - 5c: unlicensed `has` hypothesis in `__let0`.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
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

GOOD_ARCHIVE_LETS = [
    ("033_letType", "good/tutorial/033_letType.ndjson"),
    ("034_letTypeDep", "good/tutorial/034_letTypeDep.ndjson"),
    ("035_letRed", "good/tutorial/035_letRed.ndjson"),
]

META_LINE = json.dumps(
    {
        "meta": {
            "exporter": {"name": "lean4export", "version": "3.1.0"},
            "format": {"version": "3.1.0"},
            "lean": {"githash": "0000000", "version": "4.36.0"},
        }
    },
    separators=(",", ":"),
)


def run(*cmd, cwd=HERE, stdin=None, expect_code=0, expect_text=None):
    from verdict_check import assert_arena_verdict
    proc = subprocess.run(cmd, cwd=cwd, input=stdin, text=True, capture_output=True)
    assert_arena_verdict(cmd, proc)
    combined = proc.stdout + proc.stderr
    if expect_code is not None:
        ok = proc.returncode in expect_code if isinstance(expect_code, tuple) else proc.returncode == expect_code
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
    wanted = {suffix: label for label, suffix in GOOD_ARCHIVE_LETS}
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


def join_spec(spec_text: str, core_text: str, alpha_text: str) -> str:
    alpha_joined = alpha_text.replace('import "core.mm0";', core_text)
    include = 'import "alpha.mm0";'
    if spec_text.count(include) != 1:
        raise ValueError("unexpected import structure in generated .mm0")
    return spec_text.replace(include, alpha_joined)


def write_ndjson(path: Path, records: list[dict]) -> Path:
    lines = [META_LINE] + [json.dumps(r, separators=(",", ":")) for r in records]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def verify_positive(
    name: str,
    ndjson_path: Path,
    expected_thms: int,
    has_axioms: bool,
    base_mmb: Path,
    work: Path,
    core_text: str,
    alpha_text: str,
    mm0_c: str,
):
    case_dir = work / f"pos_{name}"
    case_dir.mkdir(parents=True, exist_ok=True)
    out_dir = case_dir / "verify_out"
    mmb = out_dir / "out.mmb"
    spec_joined = out_dir / "out_joined.mm0"

    t0 = time.perf_counter()
    run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(ndjson_path), str(out_dir), expect_code=0)
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    # Independent replay + license check purely from binary + NDJSON
    run(str(ARENA_BIN), "--replay-claims", str(mmb), str(ndjson_path), expect_code=0, expect_text="VERIFIED")
    run(str(ARENA_BIN), "--check-license", str(mmb), str(ndjson_path), expect_code=0, expect_text="ACCEPT")

    # Stock mm0-c against joined spec
    run(mm0_c, str(mmb), stdin=spec_joined.read_text(encoding="utf-8"), expect_code=0)

    # Independent statement generator
    indep_spec = case_dir / "indep.mm0"
    stmt_cmd = ["lake", "env", "lean", "--run", "scripts/arena_statements.lean"]
    if has_axioms:
        stmt_cmd += ["--mmb", str(mmb)]
    stmt_cmd += [str(ndjson_path), str(indep_spec)]
    proc_stmt = run(*stmt_cmd, cwd=LEAN, expect_code=0, expect_text=f"wrote {expected_thms} public MM0 statements")
    indep_joined = join_spec(indep_spec.read_text(encoding="utf-8"), core_text, alpha_text)
    run(mm0_c, str(mmb), stdin=indep_joined, expect_code=0)

    n_thms = len(re.findall(r"(?m)^theorem ", indep_spec.read_text(encoding="utf-8")))
    if n_thms != expected_thms:
        raise RuntimeError(f"{name}: expected {expected_thms} theorems in indep.mm0, got {n_thms}")
    print(f"  PASS {name:38s}: thms={n_thms:2d}  mmb={mmb.stat().st_size:7d} B  time={elapsed_ms:6.1f} ms")
    return mmb, indep_spec


def build_synthetic_cases(work: Path) -> dict[str, tuple[Path, int, bool]]:
    syn = work / "synthetic"
    syn.mkdir(parents=True, exist_ok=True)
    cases: dict[str, tuple[Path, int, bool]] = {}

    # 1. let under simple binder: def idLet : (p : Prop) -> Prop := fun (p : Prop) => let q : Prop := p; q
    cases["let_under_simple_binder"] = (
        write_ndjson(
            syn / "let_under_simple_binder.ndjson",
            [
                {"in": 1, "str": {"pre": 0, "str": "idLet"}},
                {"in": 2, "str": {"pre": 0, "str": "p"}},
                {"in": 3, "str": {"pre": 0, "str": "q"}},
                {"ie": 0, "sort": 0},  # Prop
                {"ie": 1, "bvar": 0},
                {"ie": 2, "forallE": {"name": 2, "type": 0, "body": 0, "binderInfo": "default"}},  # Prop -> Prop
                {"ie": 3, "letE": {"name": 3, "type": 0, "value": 1, "body": 1, "nondep": False}},  # let q : Prop := p; q
                {"ie": 4, "lam": {"name": 2, "type": 0, "body": 3, "binderInfo": "default"}},
                {"def": {"name": 1, "levelParams": [], "type": 2, "value": 4, "hints": "opaque", "safety": "safe", "all": [1]}},
            ],
        ),
        2,
        False,
    )

    # 2. let under higher-order binder (nested pi inside pushed scope type!):
    #    def hoLet : ((p : Prop) -> p -> p) -> ((p : Prop) -> p -> p) :=
    #      fun (h : (p : Prop) -> p -> p) => let g : (p : Prop) -> p -> p := h; g
    cases["let_under_ho_binder"] = (
        write_ndjson(
            syn / "let_under_ho_binder.ndjson",
            [
                {"in": 1, "str": {"pre": 0, "str": "hoLet"}},
                {"in": 2, "str": {"pre": 0, "str": "p"}},
                {"in": 3, "str": {"pre": 0, "str": "x"}},
                {"in": 4, "str": {"pre": 0, "str": "h"}},
                {"in": 5, "str": {"pre": 0, "str": "g"}},
                {"ie": 0, "sort": 0},  # Prop
                {"ie": 1, "bvar": 0},
                {"ie": 2, "bvar": 1},
                {"ie": 3, "forallE": {"name": 3, "type": 1, "body": 2, "binderInfo": "default"}},  # p -> p
                {"ie": 4, "forallE": {"name": 2, "type": 0, "body": 3, "binderInfo": "default"}},  # T = (p : Prop) -> p -> p
                {"ie": 5, "forallE": {"name": 4, "type": 4, "body": 4, "binderInfo": "default"}},  # T -> T
                {"ie": 6, "letE": {"name": 5, "type": 4, "value": 1, "body": 1, "nondep": False}},  # let g : T := h; g
                {"ie": 7, "lam": {"name": 4, "type": 4, "body": 6, "binderInfo": "default"}},
                {"def": {"name": 1, "levelParams": [], "type": 5, "value": 7, "hints": "opaque", "safety": "safe", "all": [1]}},
            ],
        ),
        2,
        False,
    )

    # 3. 2-deep pushed scope + chained dependent let + axiom citation inside __let1:
    #    axiom P : Prop -> Prop
    #    axiom mkP : (p : Prop) -> P p
    #    def nestedLet : (a : Prop) -> (b : Prop) -> P a :=
    #      fun a b => let x : Prop := a; let y : P x := mkP x; y
    cases["let_under_nested_binders_with_axiom"] = (
        write_ndjson(
            syn / "let_under_nested_binders_with_axiom.ndjson",
            [
                {"in": 1, "str": {"pre": 0, "str": "P"}},
                {"in": 2, "str": {"pre": 0, "str": "mkP"}},
                {"in": 3, "str": {"pre": 0, "str": "nestedLet"}},
                {"in": 4, "str": {"pre": 0, "str": "a"}},
                {"in": 5, "str": {"pre": 0, "str": "b"}},
                {"in": 6, "str": {"pre": 0, "str": "x"}},
                {"in": 7, "str": {"pre": 0, "str": "y"}},
                {"ie": 0, "sort": 0},  # Prop
                {"ie": 1, "bvar": 0},
                {"ie": 2, "bvar": 1},
                {"ie": 3, "forallE": {"name": 4, "type": 0, "body": 0, "binderInfo": "default"}},  # Prop -> Prop
                {"axiom": {"name": 1, "levelParams": [], "type": 3, "isUnsafe": False}},
                {"ie": 4, "const": {"name": 1, "us": []}},  # P
                {"ie": 5, "app": {"fn": 4, "arg": 1}},  # P #0
                {"ie": 6, "forallE": {"name": 4, "type": 0, "body": 5, "binderInfo": "default"}},  # (p : Prop) -> P p
                {"axiom": {"name": 2, "levelParams": [], "type": 6, "isUnsafe": False}},
                {"ie": 7, "const": {"name": 2, "us": []}},  # mkP
                {"ie": 8, "app": {"fn": 4, "arg": 2}},  # P #1  (under a, b: #1 is a)
                {"ie": 9, "forallE": {"name": 5, "type": 0, "body": 8, "binderInfo": "default"}},  # (b : Prop) -> P a
                {"ie": 10, "forallE": {"name": 4, "type": 0, "body": 9, "binderInfo": "default"}},  # (a : Prop) -> (b : Prop) -> P a
                {"ie": 11, "app": {"fn": 7, "arg": 1}},  # mkP #0  (x is #0)
                {"ie": 12, "letE": {"name": 7, "type": 5, "value": 11, "body": 1, "nondep": False}},  # let y : P x := mkP x; y
                {"ie": 13, "letE": {"name": 6, "type": 0, "value": 2, "body": 12, "nondep": False}},  # let x : Prop := a; ...
                {"ie": 14, "lam": {"name": 5, "type": 0, "body": 13, "binderInfo": "default"}},
                {"ie": 15, "lam": {"name": 4, "type": 0, "body": 14, "binderInfo": "default"}},
                {"def": {"name": 3, "levelParams": [], "type": 10, "value": 15, "hints": "opaque", "safety": "safe", "all": [3]}},
            ],
        ),
        5,  # 2 axioms + 2 let obligations + 1 def
        True,
    )

    # 4. theorem with letE in BOTH type and proof (under 2 dependent binders):
    #    theorem letThm : (let T : Type := Prop; (p : T) -> p -> p) :=
    #      fun (p : Prop) (h : p) => let r : p := h; r
    cases["thm_with_let_in_type_and_proof"] = (
        write_ndjson(
            syn / "thm_with_let_in_type_and_proof.ndjson",
            [
                {"in": 1, "str": {"pre": 0, "str": "letThm"}},
                {"in": 2, "str": {"pre": 0, "str": "T"}},
                {"in": 3, "str": {"pre": 0, "str": "p"}},
                {"in": 4, "str": {"pre": 0, "str": "h"}},
                {"in": 5, "str": {"pre": 0, "str": "r"}},
                {"il": 1, "succ": 0},
                {"ie": 0, "sort": 0},  # Prop
                {"ie": 1, "sort": 1},  # Type
                {"ie": 2, "bvar": 0},
                {"ie": 3, "bvar": 1},
                {"ie": 4, "forallE": {"name": 4, "type": 2, "body": 3, "binderInfo": "default"}},  # (h : #0) -> #1  [i.e. p -> p]
                {"ie": 5, "forallE": {"name": 3, "type": 2, "body": 4, "binderInfo": "default"}},  # (p : T) -> p -> p  [T is #0]
                {"ie": 6, "letE": {"name": 2, "type": 1, "value": 0, "body": 5, "nondep": False}},  # let T : Type := Prop; (p : T) -> p -> p
                {"ie": 7, "letE": {"name": 5, "type": 3, "value": 2, "body": 2, "nondep": False}},  # under p (#1), h (#0): let r : p := h; r
                {"ie": 8, "lam": {"name": 4, "type": 2, "body": 7, "binderInfo": "default"}},       # fun (h : p) => ...
                {"ie": 9, "lam": {"name": 3, "type": 0, "body": 8, "binderInfo": "default"}},       # fun (p : Prop) => ...
                {"thm": {"name": 1, "levelParams": [], "type": 6, "value": 9, "all": [1]}},
            ],
        ),
        4,  # 2 let obligations + __prop + main
        False,
    )

    # 5. Depth-8 shared binary diamond let-ladder (exercises sharing-preserving zetaEnv):
    #    axiom p0 : Prop
    #    axiom op : Prop -> Prop -> Prop
    #    def ladder : Prop := let x0 := p0; let x1 := op x0 x0; ...; let x7 := op x6 x6; x7
    #    (depth 6 = 64 leaves so full MM0 text stays compact while proving O(n) zetaEnv sharing!)
    recs = [
        {"in": 1, "str": {"pre": 0, "str": "p0"}},
        {"in": 2, "str": {"pre": 0, "str": "op"}},
        {"in": 3, "str": {"pre": 0, "str": "ladder"}},
        {"in": 4, "str": {"pre": 0, "str": "x"}},
        {"ie": 0, "sort": 0},  # Prop
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"ie": 1, "forallE": {"name": 4, "type": 0, "body": 0, "binderInfo": "default"}},
        {"ie": 2, "forallE": {"name": 4, "type": 0, "body": 1, "binderInfo": "default"}},  # Prop -> Prop -> Prop
        {"axiom": {"name": 2, "levelParams": [], "type": 2, "isUnsafe": False}},
        {"ie": 3, "const": {"name": 1, "us": []}},  # p0
        {"ie": 4, "const": {"name": 2, "us": []}},  # op
        {"ie": 5, "bvar": 0},
        {"ie": 6, "app": {"fn": 4, "arg": 5}},  # op #0
        {"ie": 7, "app": {"fn": 6, "arg": 5}},  # op #0 #0
    ]
    depth = 6
    # Build bottom-up: body starts at bvar 0 (#5)
    body_id = 5
    next_ie = 8
    for step in range(depth - 1, 0, -1):
        recs.append({"ie": next_ie, "letE": {"name": 4, "type": 0, "value": 7, "body": body_id, "nondep": False}})
        body_id = next_ie
        next_ie += 1
    recs.append({"ie": next_ie, "letE": {"name": 4, "type": 0, "value": 3, "body": body_id, "nondep": False}})
    recs.append({"def": {"name": 3, "levelParams": [], "type": 0, "value": next_ie, "hints": "opaque", "safety": "safe", "all": [3]}})
    cases["let_ladder_sharing"] = (
        write_ndjson(syn / "let_ladder_sharing.ndjson", recs),
        2 + depth + 1,  # 2 axioms + 6 let obligations + 1 def
        True,
    )

    return cases


def verify_lets(suite_path: Path, work: Path):
    mm0_rs = shutil.which("mm0-rs")
    mm0_c = shutil.which("mm0-c")
    if not mm0_rs or not mm0_c:
        raise RuntimeError("stock mm0-rs and mm0-c must be on PATH")
    if not ARENA_BIN.is_file():
        raise RuntimeError(f"compiled binary {ARENA_BIN} not found; build arenaMM0 first")

    core_text = (HERE / "core.mm0").read_text(encoding="utf-8")
    alpha_text = (HERE / "alpha.mm0").read_text(encoding="utf-8")

    # Build base core+alpha MMB once in work dir
    base_dir = work / "base"
    base_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "core.mm0", base_dir / "core.mm0")
    shutil.copy2(HERE / "alpha.mm0", base_dir / "alpha.mm0")
    base_mm1 = base_dir / "base.mm1"
    base_mmb = base_dir / "base.mmb"
    base_mm1.write_text('import "alpha.mm0";\n', encoding="utf-8")
    run(mm0_rs, "compile", "-W", str(base_mm1), str(base_mmb), cwd=base_dir, expect_code=0)

    # 1. Good archive tutorials (033, 034, 035)
    print("=== 1. Good archive `let` tutorials (033, 034, 035) ===")
    archive_files = load_archive_files(suite_path, work / "archive")
    archive_expected = {
        "033_letType": (2, False),      # 1 let + 1 def
        "034_letTypeDep": (4, True),    # 2 axioms + 1 let + 1 def
        "035_letRed": (3, True),        # 1 axiom + 1 let + 1 def
    }
    for label, _ in GOOD_ARCHIVE_LETS:
        exp_n, has_ax = archive_expected[label]
        verify_positive(label, archive_files[label], exp_n, has_ax, base_mmb, work, core_text, alpha_text, mm0_c)

    # 2. Synthetic positive controls (simple binder, HO binder, nested+axiom, thm, sharing ladder)
    print("\n=== 2. Synthetic positive `let` controls ===")
    syn_cases = build_synthetic_cases(work)
    saved_outputs: dict[str, tuple[Path, Path]] = {}
    for name, (ndjson_path, exp_n, has_ax) in syn_cases.items():
        saved_outputs[name] = verify_positive(
            name, ndjson_path, exp_n, has_ax, base_mmb, work, core_text, alpha_text, mm0_c
        )

    # 3. MUST-NOT-ACCEPT control: def d : Type := let x : Prop := Prop; Prop
    print("\n=== 3. MUST-NOT-ACCEPT control: unused ill-typed let (`let x : Prop := Prop; Prop`) ===")
    neg_dir = work / "neg_unused_let"
    neg_dir.mkdir(parents=True, exist_ok=True)
    bad_unused_ndjson = write_ndjson(
        neg_dir / "bad_unused_let.ndjson",
        [
            {"in": 1, "str": {"pre": 0, "str": "d"}},
            {"in": 2, "str": {"pre": 0, "str": "x"}},
            {"il": 1, "succ": 0},
            {"ie": 0, "sort": 0},  # Prop
            {"ie": 1, "sort": 1},  # Type
            {"ie": 2, "letE": {"name": 2, "type": 0, "value": 0, "body": 0, "nondep": False}},
            {"def": {"name": 1, "levelParams": [], "type": 1, "value": 2, "hints": "opaque", "safety": "safe", "all": [1]}},
        ],
    )
    # 3a. Producer MUST decline (exit 2)
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(bad_unused_ndjson), str(neg_dir / "bad.mm1"), expect_code=2)
    run(
        str(ARENA_BIN),
        "--verify-mmb",
        str(base_mmb),
        str(bad_unused_ndjson),
        str(neg_dir / "bad_verify_out"),
        expect_code=2,
    )
    # 3b. Independent statement generator emits 2 theorems: d__let0 (`Prop : Prop`) AND d (`Prop : Type`)
    bad_spec = neg_dir / "bad_indep.mm0"
    run(
        "lake",
        "env",
        "lean",
        "--run",
        "scripts/arena_statements.lean",
        str(bad_unused_ndjson),
        str(bad_spec),
        cwd=LEAN,
        expect_code=0,
        expect_text="wrote 2 public MM0 statements",
    )
    bad_spec_text = bad_spec.read_text(encoding="utf-8")
    if "d__let0" not in bad_spec_text:
        raise RuntimeError("expected d__let0 obligation theorem in bad_indep.mm0")
    # 3c. Forge a valid value-only MMB proving ONLY `def d : Type := Prop` (dropping d__let0)
    value_only_ndjson = write_ndjson(
        neg_dir / "value_only.ndjson",
        [
            {"in": 1, "str": {"pre": 0, "str": "d"}},
            {"il": 1, "succ": 0},
            {"ie": 0, "sort": 0},  # Prop
            {"ie": 1, "sort": 1},  # Type
            {"def": {"name": 1, "levelParams": [], "type": 1, "value": 0, "hints": "opaque", "safety": "safe", "all": [1]}},
        ],
    )
    val_out_dir = neg_dir / "value_only_out"
    val_mmb = val_out_dir / "out.mmb"
    val_spec = val_out_dir / "out_joined.mm0"
    run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(value_only_ndjson), str(val_out_dir), expect_code=0)
    # Sanity: value_only.mmb IS valid against value_only_joined.mm0
    run(mm0_c, str(val_mmb), stdin=val_spec.read_text(encoding="utf-8"), expect_code=0)
    # MUST BE REFUSED (non-zero, stock mm0-c exits 255) against bad_unused_let's real spec, --check-license, and --replay-claims!
    bad_spec_joined = join_spec(bad_spec_text, core_text, alpha_text)
    run(mm0_c, str(val_mmb), stdin=bad_spec_joined, expect_code=(1, 255), expect_text="d__let0")
    run(str(ARENA_BIN), "--check-license", str(val_mmb), str(bad_unused_ndjson), expect_code=1)
    run(str(ARENA_BIN), "--replay-claims", str(val_mmb), str(bad_unused_ndjson), expect_code=1)
    print("  PASS bad_unused_let: producer DECLINE (2); value-only MMB REFUSED by mm0-c (255), --check-license (1), --replay-claims (1)")

    # 4. Ill-typed let under binder control
    print("\n=== 4. Ill-typed `let` under binder DECLINE control ===")
    bad_binder_ndjson = write_ndjson(
        neg_dir / "bad_binder_let.ndjson",
        [
            {"in": 1, "str": {"pre": 0, "str": "badBinder"}},
            {"in": 2, "str": {"pre": 0, "str": "p"}},
            {"in": 3, "str": {"pre": 0, "str": "x"}},
            {"il": 1, "succ": 0},
            {"ie": 0, "sort": 0},  # Prop
            {"ie": 1, "sort": 1},  # Type
            {"ie": 2, "bvar": 0},
            {"ie": 3, "forallE": {"name": 2, "type": 0, "body": 0, "binderInfo": "default"}},
            {"ie": 4, "letE": {"name": 3, "type": 1, "value": 2, "body": 2, "nondep": False}},  # x : Type := p (ill-typed!)
            {"ie": 5, "lam": {"name": 2, "type": 0, "body": 4, "binderInfo": "default"}},
            {"def": {"name": 1, "levelParams": [], "type": 3, "value": 5, "hints": "opaque", "safety": "safe", "all": [1]}},
        ],
    )
    run(
        str(ARENA_BIN),
        "--verify-mmb",
        str(base_mmb),
        str(bad_binder_ndjson),
        str(neg_dir / "bad_binder_out"),
        expect_code=2,
    )
    print("  PASS bad_binder_let: DECLINE (2)")

    # 5. Forged `let` claim controls against `let_under_simple_binder`
    print("\n=== 5. Forged `let` claim negative controls (5a wrong scope, 5b altered body, 5c unlicensed has) ===")
    forge_dir = work / "forged_lets"
    forge_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "core.mm0", forge_dir / "core.mm0")
    shutil.copy2(HERE / "alpha.mm0", forge_dir / "alpha.mm0")
    simple_ndjson = syn_cases["let_under_simple_binder"][0]
    real_mm1 = forge_dir / "real_simple.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(simple_ndjson), str(real_mm1), expect_code=0)
    real_mm1_text = real_mm1.read_text(encoding="utf-8")
    # Extract the second theorem (main `idLet` proof) cleanly
    m_main = re.search(r"((?:pub )?theorem _didLet\b.*)", real_mm1_text, flags=re.S)
    if not m_main:
        raise RuntimeError("could not locate main theorem _didLet in real_simple.mm1")
    main_thm_mm1 = m_main.group(1)

    m_main_spec = re.search(r"(theorem _didLet\b.*)", saved_outputs["let_under_simple_binder"][1].read_text(encoding="utf-8"), flags=re.S)
    if not m_main_spec:
        raise RuntimeError("could not locate main theorem _didLet in indep.mm0")
    main_thm_spec = m_main_spec.group(1)

    forged_variants = [
        (
            "5a_wrong_scope",
            """import "alpha.mm0";

pub theorem _didLet__let0 (E: world):
  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $ =
'(sortEq levelZero);

"""
            + main_thm_mm1,
            """import "alpha.mm0";

theorem _didLet__let0 (E: world):
  $ (eq E zero empty (univ base) (univ base) (univ (succ base))) $;

"""
            + main_thm_spec,
        ),
        (
            "5b_altered_val_type",
            """import "alpha.mm0";

pub theorem _didLet__let0 (E: world) {x0: expr}:
  $ (eq E zero (push empty x0 (univ base)) (univ base) (univ base) (univ (succ base))) $ =
'(sortEq levelZero);

"""
            + main_thm_mm1,
            """import "alpha.mm0";

theorem _didLet__let0 (E: world) {x0: expr}:
  $ (eq E zero (push empty x0 (univ base)) (univ base) (univ base) (univ (succ base))) $;

"""
            + main_thm_spec,
        ),
        (
            "5c_unlicensed_has",
            """import "alpha.mm0";

pub theorem _didLet__let0 (E: world) {x0: expr}
  (h0: $ (has E (strName anon (bitZero (bitZero (bitZero (bitZero (bitOne (bitOne (bitOne (bitZero (bitOne endBits)))))))))) zero (univ base)) $):
  $ (eq E zero (push empty x0 (univ base)) x0 x0 (univ base)) $ =
'(var here);

"""
            + main_thm_mm1,
            """import "alpha.mm0";

theorem _didLet__let0 (E: world) {x0: expr}:
  $ (has E (strName anon (bitZero (bitZero (bitZero (bitZero (bitOne (bitOne (bitOne (bitZero (bitOne endBits)))))))))) zero (univ base)) $ >
  $ (eq E zero (push empty x0 (univ base)) x0 x0 (univ base)) $;

"""
            + main_thm_spec,
        ),
    ]

    for tag, mm1_src, forged_spec in forged_variants:
        f_mm1 = forge_dir / f"{tag}.mm1"
        f_mmb = forge_dir / f"{tag}.mmb"
        f_mm1.write_text(mm1_src, encoding="utf-8")
        run(mm0_rs, "compile", str(f_mm1), str(f_mmb), cwd=forge_dir, expect_code=0)
        forged_joined = join_spec(forged_spec, core_text, alpha_text)
        run(mm0_c, str(f_mmb), stdin=forged_joined, expect_code=0)
        # Real --check-license and --replay-claims MUST REFUSE (exit 1)!
        run(str(ARENA_BIN), "--check-license", str(f_mmb), str(simple_ndjson), expect_code=1)
        run(str(ARENA_BIN), "--replay-claims", str(f_mmb), str(simple_ndjson), expect_code=1)
        print(f"  PASS {tag}: stock mm0-c accepts forged spec, --check-license & --replay-claims REFUSE (1)")

    print("\nALL Package 2c Item 4 (`let`/zeta) checks PASSED!")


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
    args = ap.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_lets_2c_")
        args.work = Path(work_tmp.name)
    if args.work.exists():
        shutil.rmtree(args.work)
    args.work.mkdir(parents=True, exist_ok=True)
    verify_lets(args.suite, args.work)


if __name__ == "__main__":
    main()
