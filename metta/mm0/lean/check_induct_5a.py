#!/usr/bin/env python3
"""Package 2c Item 5a verification gate: non-recursive, non-indexed inductive types.

Verifies using the compiled native `arenaMM0` binary, `arena_statements.lean`,
stock `mm0-rs`, and stock `mm0-c`:
  1. All 7 good archive Item-5a tutorials (`036_empty`, `037_boolType`, `038_twoBool`,
     `039_andType`, `040_prodType`, `041_pprodType`, `042_pUnitType`):
       - `arenaMM0 --verify-mmb` exits 0;
       - `arenaMM0 --replay-claims` exits 0;
       - `arenaMM0 --check-license` exits 0;
       - stock `mm0-c` accepts `out.mmb` against `out_joined.mm0`;
       - independent `arena_statements.lean` matches stock `mm0-c` on `out.mmb`;
       - inductive blocks emit 0 MM0 theorems (only downstream decls emit theorems).
  2. Synthetic downstream ι-reduction positive control (`bool_iota_reduction`):
       - `Bool` + `EqBool` + `reflBool` + `def boolNot := fun b => Bool.rec ... b`
         + `theorem notFalseEqTrue` + `theorem notTrueEqFalse`;
       - requires δ-unfolding AND ι-reduction via licensed `equation` facts (`extra` rule);
       - full end-to-end ACCEPT (0) + stock `mm0-c` ACCEPT (0) + `--replay-claims` (0) + `--check-license` (0).
  3. Named large-elimination-from-Prop controls (`MyNonempty (α : Type) : Prop`):
       - Honest `MyNonempty` (`largeElim = false`, `rec` without motive universe) ACCEPTS (0);
       - Forged export adding an extra motive universe `u` to `MyNonempty.rec` is REFUSED with
         REJECT (exit 1) by `exportMatchesVInduct` (`largeElim=false` / `levelParams mismatch`)
         in `--verify-mmb`, `--prove`, and `arena_statements.lean`.
       - (Witness-level `f.level := 0` forgery is proved refused by `Spec.Check.checkDecl` in
         `LeanAlphaConservativity.ctrlN10_forged_largeElim_prop_refused`.)
  4. Bad inductive archive tutorials (`046`..`054`, `056`, `057`, `061`, `073_BogusRecursor`,
     `133`..`141`):
       - ZERO accept (0) and ZERO producer-error (3);
       - `073_BogusRecursor` gets REJECT (1) via `exportMatchesVInduct`;
       - duplicate-name tutorials (`133`..`139`) get REJECT (1);
       - incomplete-checker refusals (`checkDecl` `.no`) get DECLINE (2), never REJECT (1).
  5. Forged-fact `--check-license` and `--replay-claims` controls (each accepted by stock `mm0-c`
     against its forged spec, REFUSED exit 1 by `--check-license` and `--replay-claims`):
       - 5a: forged ι-rule equation (swapped RHS);
       - 5b: forged constructor type (`has` fact);
       - 5c: forged recursor motive universe (`has` fact);
       - 5d-i: different-block ι-rule cited before that block is admitted (`TwoBool` ι-rule in pre-`TwoBool` decl);
       - 5d-ii: unadmitted different-block ι-rule (`AltBool` ι-rule cited against `Bool` export).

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

GOOD_5A = [
    ("036_empty", "good/tutorial/036_empty.ndjson", 1),
    ("037_boolType", "good/tutorial/037_boolType.ndjson", 1),
    ("038_twoBool", "good/tutorial/038_twoBool.ndjson", 1),
    ("039_andType", "good/tutorial/039_andType.ndjson", 1),
    ("040_prodType", "good/tutorial/040_prodType.ndjson", 1),
    ("041_pprodType", "good/tutorial/041_pprodType.ndjson", 1),
    ("042_pUnitType", "good/tutorial/042_pUnitType.ndjson", 1),
]

BAD_INDUCT_PREFIXES = [
    "046_", "047_", "048_", "049_", "050_", "051_", "052_", "053_", "054_",
    "056_", "057_", "061_", "073_",
    "133_", "134_", "135_", "136_", "137_", "138_", "139_", "140_", "141_",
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


def load_archive_files(suite_path: Path, extract_dir: Path) -> tuple[dict[str, Path], list[tuple[str, Path]]]:
    extract_dir.mkdir(parents=True, exist_ok=True)
    good_wanted = {suffix: label for label, suffix, _ in GOOD_5A}
    good_found: dict[str, Path] = {}
    bad_found: list[tuple[str, Path]] = []

    if suite_path.is_file():
        with tarfile.open(suite_path, "r:*") as tf:
            for m in tf.getmembers():
                if not m.isfile() or not m.name.endswith(".ndjson"):
                    continue
                for suffix, label in good_wanted.items():
                    if m.name.endswith(suffix):
                        dest = extract_dir / "good" / f"{label}.ndjson"
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        dest.write_bytes(tf.extractfile(m).read())
                        good_found[label] = dest
                if "/bad/" in f"/{m.name}" or m.name.startswith("bad/"):
                    base = Path(m.name).name
                    if any(base.startswith(p) for p in BAD_INDUCT_PREFIXES):
                        dest = extract_dir / "bad" / base
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        dest.write_bytes(tf.extractfile(m).read())
                        bad_found.append((base.removesuffix(".ndjson"), dest))
    else:
        for suffix, label in good_wanted.items():
            matches = list(suite_path.rglob(Path(suffix).name))
            if matches:
                good_found[label] = matches[0]
        for p in sorted((suite_path / "bad").rglob("*.ndjson")):
            if any(p.name.startswith(pref) for pref in BAD_INDUCT_PREFIXES):
                bad_found.append((p.stem, p))

    missing = sorted(set(good_wanted.values()) - set(good_found.keys()))
    if missing:
        raise RuntimeError(f"missing good 5a files from suite {suite_path}: {missing}")
    bad_found.sort(key=lambda kv: kv[0])
    return good_found, bad_found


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
    run(*stmt_cmd, cwd=LEAN, expect_code=0, expect_text=f"wrote {expected_thms} public MM0 statements")
    indep_joined = join_spec(indep_spec.read_text(encoding="utf-8"), core_text, alpha_text)
    run(mm0_c, str(mmb), stdin=indep_joined, expect_code=0)

    n_thms = len(re.findall(r"(?m)^theorem ", indep_spec.read_text(encoding="utf-8")))
    if n_thms != expected_thms:
        raise RuntimeError(f"{name}: expected {expected_thms} theorems in indep.mm0, got {n_thms}")
    print(f"  PASS {name:32s}: thms={n_thms:2d}  mmb={mmb.stat().st_size:7d} B  time={elapsed_ms:6.1f} ms")
    return mmb, indep_spec


def extract_bool_prefix_records(bool_ndjson: Path) -> list[dict]:
    """Read `037_boolType.ndjson` up through the `Bool` inductive record (dropping `boolType`)."""
    recs = []
    for line in bool_ndjson.read_text(encoding="utf-8").splitlines():
        obj = json.loads(line)
        if "meta" in obj:
            continue
        if "in" in obj and obj.get("str", {}).get("str") == "boolType":
            break
        if "def" in obj:
            break
        recs.append(obj)
    return recs


def build_bool_iota_ndjson(bool_ndjson: Path, dest: Path) -> Path:
    """Build Bool + EqBool + reflBool + boolNot + notFalseEqTrue + notTrueEqFalse.
    Proving `notFalseEqTrue : EqBool (boolNot Bool.false) Bool.true := reflBool Bool.true`
    and `notTrueEqFalse : EqBool (boolNot Bool.true) Bool.false := reflBool Bool.false`
    requires BOTH δ-unfolding (`boolNot`) AND ι-reduction (`Bool.rec` rules via `extra`)."""
    recs = extract_bool_prefix_records(bool_ndjson)
    # Existing IDs in 037_boolType up to Bool inductive:
    # names: 1=Bool, 2=Bool.false, 3=Bool.true, 4=Bool.rec, 5=u, 6=motive, 7=t, 8=false, 9=true
    # levels: 0=zero, 1=succ 0, 2=param u
    # exprs: 0=Type, 1=Bool, 5=Bool.false, 8=Bool.true
    recs += [
        {"in": 10, "str": {"pre": 0, "str": "EqBool"}},
        {"in": 11, "str": {"pre": 0, "str": "reflBool"}},
        {"in": 12, "str": {"pre": 0, "str": "boolNot"}},
        {"in": 13, "str": {"pre": 0, "str": "notFalseEqTrue"}},
        {"in": 14, "str": {"pre": 0, "str": "notTrueEqFalse"}},
        {"in": 15, "str": {"pre": 0, "str": "b"}},
        {"in": 16, "str": {"pre": 0, "str": "x"}},
        {"ie": 22, "sort": 0},  # Prop
        # EqBool : Bool -> Bool -> Prop
        {"ie": 23, "forallE": {"name": 16, "type": 1, "body": 22, "binderInfo": "default"}},
        {"ie": 24, "forallE": {"name": 15, "type": 1, "body": 23, "binderInfo": "default"}},
        {"axiom": {"name": 10, "levelParams": [], "type": 24, "isUnsafe": False}},
        # reflBool : (b : Bool) -> EqBool b b
        {"ie": 25, "const": {"name": 10, "us": []}},  # EqBool
        {"ie": 26, "app": {"fn": 25, "arg": 4}},      # EqBool #0
        {"ie": 27, "app": {"fn": 26, "arg": 4}},      # EqBool #0 #0
        {"ie": 28, "forallE": {"name": 15, "type": 1, "body": 27, "binderInfo": "default"}},
        {"axiom": {"name": 11, "levelParams": [], "type": 28, "isUnsafe": False}},
        # boolNot : Bool -> Bool := fun (b : Bool) => Bool.rec.{1} (fun _ => Bool) Bool.true Bool.false b
        {"ie": 29, "forallE": {"name": 15, "type": 1, "body": 1, "binderInfo": "default"}},  # Bool -> Bool
        {"ie": 30, "const": {"name": 4, "us": [1]}},  # Bool.rec.{1}
        {"ie": 31, "lam": {"name": 16, "type": 1, "body": 1, "binderInfo": "default"}},      # fun (_ : Bool) => Bool
        {"ie": 32, "app": {"fn": 30, "arg": 31}},     # Bool.rec.{1} (fun _ => Bool)
        {"ie": 33, "app": {"fn": 32, "arg": 8}},      # ... Bool.true
        {"ie": 34, "app": {"fn": 33, "arg": 5}},      # ... Bool.false
        {"ie": 35, "app": {"fn": 34, "arg": 4}},      # ... #0
        {"ie": 36, "lam": {"name": 15, "type": 1, "body": 35, "binderInfo": "default"}},     # fun b => ...
        {"def": {"name": 12, "levelParams": [], "type": 29, "value": 36, "hints": "opaque", "safety": "safe", "all": [12]}},
        # theorem notFalseEqTrue : EqBool (boolNot Bool.false) Bool.true := reflBool Bool.true
        {"ie": 37, "const": {"name": 12, "us": []}},  # boolNot
        {"ie": 38, "const": {"name": 11, "us": []}},  # reflBool
        {"ie": 39, "app": {"fn": 37, "arg": 5}},      # boolNot Bool.false
        {"ie": 40, "app": {"fn": 25, "arg": 39}},     # EqBool (boolNot Bool.false)
        {"ie": 41, "app": {"fn": 40, "arg": 8}},      # EqBool (boolNot Bool.false) Bool.true
        {"ie": 42, "app": {"fn": 38, "arg": 8}},      # reflBool Bool.true
        {"thm": {"name": 13, "levelParams": [], "type": 41, "value": 42, "all": [13]}},
        # theorem notTrueEqFalse : EqBool (boolNot Bool.true) Bool.false := reflBool Bool.false
        {"ie": 43, "app": {"fn": 37, "arg": 8}},      # boolNot Bool.true
        {"ie": 44, "app": {"fn": 25, "arg": 43}},     # EqBool (boolNot Bool.true)
        {"ie": 45, "app": {"fn": 44, "arg": 5}},      # EqBool (boolNot Bool.true) Bool.false
        {"ie": 46, "app": {"fn": 38, "arg": 5}},      # reflBool Bool.false
        {"thm": {"name": 14, "levelParams": [], "type": 45, "value": 46, "all": [14]}},
    ]
    return write_ndjson(dest, recs)


def build_my_nonempty_ndjson(dest: Path, forge_large_elim: bool) -> Path:
    """Build `inductive MyNonempty (α : Type) : Prop | intro (val : α) : MyNonempty α` + `def nonemptyType := MyNonempty`.
    When `forge_large_elim=True`, forge `MyNonempty.rec` to add a motive universe `u` and land in `Sort u`."""
    recs = [
        {"in": 1, "str": {"pre": 0, "str": "MyNonempty"}},
        {"in": 2, "str": {"pre": 1, "str": "intro"}},
        {"in": 3, "str": {"pre": 1, "str": "rec"}},
        {"in": 4, "str": {"pre": 0, "str": "alpha"}},
        {"in": 5, "str": {"pre": 0, "str": "val"}},
        {"in": 6, "str": {"pre": 0, "str": "motive"}},
        {"in": 7, "str": {"pre": 0, "str": "h"}},
        {"in": 8, "str": {"pre": 0, "str": "t"}},
        {"in": 9, "str": {"pre": 0, "str": "u"}},
        {"in": 10, "str": {"pre": 0, "str": "nonemptyType"}},
        {"il": 1, "succ": 0},        # 1
        {"il": 2, "param": 9},       # u (only used if forged)
        {"ie": 0, "sort": 0},        # Prop
        {"ie": 1, "sort": 1},        # Type
        {"ie": 2, "bvar": 0},
        {"ie": 3, "bvar": 1},
        {"ie": 4, "bvar": 2},
        {"ie": 5, "bvar": 3},
        # MyNonempty : (alpha : Type) -> Prop
        {"ie": 6, "forallE": {"name": 4, "type": 1, "body": 0, "binderInfo": "default"}},
        # MyNonempty.intro : (alpha : Type) -> (val : alpha) -> MyNonempty alpha
        {"ie": 7, "const": {"name": 1, "us": []}},   # MyNonempty
        {"ie": 8, "app": {"fn": 7, "arg": 3}},       # MyNonempty #1
        {"ie": 9, "forallE": {"name": 5, "type": 2, "body": 8, "binderInfo": "default"}},   # (val : #0) -> MyNonempty #1
        {"ie": 10, "forallE": {"name": 4, "type": 1, "body": 9, "binderInfo": "default"}},  # (alpha : Type) -> ...
        # Recursor components under (alpha : Type):
        # motiveTy : (t : MyNonempty alpha) -> (Prop or Sort u)
        {"ie": 11, "sort": 2 if forge_large_elim else 0},
        {"ie": 12, "app": {"fn": 7, "arg": 2}},      # MyNonempty #0
        {"ie": 13, "forallE": {"name": 8, "type": 12, "body": 11, "binderInfo": "default"}},  # motiveTy
        # minorTy under [motive (#0), alpha (#1)]: (val : alpha) -> motive (MyNonempty.intro alpha val)
        {"ie": 14, "const": {"name": 2, "us": []}},  # MyNonempty.intro
        {"ie": 15, "app": {"fn": 14, "arg": 4}},     # MyNonempty.intro #2 (under val, motive, alpha)
        {"ie": 16, "app": {"fn": 15, "arg": 2}},     # MyNonempty.intro #2 #0
        {"ie": 17, "app": {"fn": 3, "arg": 16}},     # #1 (MyNonempty.intro #2 #0)
        {"ie": 18, "forallE": {"name": 5, "type": 3, "body": 17, "binderInfo": "default"}},   # minorTy
        # major + ret under [minor (#0), motive (#1), alpha (#2)]:
        # (t : MyNonempty #2) -> #2 #0  [under t (#0), minor (#1), motive (#2), alpha (#3): motive is #2, t is #0]
        {"ie": 19, "app": {"fn": 7, "arg": 4}},      # MyNonempty #2
        {"ie": 20, "app": {"fn": 4, "arg": 2}},      # #2 #0
        {"ie": 21, "forallE": {"name": 8, "type": 19, "body": 20, "binderInfo": "default"}},
        {"ie": 22, "forallE": {"name": 7, "type": 18, "body": 21, "binderInfo": "default"}},
        {"ie": 23, "forallE": {"name": 6, "type": 13, "body": 22, "binderInfo": "implicit"}},
        {"ie": 24, "forallE": {"name": 4, "type": 1, "body": 23, "binderInfo": "implicit"}},
        # rule rhs: fun alpha motive minor val => minor val
        # under [val (#0), minor (#1), motive (#2), alpha (#3)]: #1 #0
        {"ie": 25, "app": {"fn": 3, "arg": 2}},      # #1 #0
        {"ie": 26, "lam": {"name": 5, "type": 4, "body": 25, "binderInfo": "default"}},   # fun (val : #2) => #1 #0
        {"ie": 27, "lam": {"name": 7, "type": 18, "body": 26, "binderInfo": "default"}},
        {"ie": 28, "lam": {"name": 6, "type": 13, "body": 27, "binderInfo": "default"}},
        {"ie": 29, "lam": {"name": 4, "type": 1, "body": 28, "binderInfo": "default"}},
        {
            "inductive": {
                "types": [{
                    "name": 1, "levelParams": [], "type": 6, "numParams": 1, "numIndices": 0,
                    "numNested": 0, "all": [1], "ctors": [2], "isRec": False, "isReflexive": False, "isUnsafe": False,
                }],
                "ctors": [{
                    "name": 2, "levelParams": [], "type": 10, "induct": 1, "cidx": 0,
                    "numParams": 1, "numFields": 1, "isUnsafe": False,
                }],
                "recs": [{
                    "name": 3,
                    "levelParams": [9] if forge_large_elim else [],
                    "type": 24,
                    "all": [1],
                    "numParams": 1,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 1,
                    "rules": [{"ctor": 2, "nfields": 1, "rhs": 29}],
                    "k": False,
                    "isUnsafe": False,
                }],
            }
        },
        {"def": {"name": 10, "levelParams": [], "type": 6, "value": 7, "hints": "opaque", "safety": "safe", "all": [10]}},
    ]
    return write_ndjson(dest, recs)


def build_alt_bool_iota_ndjson(bool_ndjson: Path, dest: Path) -> Path:
    """Rename Bool -> AltBool in `build_bool_iota_ndjson` to obtain a real ι-rule from a different block."""
    src = build_bool_iota_ndjson(bool_ndjson, dest.with_suffix(".tmp.ndjson"))
    txt = src.read_text(encoding="utf-8")
    txt = txt.replace('"str":"Bool"', '"str":"AltBool"')
    dest.write_text(txt, encoding="utf-8")
    src.unlink()
    return dest


def build_bool_then_def_then_twobool(two_bool_ndjson: Path, dest: Path) -> Path:
    """Build [Bool, def useBool : Bool := Bool.true, TwoBool] so TwoBool is admitted AFTER useBool."""
    lines = [json.loads(l) for l in two_bool_ndjson.read_text(encoding="utf-8").splitlines()]
    meta = [l for l in lines if "meta" in l]
    body = [l for l in lines if "meta" not in l]
    # Locate the first inductive (Bool) and second inductive (TwoBool)
    ind_idxs = [i for i, o in enumerate(body) if "inductive" in o]
    assert len(ind_idxs) == 2
    first_ind = ind_idxs[0]
    # Find Bool's type id and Bool.true's name id from first_ind
    bool_ind = body[first_ind]["inductive"]
    bool_type_id = bool_ind["ctors"][0]["type"]       # Bool expr id
    bool_true_name = bool_ind["ctors"][1]["name"]     # Bool.true name id
    max_in = max((o["in"] for o in body if "in" in o), default=0)
    max_ie = max((o["ie"] for o in body if "ie" in o), default=0)
    use_name = max_in + 1
    use_val = max_ie + 1
    # Drop the final `twoBool` def if present, insert `useBool` right after Bool
    out_body = (
        body[: first_ind + 1]
        + [
            {"in": use_name, "str": {"pre": 0, "str": "useBool"}},
            {"ie": use_val, "const": {"name": bool_true_name, "us": []}},
            {"def": {"name": use_name, "levelParams": [], "type": bool_type_id, "value": use_val, "hints": "opaque", "safety": "safe", "all": [use_name]}},
        ]
        + [o for o in body[first_ind + 1 :] if "def" not in o]
    )
    return write_ndjson(dest, out_body)


def split_mm1_theorems(mm1_text: str) -> list[str]:
    """Split an MM1 file into individual `pub theorem ...;` chunks."""
    chunks = re.split(r"(?m)(?=^pub theorem )", mm1_text)
    return [c.strip() for c in chunks if c.strip().startswith("pub theorem ")]


def mm1_to_spec_theorem(pub_thm_text: str) -> str:
    """Convert a `pub theorem lbl (E: world) ... (h0: $ ... $) ...: $ concl $ = ...;` to its `.mm0` statement."""
    m = re.match(r"^pub (theorem \S+)\s*(.*?):\s*(\$[^$]+\$)\s*=", pub_thm_text, flags=re.S)
    if not m:
        raise RuntimeError(f"could not parse MM1 theorem header:\n{pub_thm_text[:400]}")
    head, binders_and_hyps, concl = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()
    # Separate binder groups from `(hN: $ ... $)` hypotheses
    hyps = re.findall(r"\(\s*h\d+\s*:\s*(\$[^$]+\$)\s*\)", binders_and_hyps, flags=re.S)
    binders = re.sub(r"\(\s*h\d+\s*:\s*\$[^$]+\$\s*\)", "", binders_and_hyps, flags=re.S).strip()
    binders = re.sub(r"\s+", " ", binders)
    if hyps:
        body = " >\n  ".join(hyps + [concl])
    else:
        body = concl
    return f"{head} {binders}:\n  {body};"


def verify_forged_binary_refused(
    tag: str,
    mm1_body: str,
    ndjson_path: Path,
    forge_dir: Path,
    core_text: str,
    alpha_text: str,
    mm0_rs: str,
    mm0_c: str,
):
    f_mm1 = forge_dir / f"{tag}.mm1"
    f_mmb = forge_dir / f"{tag}.mmb"
    f_mm1.write_text('import "alpha.mm0";\n\n' + mm1_body + "\n", encoding="utf-8")
    run(mm0_rs, "compile", str(f_mm1), str(f_mmb), cwd=forge_dir, expect_code=0)
    # Build matching forged spec and confirm stock mm0-c ACCEPTS it against the forged spec
    forged_thms = [mm1_to_spec_theorem(t) for t in split_mm1_theorems(mm1_body)]
    forged_spec = 'import "alpha.mm0";\n\n' + "\n\n".join(forged_thms) + "\n"
    run(mm0_c, str(f_mmb), stdin=join_spec(forged_spec, core_text, alpha_text), expect_code=0)
    # Both --check-license AND --replay-claims MUST REFUSE with exit 1!
    run(str(ARENA_BIN), "--check-license", str(f_mmb), str(ndjson_path), expect_code=1)
    run(str(ARENA_BIN), "--replay-claims", str(f_mmb), str(ndjson_path), expect_code=1)
    print(f"  PASS {tag:34s}: stock mm0-c accepts forged spec; --check-license (1) & --replay-claims (1) REFUSE")


def verify_induct_5a(suite_path: Path, work: Path):
    mm0_rs = shutil.which("mm0-rs")
    mm0_c = shutil.which("mm0-c")
    if not mm0_rs or not mm0_c:
        raise RuntimeError("stock mm0-rs and mm0-c must be on PATH")
    if not ARENA_BIN.is_file():
        raise RuntimeError(f"compiled binary {ARENA_BIN} not found; build arenaMM0 first")

    core_text = (HERE / "core.mm0").read_text(encoding="utf-8")
    alpha_text = (HERE / "alpha.mm0").read_text(encoding="utf-8")

    # Build base core+alpha MMB once
    base_dir = work / "base"
    base_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "core.mm0", base_dir / "core.mm0")
    shutil.copy2(HERE / "alpha.mm0", base_dir / "alpha.mm0")
    base_mm1 = base_dir / "base.mm1"
    base_mmb = base_dir / "base.mmb"
    base_mm1.write_text('import "alpha.mm0";\n', encoding="utf-8")
    run(mm0_rs, "compile", "-W", str(base_mm1), str(base_mmb), cwd=base_dir, expect_code=0)

    good_files, bad_files = load_archive_files(suite_path, work / "archive")

    # 1. All 7 good archive Item-5a tutorials
    print("=== 1. Good archive Item-5a inductive tutorials (036..042) ===")
    for label, _, exp_thms in GOOD_5A:
        verify_positive(label, good_files[label], exp_thms, False, base_mmb, work, core_text, alpha_text, mm0_c)

    # 2. Synthetic downstream ι-reduction positive control (Bool.rec + extraD)
    print("\n=== 2. Synthetic downstream ι-reduction positive control (`bool_iota_reduction`) ===")
    syn_dir = work / "synthetic"
    syn_dir.mkdir(parents=True, exist_ok=True)
    bool_iota_ndjson = build_bool_iota_ndjson(good_files["037_boolType"], syn_dir / "bool_iota_reduction.ndjson")
    verify_positive("bool_iota_reduction", bool_iota_ndjson, 7, True, base_mmb, work, core_text, alpha_text, mm0_c)
    bool_iota_mm1 = syn_dir / "bool_iota_reduction.mm1"
    proc_prove = run(str(ARENA_BIN), "--prove", str(base_mmb), str(bool_iota_ndjson), str(bool_iota_mm1), expect_code=0)
    mm1_txt = bool_iota_mm1.read_text(encoding="utf-8")
    if "(equation E" not in mm1_txt or "extra" not in proc_prove.stdout:
        raise RuntimeError("bool_iota_reduction did not exercise licensed `equation` facts and `extra` rule!")
    print("  PASS bool_iota_reduction MM1 audit   : uses licensed `equation` ι-rule facts + `extra` primitive")

    # 3. Named large-elimination-from-Prop controls (`MyNonempty`)
    print("\n=== 3. Named large-elimination-from-Prop forgery control (`MyNonempty`) ===")
    honest_ne = build_my_nonempty_ndjson(syn_dir / "my_nonempty_honest.ndjson", forge_large_elim=False)
    forged_ne = build_my_nonempty_ndjson(syn_dir / "my_nonempty_forged_large_elim.ndjson", forge_large_elim=True)
    verify_positive("my_nonempty_honest", honest_ne, 1, False, base_mmb, work, core_text, alpha_text, mm0_c)
    for mode, cmd in [
        ("--verify-mmb", [str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(forged_ne), str(syn_dir / "ne_forged_out")]),
        ("--prove", [str(ARENA_BIN), "--prove", str(base_mmb), str(forged_ne), str(syn_dir / "ne_forged.mm1")]),
    ]:
        p = run(*cmd, expect_code=1, expect_text="largeElim=false")
        print(f"  PASS my_nonempty_forged {mode:12s}: REJECT (1) via exportMatchesVInduct ({p.stderr.strip()})")
    p_st = run(
        "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
        str(forged_ne), str(syn_dir / "ne_forged.mm0"),
        cwd=LEAN, expect_code=1, expect_text="largeElim=false",
    )
    print(f"  PASS my_nonempty_forged stmt-gen    : REJECT (1) via exportMatchesVInduct ({p_st.stderr.strip()})")

    # 4. Bad inductive archive tutorials
    print("\n=== 4. Bad inductive archive tutorials (046..054, 056, 057, 061, 073, 133..141) ===")
    bad_work = work / "bad_out"
    bad_work.mkdir(parents=True, exist_ok=True)
    counts = {1: 0, 2: 0}
    for name, path in bad_files:
        p = run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(path), str(bad_work / name), expect_code=(1, 2))
        rc = p.returncode
        msg = (p.stderr or p.stdout).strip().splitlines()[-1] if (p.stderr or p.stdout).strip() else ""
        if name.startswith("073_"):
            if rc != 1:
                raise RuntimeError(f"073_BogusRecursor must REJECT (1) via exportMatchesVInduct, got {rc}: {msg}")
        if any(name.startswith(f"{k}_") for k in (133, 134, 135, 136, 138, 139)):
            if rc != 1:
                raise RuntimeError(f"{name} (duplicate/misnamed export) must REJECT (1), got {rc}: {msg}")
        if name.startswith("137_"):
            if rc != 2:
                raise RuntimeError(f"{name} (checkDecl .no on colliding rec name) must DECLINE (2), got {rc}: {msg}")
        if "incomplete checker verdict" in msg and rc != 2:
            raise RuntimeError(f"{name}: checkDecl .no must map to DECLINE (2), got {rc}")
        counts[rc] += 1
        tag = "REJECT " if rc == 1 else "DECLINE"
        print(f"  PASS {name:34s}: {tag} ({rc})  {msg[:90]}")
    print(f"  Summary: {len(bad_files)} bad tutorials tested -> REJECT={counts[1]}, DECLINE={counts[2]}, ACCEPT=0, ERR=0")

    # 5. Forged-fact --check-license & --replay-claims negative controls
    print("\n=== 5. Forged-fact `--check-license` and `--replay-claims` negative controls ===")
    forge_dir = work / "forged"
    forge_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "core.mm0", forge_dir / "core.mm0")
    shutil.copy2(HERE / "alpha.mm0", forge_dir / "alpha.mm0")

    # Helper: grab a real Bool ι-rule equation from `bool_iota_reduction.mm1`
    eq_hyps = re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", mm1_txt, flags=re.S)
    bool_iota_hyps = [h for h in eq_hyps if "(next zero)" in h]
    if not bool_iota_hyps:
        raise RuntimeError("expected at least one Bool.rec ι-rule equation (uvars=1) in bool_iota_reduction.mm1")
    real_bool_iota = bool_iota_hyps[0]

    # Simple single-def NDJSON `[Bool, def useBool : Bool := Bool.true]` and `[Bool, useBool, TwoBool]`
    bool_use_ndjson = write_ndjson(
        forge_dir / "bool_use.ndjson",
        extract_bool_prefix_records(good_files["037_boolType"])
        + [
            {"in": 10, "str": {"pre": 0, "str": "useBool"}},
            {"def": {"name": 10, "levelParams": [], "type": 1, "value": 8, "hints": "opaque", "safety": "safe", "all": [10]}},
        ],
    )
    bool_use_mm1 = forge_dir / "bool_use_real.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(bool_use_ndjson), str(bool_use_mm1), expect_code=0)
    real_use_thm = split_mm1_theorems(bool_use_mm1.read_text(encoding="utf-8"))[0]

    def inject_hyp(thm_text: str, hyp: str) -> str:
        m_h = re.match(
            r"^(pub theorem \S+\s+\(E:\s*world\)\s*)\{([^}]+):\s*expr\}(.*?)(:\s*\$[^$]+\$\s*=.*)$",
            thm_text,
            flags=re.S,
        )
        assert m_h, f"unexpected theorem header:\n{thm_text[:300]}"
        existing_vars = m_h.group(2).split()
        extra_vars = re.findall(r"\bx\d+\b", hyp)
        all_nums = sorted({int(v[1:]) for v in existing_vars + extra_vars if v.startswith("x") and v[1:].isdigit()})
        binders = " ".join(f"x{n}" for n in all_nums)
        return f"{m_h.group(1)}{{{binders}: expr}}{m_h.group(3)} (h99: {hyp}){m_h.group(4)}"

    # 5a: Forged ι-rule equation (mutate uvars `(next zero)` -> `zero`)
    forged_iota = real_bool_iota.replace("(equation E (next zero)", "(equation E zero", 1)
    assert forged_iota != real_bool_iota
    thm_5a = inject_hyp(real_use_thm, forged_iota)
    verify_forged_binary_refused("5a_forged_iota_equation", thm_5a, bool_use_ndjson, forge_dir, core_text, alpha_text, mm0_rs, mm0_c)

    # 5b: Forged constructor type (`has` fact giving Bool.true type `Prop` instead of `Bool`)
    m_has = re.search(r"\(\s*h\d+\s*:\s*(\$\s*\(has E [^$]+\$)\s*\)", real_use_thm, flags=re.S)
    assert m_has
    real_has_true = m_has.group(1)
    # Replace the type expression of Bool.true with `(univ base)`
    forged_has_ctor = re.sub(r"zero \(constant [^)]+\)\)", "zero (univ base))", real_has_true, count=1)
    if forged_has_ctor == real_has_true:
        # Pick the constructor `has` hypothesis (Bool.false / Bool.true) rather than `Bool : Type`
        all_has = re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(has E [^$]+\$)\s*\)", real_use_thm, flags=re.S)
        ctor_has = [h for h in all_has if "zero (constant " in h]
        assert ctor_has
        real_has_true = ctor_has[0]
        forged_has_ctor = re.sub(r"zero \(constant [^$]+\)\)", "zero (univ base))", real_has_true, count=1)
    assert forged_has_ctor != real_has_true
    thm_5b = inject_hyp(real_use_thm, forged_has_ctor)
    verify_forged_binary_refused("5b_forged_ctor_type_has", thm_5b, bool_use_ndjson, forge_dir, core_text, alpha_text, mm0_rs, mm0_c)

    # 5c: Forged recursor motive universe (`has` fact for Bool.rec claiming uvars = 0 instead of 1)
    rec_has_matches = re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(has E [^$]+\(next zero\)[^$]+\$)\s*\)", mm1_txt, flags=re.S)
    assert rec_has_matches, "expected Bool.rec `has` hypothesis with uvars=(next zero) in bool_iota_reduction.mm1"
    real_rec_has = rec_has_matches[0]
    forged_rec_has = real_rec_has.replace(" (next zero) ", " zero ", 1)
    assert forged_rec_has != real_rec_has
    thm_5c = inject_hyp(real_use_thm, forged_rec_has)
    verify_forged_binary_refused("5c_forged_rec_motive_univ_has", thm_5c, bool_use_ndjson, forge_dir, core_text, alpha_text, mm0_rs, mm0_c)

    # 5d-i & 5d-ii: Different-block ι-rule license mismatch controls
    alt_bool_ndjson = build_alt_bool_iota_ndjson(good_files["037_boolType"], forge_dir / "alt_bool_iota.ndjson")
    alt_bool_mm1 = forge_dir / "alt_bool_iota.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(alt_bool_ndjson), str(alt_bool_mm1), expect_code=0)
    alt_eq_hyps = [
        h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", alt_bool_mm1.read_text(encoding="utf-8"), flags=re.S)
        if "(next zero)" in h
    ]
    assert alt_eq_hyps, "expected real AltBool ι-rule equation"
    real_alt_bool_iota = alt_eq_hyps[0]
    assert real_alt_bool_iota != real_bool_iota

    # 5d-ii: `AltBool` ι-rule cited in `useBool` against `[Bool, useBool]`
    thm_5d_alt = inject_hyp(real_use_thm, real_alt_bool_iota)
    verify_forged_binary_refused(
        "5d_diff_block_altbool_iota", thm_5d_alt, bool_use_ndjson, forge_dir, core_text, alpha_text, mm0_rs, mm0_c
    )

    # 5d-i: `[Bool, useBool, TwoBool]` where `useBool` cites `TwoBool` BEFORE `TwoBool` is admitted!
    bool_use_twobool = build_bool_then_def_then_twobool(good_files["038_twoBool"], forge_dir / "bool_use_twobool.ndjson")
    # Extract a real `TwoBool` `has` fact (specifically NOT one of `Bool`'s facts!) from `038_twoBool`
    two_mm1 = forge_dir / "twobool_real.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(good_files["038_twoBool"]), str(two_mm1), expect_code=0)
    two_txt = two_mm1.read_text(encoding="utf-8")
    bool_only_hyps = set(re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\((?:has|equation) E [^$]+\$)\s*\)", real_use_thm, flags=re.S))
    two_has_hyps = [
        h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(has E [^$]+\$)\s*\)", two_txt, flags=re.S)
        if h not in bool_only_hyps
    ]
    two_eq_hyps = [
        h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", two_txt, flags=re.S)
        if h not in bool_only_hyps
    ]
    assert two_has_hyps, "expected a TwoBool-specific `has` hypothesis"
    assert two_eq_hyps, "expected a TwoBool-specific ι-rule `equation` hypothesis"
    real_twobool_has = two_has_hyps[0]
    real_twobool_iota = two_eq_hyps[0]
    thm_5d_future_has = inject_hyp(real_use_thm, real_twobool_has)
    verify_forged_binary_refused(
        "5d_future_block_twobool_has", thm_5d_future_has, bool_use_twobool, forge_dir, core_text, alpha_text, mm0_rs, mm0_c
    )
    thm_5d_future_iota = inject_hyp(real_use_thm, real_twobool_iota)
    verify_forged_binary_refused(
        "5d_future_block_twobool_iota", thm_5d_future_iota, bool_use_twobool, forge_dir, core_text, alpha_text, mm0_rs, mm0_c
    )

    # Also test `[Bool, AltBool]` ordering: `useBool` placed BEFORE `AltBool` citing `AltBool`'s REAL ι-rule!
    alt_block_recs = [
        o for o in [json.loads(l) for l in alt_bool_ndjson.read_text(encoding="utf-8").splitlines()]
        if "meta" not in o
    ]
    # Keep only up to AltBool inductive record
    alt_ind_idx = next(i for i, o in enumerate(alt_block_recs) if "inductive" in o)
    # Build `[Bool, useBool, AltBool]` with shifted IDs for AltBool
    bool_use_recs = [
        o for o in [json.loads(l) for l in bool_use_ndjson.read_text(encoding="utf-8").splitlines()]
        if "meta" not in o
    ]
    in_off = 100
    il_off = 100
    ie_off = 100

    def shift_obj(o):
        if "in" in o:
            res = {"in": o["in"] + in_off}
            if "str" in o:
                pre = o["str"]["pre"]
                res["str"] = {"pre": 0 if pre == 0 else pre + in_off, "str": o["str"]["str"]}
            return res
        if "il" in o:
            res = {"il": o["il"] + il_off}
            if "succ" in o:
                s = o["succ"]
                res["succ"] = 0 if s == 0 else s + il_off
            elif "param" in o:
                res["param"] = o["param"] + in_off
            return res
        if "ie" in o:
            res = {"ie": o["ie"] + ie_off}
            if "sort" in o:
                s = o["sort"]
                res["sort"] = 0 if s == 0 else s + il_off
            elif "bvar" in o:
                res["bvar"] = o["bvar"]
            elif "const" in o:
                res["const"] = {
                    "name": o["const"]["name"] + in_off,
                    "us": [0 if u == 0 else u + il_off for u in o["const"]["us"]],
                }
            elif "app" in o:
                res["app"] = {"fn": o["app"]["fn"] + ie_off, "arg": o["app"]["arg"] + ie_off}
            elif "lam" in o:
                res["lam"] = {
                    "name": o["lam"]["name"] + in_off,
                    "type": o["lam"]["type"] + ie_off,
                    "body": o["lam"]["body"] + ie_off,
                    "binderInfo": o["lam"]["binderInfo"],
                }
            elif "forallE" in o:
                res["forallE"] = {
                    "name": o["forallE"]["name"] + in_off,
                    "type": o["forallE"]["type"] + ie_off,
                    "body": o["forallE"]["body"] + ie_off,
                    "binderInfo": o["forallE"]["binderInfo"],
                }
            return res
        if "inductive" in o:
            ind = o["inductive"]
            return {
                "inductive": {
                    "types": [
                        {**t, "name": t["name"] + in_off, "levelParams": [x + in_off for x in t["levelParams"]],
                         "type": t["type"] + ie_off, "all": [x + in_off for x in t["all"]],
                         "ctors": [x + in_off for x in t["ctors"]]}
                        for t in ind["types"]
                    ],
                    "ctors": [
                        {**c, "name": c["name"] + in_off, "levelParams": [x + in_off for x in c["levelParams"]],
                         "type": c["type"] + ie_off, "induct": c["induct"] + in_off}
                        for c in ind["ctors"]
                    ],
                    "recs": [
                        {**r, "name": r["name"] + in_off, "levelParams": [x + in_off for x in r["levelParams"]],
                         "type": r["type"] + ie_off, "all": [x + in_off for x in r["all"]],
                         "rules": [{**ru, "ctor": ru["ctor"] + in_off, "rhs": ru["rhs"] + ie_off} for ru in r["rules"]]}
                        for r in ind["recs"]
                    ],
                }
            }
        raise RuntimeError(f"unexpected record {o}")

    bool_use_altbool = write_ndjson(
        forge_dir / "bool_use_altbool.ndjson",
        bool_use_recs + [shift_obj(o) for o in alt_block_recs[: alt_ind_idx + 1]],
    )
    verify_forged_binary_refused(
        "5d_future_block_altbool_iota", thm_5d_alt, bool_use_altbool, forge_dir, core_text, alpha_text, mm0_rs, mm0_c
    )

    print("\nALL Package 2c Item 5a (non-recursive inductive types) checks PASSED!")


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
        work_tmp = tempfile.TemporaryDirectory(prefix="check_induct_5a_")
        args.work = Path(work_tmp.name)
    if args.work.exists():
        shutil.rmtree(args.work)
    args.work.mkdir(parents=True, exist_ok=True)
    verify_induct_5a(args.suite, args.work)


if __name__ == "__main__":
    main()
