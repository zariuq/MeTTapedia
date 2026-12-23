#!/usr/bin/env python3
"""Verification gate for unified as-written `Spec.Expr` trust (`letE` + `.proj` + `.lit`)
over `proj.mm0` and the bounded perf/depth-exhaustion fixes.

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`,
     `LeanLogic.module`, and `013_thmProof.ndjson`.
  2. Combined positive `letE` + `.proj` + `.lit (.natVal _)` fixture over `proj.mm0`:
       - `arenaMM0 --verify-mmb` -> ACCEPT (0),
       - independent `scripts/arena_statements.lean --proj --import proj.mm0` -> ACCEPT (0),
       - stock `mm0-c` (`0d414c0`) against independent joined `proj.mm0` spec -> PASS (0),
       - `arenaMM0 --proj --check-license` -> ACCEPT: LICENSE OK (0),
       - `arenaMM0 --proj --replay-claims` -> VERIFIED (0),
       - deterministic `--prove-mmb` byte equality,
       - direct Lean `ArenaProjNDJSON.decodeProjBytes` structural check proving that
         `rawType.asWritten` and `rawValue.asWritten` preserve `.letE`, `.proj`, and
         `.lit (.natVal _)` verbatim and match `specZeta ∘ expandNatLits`.
  3. Combined negative runtime controls (all must DECLINE, never ACCEPT):
       - N1: ill-typed unused `let` alongside `.proj` + `.lit (.natVal _)`,
       - N2: `.lit (.natVal 1)` + `let` + `.proj` without admitted `Nat` inductive
             (fake `axiom Nat : Type`),
       - N3: `.lit (.natVal 65)` above unary cap inside `let` + `.proj`,
       - N4: mismatched literal equality on `let` + `.proj` + `.lit`.
  4. Depth-exhaustion reporting & bounded perf controls:
       - S1: `good/perf/church-numerals.ndjson` DECLINEs (2) under both `alpha` and `proj`,
             and `proj` surfaces `"search depth exhausted"` (not bare non-defeq);
             `bad/tutorial/002_badDef.ndjson` does NOT report `"search depth exhausted"`.
       - S2: `good/perf/let-fold.ndjson` DECLINEs (2) cleanly under both `alpha` and `proj`
             via cumulative file emission bound (no timeout/hang).
       - S3: `good/perf/proj-stuck-struct.ndjson` DECLINEs (2) cleanly under both `alpha`
             and `proj` via step bound (no timeout/hang).
       - S4: Large accepted Arena files (`082_RBTree.id_spec`, `nat-log2-not-native`)
             continue to ACCEPT (0) under the work bounds.
  5. Formal `#print axioms` audit on `ArenaProjNDJSON` as-written/literal lemmas and all
     theorems + controls in `ProjAsWrittenSoundness`: strictly standard Lean axioms
     (`propext`, `Classical.choice`, `Quot.sound`), zero `sorryAx`.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --workdir    Work directory; default: a fresh temporary directory, removed afterwards.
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

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
    "LeanLogic.module": (GSLT_MODULE, "b924680cb98c07adc7118f09527a430234f2509c828c5744ff775b23eacf7158"),
}
PINNED_013_SHA = "4368d1189e8d4b9f1d26aec79856d3700d74b73d67d4693ee4454d87a1289688"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AUDIT_THEOREMS = [
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.expandNatLits_closedN",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.expandNatLits_levelWF",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.expandNatLits_noLit",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.expandNatLits_of_noLit",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.resolveProjExprAsWritten_natBounded",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.resolveProjExprWithNat_eq_expandNatLits",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.natBlock_infos_mem",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.natLiteralsReady_of_admittedNatBlock",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.SpecAsWrittenTr.deterministic",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.SpecAsWrittenTr.natLit_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.SpecAsWrittenTr.allLetObligations_typed",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.specAsWrittenTr_of_letObligations_and_natReady",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.specRawExpr_asWrittenTr",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.shipped_mmb_replay_proj_asWritten_trust_theorem",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.shipped_mmb_replay_proj_asWritten_end_to_end",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.Controls.positive_control_let_proj_natLit",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.Controls.negative_control_illTyped_unused_let",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.Controls.negative_control_natLit_without_prelude_nat",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.Controls.negative_control_natLit_above_bound",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.Controls.negative_control_forged_natLit_mismatch",
    "Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness.Controls.negative_control_prop_proj_refused",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_stock_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    raise SystemExit(f"Could not find {name} on PATH (stock mm0-c and mm0-rs from the MM0 repository)")


def lake_env_cmd() -> list[str]:
    """`GATE_LEAN_PATH`, when set, runs `lean` with that `LEAN_PATH` instead of `lake env`."""
    override = os.environ.get("GATE_LEAN_PATH")
    if override:
        return ["env", f"LEAN_PATH={override}"]
    pkgs = LEAN / "tcalc-packages.json"
    if pkgs.exists():
        return ["lake", "env", f"--packages={pkgs}"]
    return ["lake", "env"]


def run(*cmd, cwd=None, stdin=None, expect_code=0, expect_text=None, env=None, timeout=120):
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


def join_proj_spec(spec_text: str, joined_proj_text: str) -> str:
    assert spec_text.count('import "proj.mm0";') == 1
    return spec_text.replace('import "proj.mm0";', joined_proj_text)


def load_prefix_through_inducts(ndjson_path: Path, n_inducts: int) -> list[dict]:
    out = []
    seen = 0
    for line in ndjson_path.read_text(encoding="utf-8").splitlines():
        obj = json.loads(line)
        out.append(obj)
        if "inductive" in obj:
            seen += 1
            if seen == n_inducts:
                break
    assert seen == n_inducts, f"Expected {n_inducts} inductives in {ndjson_path}, found {seen}"
    return out


class NDJSONBuilder:
    def __init__(self, prefix_recs: list[dict]):
        self.recs = list(prefix_recs)
        self.names: dict[str, int] = {}
        self.id_to_name: dict[int, str] = {0: ""}
        self.max_in = 0
        self.max_il = 0
        self.max_ie = -1
        for obj in self.recs:
            if "in" in obj:
                idx = obj["in"]
                self.max_in = max(self.max_in, idx)
                if "str" in obj:
                    pre = self.id_to_name.get(obj["str"]["pre"], "")
                    full = (pre + "." if pre else "") + obj["str"]["str"]
                    self.id_to_name[idx] = full
                    self.names[full] = idx
            if "il" in obj:
                self.max_il = max(self.max_il, obj["il"])
            if "ie" in obj:
                self.max_ie = max(self.max_ie, obj["ie"])

    def name(self, dotted: str) -> int:
        if dotted in self.names:
            return self.names[dotted]
        cur_id = 0
        cur_path = ""
        for p in dotted.split("."):
            cur_path = f"{cur_path}.{p}" if cur_path else p
            if cur_path in self.names:
                cur_id = self.names[cur_path]
            else:
                self.max_in += 1
                self.recs.append({"in": self.max_in, "str": {"pre": cur_id, "str": p}})
                self.id_to_name[self.max_in] = cur_path
                self.names[cur_path] = self.max_in
                cur_id = self.max_in
        return cur_id

    def level_succ(self, base: int) -> int:
        self.max_il += 1
        self.recs.append({"il": self.max_il, "succ": base})
        return self.max_il

    def expr(self, body: dict) -> int:
        self.max_ie += 1
        rec = {"ie": self.max_ie}
        rec.update(body)
        self.recs.append(rec)
        return self.max_ie

    def bvar(self, i: int) -> int:
        return self.expr({"bvar": i})

    def sort(self, lvl: int) -> int:
        return self.expr({"sort": lvl})

    def const(self, nm: str, us: list[int] | None = None) -> int:
        return self.expr({"const": {"name": self.name(nm), "us": us or []}})

    def app(self, fn: int, arg: int) -> int:
        return self.expr({"app": {"fn": fn, "arg": arg}})

    def appN(self, fn: int, args: list[int]) -> int:
        cur = fn
        for a in args:
            cur = self.app(cur, a)
        return cur

    def letE(self, nm: str, ty: int, val: int, body: int, nondep: bool = False) -> int:
        return self.expr({
            "letE": {
                "name": self.name(nm),
                "type": ty,
                "value": val,
                "body": body,
                "nondep": nondep,
            }
        })

    def proj(self, type_name: str, idx: int, struct_e: int) -> int:
        return self.expr({
            "proj": {"typeName": self.name(type_name), "idx": idx, "struct": struct_e}
        })

    def natVal(self, val: int) -> int:
        return self.expr({"natVal": str(val)})

    def add_axiom(self, nm: str, ty: int, lps: list[str] | None = None):
        self.recs.append({
            "axiom": {
                "name": self.name(nm),
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "isUnsafe": False,
            }
        })

    def add_def(self, nm: str, ty: int, val: int, lps: list[str] | None = None):
        nid = self.name(nm)
        self.recs.append({
            "def": {
                "name": nid,
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "value": val,
                "hints": "abbrev",
                "safety": "safe",
                "all": [nid],
            }
        })

    def add_thm(self, nm: str, ty: int, val: int, lps: list[str] | None = None):
        nid = self.name(nm)
        self.recs.append({
            "thm": {
                "name": nid,
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "value": val,
                "all": [nid],
            }
        })

    def write(self, path: Path) -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            "\n".join(json.dumps(r, separators=(",", ":")) for r in self.recs) + "\n",
            encoding="utf-8",
        )
        return path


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
        work_tmp = tempfile.TemporaryDirectory(prefix="check_as_written_11_")
        args.workdir = Path(work_tmp.name)

    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    assert ARENA_BIN.exists(), f"Missing {ARENA_BIN}; build arenaMM0 first"

    env = dict(os.environ)
    mm0_bin_dir = str(Path(mm0_c).parent)
    if mm0_bin_dir not in env.get("PATH", "").split(":"):
        env["PATH"] = mm0_bin_dir + ":" + env.get("PATH", "")

    work = args.workdir.resolve()
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)

    # 1. Pinned SHA-256 verification
    print("=== 1. Pinned SHA-256 check ===")
    for label, (path, expected) in PINNED_SHAS.items():
        actual = sha256_file(path)
        assert actual == expected, f"SHA mismatch on {label}: got {actual}, expected {expected}"
        print(f"  PIN OK  {label:18s} {actual}")

    suite_root = extract_suite(args.suite.resolve(), work)
    by_rel = find_suite_files(suite_root)
    sha013 = sha256_file(by_rel["good/tutorial/013_thmProof.ndjson"])
    assert sha013 == PINNED_013_SHA, f"013 SHA mismatch: {sha013}"
    print(f"  PIN OK  {'013_thmProof':18s} {sha013}")

    joined_proj = run(mm0_rs, "join", "proj.mm0", cwd=HERE, env=env).stdout
    alpha_base = work / "alpha_base.mmb"
    proj_base = work / "proj_base.mmb"
    run(mm0_rs, "compile", HERE / "alpha.mm0", alpha_base, env=env)
    run(mm0_rs, "compile", HERE / "proj.mm0", proj_base, env=env)

    # 2. Combined positive as-written `letE` + `.proj` + `.lit (.natVal _)` control
    print("\n=== 2. Combined `letE` + `.proj` + `.lit (.natVal _)` positive control ===")
    eq_nat_ofnat_prefix = load_prefix_through_inducts(
        by_rel["good/bugs/nat-log2-not-native.ndjson"], 3
    )  # Eq, Nat, OfNat

    b = NDJSONBuilder(eq_nat_ofnat_prefix)
    l1 = b.level_succ(0)
    eNat = b.const("Nat")
    e3 = b.natVal(3)
    e5 = b.natVal(5)
    eOfNatTy = b.appN(b.const("OfNat", [0]), [eNat, e3])
    eOfNatMk = b.appN(b.const("OfNat.mk", [0]), [eNat, e3, e5])
    eLetProj = b.letE("o", eOfNatTy, eOfNatMk, b.proj("OfNat", 0, b.bvar(0)))
    b.add_def("let_proj_lit_val", eNat, eLetProj)
    eEqTy = b.appN(b.const("Eq", [l1]), [eNat, eLetProj, e5])
    eEqPrf = b.appN(b.const("Eq.refl", [l1]), [eNat, e5])
    b.add_thm("let_proj_lit_eq", eEqTy, eEqPrf)
    pos_ndjson = b.write(work / "pos_let_proj_lit.ndjson")

    vdir = work / "pos_verify"
    t0 = time.perf_counter()
    run(ARENA_BIN, "--verify-mmb", proj_base, pos_ndjson, vdir, expect_code=0, expect_text="ACCEPT:", env=env)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    pos_mmb = vdir / "out.mmb"

    ind_mm0 = work / "pos_indep.mm0"
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--proj", "--import", "proj.mm0", "--mmb", pos_mmb, pos_ndjson, ind_mm0,
        cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env,
    )
    run(mm0_c, pos_mmb, stdin=join_proj_spec(ind_mm0.read_text(encoding="utf-8"), joined_proj), expect_code=0, env=env)
    run(ARENA_BIN, "--proj", "--check-license", pos_mmb, pos_ndjson, expect_code=0, expect_text="ACCEPT: LICENSE OK", env=env)
    run(ARENA_BIN, "--proj", "--replay-claims", pos_mmb, pos_ndjson, expect_code=0, expect_text="VERIFIED:", env=env)

    det1 = work / "pos_det1.mmb"
    det2 = work / "pos_det2.mmb"
    run(ARENA_BIN, "--prove-mmb", proj_base, pos_ndjson, det1, expect_code=0, expect_text="EMITTED:", env=env)
    run(ARENA_BIN, "--prove-mmb", proj_base, pos_ndjson, det2, expect_code=0, expect_text="EMITTED:", env=env)
    assert det1.read_bytes() == det2.read_bytes() == pos_mmb.read_bytes(), "Non-deterministic MMB on combined let+proj+lit"
    print(f"  PASS combined let+proj+lit end-to-end  mmb={pos_mmb.stat().st_size} B  {dt_ms:.1f} ms")

    # Direct Lean decoder check: verify `asWritten` keeps .letE, .proj, and .lit (.natVal _) verbatim!
    decoder_check_src = f"""
import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.Lean.Spec

partial def hasLet : Expr → Bool
  | .letE _ _ _ => true
  | .app f a => hasLet f || hasLet a
  | .lam t b => hasLet t || hasLet b
  | .forallE t b => hasLet t || hasLet b
  | .proj _ _ s => hasLet s
  | _ => false

partial def hasProj : Expr → Bool
  | .proj _ _ _ => true
  | .app f a => hasProj f || hasProj a
  | .lam t b => hasProj t || hasProj b
  | .forallE t b => hasProj t || hasProj b
  | .letE t v b => hasProj t || hasProj v || hasProj b
  | _ => false

partial def hasNatLit : Expr → Bool
  | .lit (.natVal _) => true
  | .app f a => hasNatLit f || hasNatLit a
  | .lam t b => hasNatLit t || hasNatLit b
  | .forallE t b => hasNatLit t || hasNatLit b
  | .letE t v b => hasNatLit t || hasNatLit v || hasNatLit b
  | .proj _ _ s => hasNatLit s
  | _ => false

def main : IO Unit := do
  let bytes ← IO.FS.readBinFile {json.dumps(str(pos_ndjson))}
  match decodeProjBytes bytes with
  | .rejected e => throw <| IO.userError s!"decodeProjBytes rejected: {{e}}"
  | .declined r => throw <| IO.userError s!"decodeProjBytes declined: {{r}}"
  | .ok exp =>
    let decls := exp.decls
    if !projDeclsHasNat decls then
      throw <| IO.userError "projDeclsHasNat was false"
    let mut sawDef := false
    let mut sawThm := false
    for decl in decls do
      match decl with
      | .defn d =>
        if d.name == `let_proj_lit_val then
          sawDef := true
          let raw := d.rawValue.asWritten
          if !(hasLet raw && hasProj raw && hasNatLit raw) then
            throw <| IO.userError "def rawValue.asWritten lost let/proj/natLit"
          if specZeta (expandNatLits raw) != d.value then
            throw <| IO.userError "def specZeta (expandNatLits asWritten) != value"
      | .thm d =>
        if d.name == `let_proj_lit_eq then
          sawThm := true
          let rawT := d.rawType.asWritten
          let rawV := d.rawValue.asWritten
          if !(hasLet rawT && hasProj rawT && hasNatLit rawT) then
            throw <| IO.userError "thm rawType.asWritten lost let/proj/natLit"
          if !hasNatLit rawV then
            throw <| IO.userError "thm rawValue.asWritten lost natLit"
          if specZeta (expandNatLits rawT) != d.type then
            throw <| IO.userError "thm specZeta (expandNatLits rawType) != type"
          if specZeta (expandNatLits rawV) != d.value then
            throw <| IO.userError "thm specZeta (expandNatLits rawValue) != value"
      | _ => pure ()
    if !(sawDef && sawThm) then
      throw <| IO.userError "missing expected declarations"
    IO.println "DECODER_AS_WRITTEN_OK"
"""
    decoder_lean = work / "check_decoder_as_written.lean"
    decoder_lean.write_text(decoder_check_src, encoding="utf-8")
    run(
        *lake_env_cmd(), "lean", "--run", decoder_lean,
        cwd=LEAN, expect_code=0, expect_text="DECODER_AS_WRITTEN_OK", env=env,
    )
    print("  PASS Lean decodeProjBytes preserves .letE + .proj + .lit (.natVal _) verbatim in asWritten")

    # 3. Combined negative runtime controls (N1-N4)
    print("\n=== 3. Combined negative runtime controls (N1-N4) ===")

    # N1: ill-typed UNUSED let alongside .proj + .lit (.natVal _)
    b = NDJSONBuilder(eq_nat_ofnat_prefix)
    eNat = b.const("Nat")
    eProp = b.sort(0)
    e3 = b.natVal(3)
    e5 = b.natVal(5)
    eOfNatTy = b.appN(b.const("OfNat", [0]), [eNat, e3])
    eOfNatMk = b.appN(b.const("OfNat.mk", [0]), [eNat, e3, e5])
    eGood = b.letE("o", eOfNatTy, eOfNatMk, b.proj("OfNat", 0, b.bvar(0)))
    eBadUnused = b.letE("unusedBad", eNat, eProp, eGood)
    b.add_def("bad_unused_let_proj_lit", eNat, eBadUnused)
    n1_ndjson = b.write(work / "n1_unused_bad_let.ndjson")
    run(ARENA_BIN, "--verify-mmb", proj_base, n1_ndjson, work / "n1_out", expect_code=2, expect_text="DECLINE:", env=env)
    print("  N1 PASS  ill-typed unused let + proj + natLit -> DECLINE (2)")

    # N2: .lit (.natVal 1) + let + proj WITHOUT admitted Nat inductive (fake axiom Nat : Type)
    prod_and_eq_prefix = load_prefix_through_inducts(
        by_rel["good/tutorial/112_structEta.ndjson"], 3
    )  # Prod, And, Eq
    b = NDJSONBuilder(prod_and_eq_prefix)
    l1 = b.level_succ(0)
    eType0 = b.sort(l1)
    b.add_axiom("Nat", eType0)
    eNat = b.const("Nat")
    eProdNN = b.appN(b.const("Prod", [0, 0]), [eNat, eNat])
    eMk = b.appN(b.const("Prod.mk", [0, 0]), [eNat, eNat, b.natVal(1), b.natVal(2)])
    b.add_def("no_nat_induct", eNat, b.letE("p", eProdNN, eMk, b.proj("Prod", 1, b.bvar(0))))
    n2_ndjson = b.write(work / "n2_no_nat_induct.ndjson")
    run(ARENA_BIN, "--verify-mmb", proj_base, n2_ndjson, work / "n2_out", expect_code=2, expect_text="DECLINE:", env=env)
    print("  N2 PASS  natVal + let + proj without admitted Nat inductive -> DECLINE (2)")

    # N3: .lit (.natVal 65) above unary cap inside let + proj
    b = NDJSONBuilder(eq_nat_ofnat_prefix)
    eNat = b.const("Nat")
    e65 = b.natVal(65)
    eOfNatTy = b.appN(b.const("OfNat", [0]), [eNat, e65])
    eOfNatMk = b.appN(b.const("OfNat.mk", [0]), [eNat, e65, e65])
    b.add_def("over_cap", eNat, b.letE("o", eOfNatTy, eOfNatMk, b.proj("OfNat", 0, b.bvar(0))))
    n3_ndjson = b.write(work / "n3_over_cap.ndjson")
    run(
        ARENA_BIN, "--verify-mmb", proj_base, n3_ndjson, work / "n3_out",
        expect_code=2, expect_text="Nat literal too large", env=env,
    )
    print("  N3 PASS  natVal 65 inside let + proj -> DECLINE (2) (Nat literal too large)")

    # N4: wrong literal equality `Eq Nat (let o := OfNat.mk Nat 3 5; o.0) 6 := Eq.refl Nat 5`
    b = NDJSONBuilder(eq_nat_ofnat_prefix)
    l1 = b.level_succ(0)
    eNat = b.const("Nat")
    e3 = b.natVal(3)
    e5 = b.natVal(5)
    e6 = b.natVal(6)
    eOfNatTy = b.appN(b.const("OfNat", [0]), [eNat, e3])
    eOfNatMk = b.appN(b.const("OfNat.mk", [0]), [eNat, e3, e5])
    eLetProj = b.letE("o", eOfNatTy, eOfNatMk, b.proj("OfNat", 0, b.bvar(0)))
    b.add_thm(
        "wrong_lit_eq",
        b.appN(b.const("Eq", [l1]), [eNat, eLetProj, e6]),
        b.appN(b.const("Eq.refl", [l1]), [eNat, e5]),
    )
    n4_ndjson = b.write(work / "n4_wrong_lit_eq.ndjson")
    run(ARENA_BIN, "--verify-mmb", proj_base, n4_ndjson, work / "n4_out", expect_code=2, expect_text="DECLINE:", env=env)
    print("  N4 PASS  mismatched literal equality on let + proj + natLit -> DECLINE (2)")

    # 4. Depth-exhaustion reporting & bounded perf controls (S1-S4)
    print("\n=== 4. Depth-exhaustion reporting & bounded perf controls (S1-S4) ===")

    # S1a: church-numerals under default (`alpha`) & forced `--proj`
    p_church = by_rel["good/perf/church-numerals.ndjson"]
    t0 = time.perf_counter()
    run(
        ARENA_BIN, "--verify-mmb", alpha_base, p_church, work / "s1_church_alpha",
        expect_code=2, expect_text="search fuel exhausted", env=env, timeout=30,
    )
    dt_ca = time.perf_counter() - t0
    t0 = time.perf_counter()
    run(
        ARENA_BIN, "--proj", "--verify-mmb", proj_base, p_church, work / "s1_church_proj",
        expect_code=2, expect_text="search depth exhausted", env=env, timeout=30,
    )
    dt_cp = time.perf_counter() - t0
    assert dt_ca < 10.0 and dt_cp < 10.0, f"church-numerals too slow: alpha={dt_ca:.2f}s proj={dt_cp:.2f}s"
    print(f"  S1a PASS church-numerals DECLINE (2): alpha={dt_ca:.2f}s, --proj={dt_cp:.2f}s ('search depth exhausted')")

    # S1b: bad/tutorial/002_badDef does NOT misreport depth exhaustion
    r_baddef = run(
        ARENA_BIN, "--proj", "--verify-mmb", proj_base, by_rel["bad/tutorial/002_badDef.ndjson"],
        work / "s1_baddef_proj", expect_code=2, expect_text="unequal universe levels", env=env, timeout=30,
    )
    assert "search depth exhausted" not in (r_baddef.stdout + r_baddef.stderr)
    print("  S1b PASS 002_badDef (--proj) reports 'unequal universe levels' (no false depth-exhausted tag)")

    # S2: let-fold (205 world hypotheses) cleanly declines under the Fork-A direct-hypothesis cap (200)
    # on `proj_base` (both default & --proj) and hits `derivation size budget exhausted` on `strlit_base`
    # once `wconj` bundles the 205 world facts.
    p_letfold = by_rel["good/perf/let-fold.ndjson"]
    for mode, flags, base, expect_msg in (
        ("default", [], proj_base, "exceeding direct hypothesis capacity 200"),
        ("--proj", ["--proj"], proj_base, "exceeding direct hypothesis capacity 200"),
        ("--strlit", ["--strlit"], HERE / "strlit_base.mmb", "derivation size budget exhausted"),
    ):
        t0 = time.perf_counter()
        run(
            ARENA_BIN, *flags, "--verify-mmb", base, p_letfold, work / f"s2_letfold_{mode.strip('-')}",
            expect_code=2, expect_text=expect_msg, env=env, timeout=45,
        )
        dt = time.perf_counter() - t0
        assert dt < 40.0, f"let-fold ({mode}) took {dt:.2f}s (expected < 40s)"
        print(f"  S2  PASS let-fold ({mode:8s}) bounded DECLINE (2) in {dt:.2f}s ({expect_msg!r})")

    # S3: proj-stuck-struct now ACCEPTS cleanly in BOTH default & --proj via lazy-delta projections;
    # explicit tight --budget and --max-emit-cmds verify bounded DECLINE reporting.
    p_stuck = by_rel["good/perf/proj-stuck-struct.ndjson"]
    for mode, flags, base in (
        ("default", [], proj_base),
        ("--proj", ["--proj"], proj_base),
    ):
        t0 = time.perf_counter()
        run(
            ARENA_BIN, *flags, "--verify-mmb", base, p_stuck, work / f"s3_stuck_{mode.strip('-')}",
            expect_code=0, expect_text="ACCEPT:", env=env, timeout=30,
        )
        dt = time.perf_counter() - t0
        assert dt < 25.0, f"proj-stuck-struct ({mode}) took {dt:.2f}s (expected < 25s)"
        print(f"  S3  PASS proj-stuck-struct ({mode:7s}) ACCEPT (0) in {dt:.2f}s")
    run(
        ARENA_BIN, "--proj", "--verify-mmb", "--budget", "5000", proj_base,
        by_rel["good/bugs/nat-log2-not-native.ndjson"], work / "s3_budget_cap",
        expect_code=2, expect_text="step limit reached", env=env, timeout=30,
    )
    run(
        ARENA_BIN, "--proj", "--verify-mmb", "--max-emit-cmds", "100000", proj_base,
        by_rel["good/tutorial/082_RBTree.id_spec.ndjson"], work / "s3_emit_cap",
        expect_code=2, expect_text="file emission limit", env=env, timeout=30,
    )
    print("  S3b PASS explicit --budget 5000 ('step limit reached') and --max-emit-cmds 100000 ('file emission limit')")

    # S4: Large accepted Arena files stay green under work bounds
    for label, rel in (
        ("082_RBTree.id_spec", "good/tutorial/082_RBTree.id_spec.ndjson"),
        ("nat-log2-not-native", "good/bugs/nat-log2-not-native.ndjson"),
    ):
        t0 = time.perf_counter()
        run(
            ARENA_BIN, "--proj", "--verify-mmb", proj_base, by_rel[rel], work / f"s4_{label}",
            expect_code=0, expect_text="ACCEPT:", env=env, timeout=60,
        )
        dt = time.perf_counter() - t0
        print(f"  S4  PASS {label:22s} ACCEPT (0) under --proj work bounds in {dt:.2f}s")

    # 5. Formal `#print axioms` audit
    print("\n=== 5. Formal `#print axioms` audit ===")
    audit_src = (
        "import Mettapedia.Languages.MM0.LeanLogic.ProjAsWrittenSoundness\n"
        + "".join(f"#print axioms {t}\n" for t in AUDIT_THEOREMS)
    )
    r_ax = run(*lake_env_cmd(), "lean", "--stdin", cwd=LEAN, stdin=audit_src, expect_code=0, env=env)
    combined_ax = r_ax.stdout + r_ax.stderr
    for t in AUDIT_THEOREMS:
        m = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", combined_ax)
        if not m:
            if f"'{t}' does not depend on any axioms" in combined_ax:
                axs: set[str] = set()
            else:
                raise SystemExit(f"Missing #print axioms output for {t}:\n{combined_ax}")
        else:
            axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
        bad = axs - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms on {t}: {bad}"
        print(f"  AXIOMS OK  {t.split('.')[-1]:54s} {sorted(axs)}")

    print("\nALL UNIFIED AS-WRITTEN `let` + `proj` + `lit` & PERF-BOUND GATE CHECKS PASSED!")


if __name__ == "__main__":
    main()
