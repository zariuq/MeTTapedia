#!/usr/bin/env python3
"""Verification gate for self-certifying extended Nat literal operations (`natops.mm0`, B3).

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`,
     `natlit.mm0`, `natlit_base.mmb`, `conj.mm0`, `strlit.mm0`, `strlit_base.mmb`,
     `LeanLogic.module`, and `013_thmProof.ndjson`; byte-level match of
     `mm0-rs join natops.mm0` with `natops_base.mmb` (15 sorts, 114 terms, 0 defs,
     242 axioms) under stock `mm0-c`; and base-convention check (no base sort,
     term, def, or axiom name starts with `_`).
  2. Formal `#print axioms`, zero-`sorry`, zero-`native_decide`, and forbidden-import
     audit on `NatOpsSpecTables`, `CompactNatOpsSemantics`, and `CompactNatOpsSoundness`
     (including `natOps_axioms_sound`, `shipped_mmb_replay_compact_natOps_end_to_end`,
     and all 4 formal negative controls): strictly standard Lean axioms
     (`propext`, `Classical.choice`, `Quot.sound`).
  3. Real Arena exports on `natops_base.mmb`:
       - `good/bugs/nat-shift-huge.ndjson` -> ACCEPT (0), deterministic `--prove-mmb`,
         `NAT_CERT Nat.shiftRight`, independent `arena_statements.lean --natops` +
         stock `mm0-c`, `--check-license`, `--replay-claims`;
       - `good/bugs/nat-log2-not-native.ndjson` -> ACCEPT (0), 0 `NAT_CERT Nat.log2`;
       - `good/bugs/str-lit-utf8.ndjson` -> ACCEPT (0), `STR_CERT isStrLit`, `wconj`;
       - `bad/bugs/str-lit-utf8-bad.ndjson` -> DECLINE (2).
  4. All 10 real Prelude B3 operations + edge cases (`Nat.div`, `Nat.modCore`,
     `Nat.mod`, `Nat.gcd`, `Nat.log2`, `Nat.bitwise`, `Nat.land`, `Nat.lor`,
     `Nat.xor`, `Nat.shiftRight`), every fixture refereed by official `leanchecker`.
  5. Renamed copies (`MyDiv`..`MyShr`), refereed by official `leanchecker`, proving
     semantic certification does not depend on Prelude names.
  6. 4096-bit fast decline naming `4096 bits`.
  7. Right-name wrong-body controls (`Nat.div`/`Nat.log2`/`Nat.xor`/`Nat.shiftRight`
     defined as constant `0`): valid `= 0` theorem accepts with 0 cert for wrong-body
     ops; bogus `Nat.div 10 2 = 5` is rejected by referee and declined by `--natops`.
  8. Forged certificate world-hypothesis negative controls (all 12 new predicates,
     direct and inside `wconj`) refused by `--check-license`, `--replay-claims`,
     and stock `mm0-c`; forged pure arithmetic (`bDivMod`, `bGcd`, `bShrHuge`)
     refused by stock `mm0-rs`.
  9. Base-layer isolation (`--strlit` vs `natops_base.mmb`, `--natops` vs
     `strlit_base.mmb`) and tampered-MMB refusal.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --fixtures   Directory with the B3 Nat-operation exports `test_div_mod_log2_shr.ndjson`,
               `test_gcd.ndjson`, `test_bitwise.ndjson` and `test_natops_renamed_small.ndjson`:
               lean4export 3.1.0 exports (Lean 4.36) of small Lean files that state and prove
               facts about `Nat.div`, `Nat.modCore`, `Nat.mod`, `Nat.log2`, `Nat.shiftRight`,
               `Nat.gcd`, `Nat.bitwise`, `Nat.land`, `Nat.lor`, `Nat.xor`, and about renamed
               copies of these definitions (`MyDiv` .. `MyShr`).
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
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

NATOPS_TIMEOUT_S = 1200

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
    "natlit.mm0": (HERE / "natlit.mm0", "2b93ac63d33607995aa5a52eb909fa3d7050adf6026d706331787d15e99c44ea"),
    "natlit_base.mmb": (HERE / "natlit_base.mmb", "fcdf3b42a3742b9c1457fefb8d953e5f5511d88bfc63a6259594315da85384ff"),
    "conj.mm0": (HERE / "conj.mm0", "7d3aa839735b2e6e443dd22b29635d076fb03560abc9753f777ad429a7c93d1c"),
    "strlit.mm0": (HERE / "strlit.mm0", "068d2748964cceea18289d7df87261f6b6f886fd1514c2dcb662e8448c55dc84"),
    "strlit_base.mmb": (HERE / "strlit_base.mmb", "a08ea1845a62918187124342b54e1e95c76dca9dbec349547a845305795cd382"),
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
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement",
    "Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSemantics",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness",
]

AUDIT_THEOREMS = [
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel.decodeNameLabel_encodeNameLabel",
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel.encodeNameLabel_injective",
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel.encodeNameLabel_ne_prop",
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel.encodeNameLabel_ne_let",
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel.encodeNameLabel_prop_ne_let",
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel.encodeNameLabel_prop_inj",
    "Mettapedia.Languages.MM0.LeanLogic.NameLabel.encodeNameLabel_let_inj",
    "Mettapedia.Languages.MM0.LeanLogic.ArenaStatement.mm0Label_injective",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.baseVocab_no_leading_underscore",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.encodeNameLabel_disjoint_baseVocab",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.encodeNameLabel_prop_disjoint_baseVocab",
    "Mettapedia.Languages.MM0.LeanLogic.ProjStatement.encodeNameLabel_let_disjoint_baseVocab",
    "Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables.leanNatOpsTheory_verified",
    "Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables.leanNatOpsTheory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables.leanNatOpsTheory_extends_leanStrLit",
    "Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables.leanNatOpsTheory_extends_leanNatLit",
    "Mettapedia.Languages.MM0.LeanLogic.NatOpsSpecTables.leanNatOpsTheory_extends_leanProj",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness.natOps_axioms_sound",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness.shipped_mmb_replay_compact_natOps_end_to_end",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness.forged_natOps_cert_not_licensed",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness.forged_wconj_natOps_cert_not_licensed",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness.shr_log2_boundary_nonzero",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatOpsSoundness.div_mod_rem_eq_divisor_false",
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


def run(*cmd, cwd=None, stdin=None, expect_code=0, expect_text=None, env=None, timeout=NATOPS_TIMEOUT_S):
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


def join_natops_spec(spec_text: str, joined_natops_text: str) -> str:
    assert spec_text.count('import "natops.mm0";') == 1
    return spec_text.replace('import "natops.mm0";', joined_natops_text)


def load_records(ndjson_path: Path) -> list[dict]:
    return [json.loads(line) for line in ndjson_path.read_text(encoding="utf-8").splitlines() if line.strip()]


def load_prefix_through_inducts(ndjson_path: Path, n_inducts: int) -> list[dict]:
    out = []
    seen = 0
    for obj in load_records(ndjson_path):
        out.append(obj)
        if "inductive" in obj:
            seen += 1
            if seen == n_inducts:
                break
    assert seen == n_inducts, f"Expected {n_inducts} inductives in {ndjson_path}, found {seen}"
    return out


class NDJSONBuilder:
    def __init__(self, prefix_recs: list[dict]):
        self.recs = [json.loads(json.dumps(r)) for r in prefix_recs]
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
                elif "num" in obj:
                    pre = self.id_to_name.get(obj["num"]["pre"], "")
                    full = (pre + "." if pre else "") + str(obj["num"]["i"])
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

    def num_name(self, pre: str, i: int) -> int:
        key = f"{pre}.#{i}"
        if key in self.names:
            return self.names[key]
        pid = self.name(pre) if pre else 0
        self.max_in += 1
        self.recs.append({"in": self.max_in, "num": {"pre": pid, "i": i}})
        self.id_to_name[self.max_in] = key
        self.names[key] = self.max_in
        return self.max_in

    def add_def_id(self, nid: int, ty: int, val: int, lps: list[str] | None = None, hints: str = "abbrev"):
        self.recs.append({
            "def": {
                "name": nid,
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "value": val,
                "hints": hints,
                "safety": "safe",
                "all": [nid],
            }
        })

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

    def lam(self, nm: str, ty: int, body: int, bi: str = "default") -> int:
        return self.expr({
            "lam": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": bi}
        })

    def forallE(self, nm: str, ty: int, body: int, bi: str = "default") -> int:
        return self.expr({
            "forallE": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": bi}
        })

    def arrow(self, a: int, b: int) -> int:
        return self.forallE("_", a, b)

    def natVal(self, val: int) -> int:
        return self.expr({"natVal": str(val)})

    def eq_expr(self, lvl: int, ty: int, lhs: int, rhs: int) -> int:
        return self.appN(self.const("Eq", [lvl]), [ty, lhs, rhs])

    def eq_refl(self, lvl: int, ty: int, val: int) -> int:
        return self.appN(self.const("Eq.refl", [lvl]), [ty, val])

    def add_def(self, nm: str, ty: int, val: int, lps: list[str] | None = None, hints: str = "abbrev"):
        nid = self.name(nm)
        self.recs.append({
            "def": {
                "name": nid,
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "value": val,
                "hints": hints,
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
        path.write_text("\n".join(json.dumps(r, separators=(",", ":")) for r in self.recs) + "\n", encoding="utf-8")
        return path


def verify_accept_full(env, mm0_c: str, natops_base: Path, joined_natops: str,
                       ndjson: Path, work: Path, tag: str,
                       expect_nat_certs: list[str] | None = None,
                       forbid_nat_certs: list[str] | None = None,
                       expect_str_cert: bool = False,
                       check_determinism: bool = False,
                       extra_flags: list[str] | None = None,
                       expect_wconj_in_spec: bool | None = None,
                       timeout: int = NATOPS_TIMEOUT_S) -> tuple[str, Path, Path]:
    vdir = work / f"verify_{tag}"
    flags = list(extra_flags or [])
    t0 = time.monotonic()
    proc = run(ARENA_BIN, "--natops", "--verify-mmb", *flags, natops_base, ndjson, vdir,
               env=env, expect_code=0, expect_text="ACCEPT:", timeout=timeout)
    dt = time.monotonic() - t0
    out = proc.stdout + proc.stderr
    for cname in (expect_nat_certs or []):
        assert f"NAT_CERT\t{cname}\t" in out, f"[{tag}] expected NAT_CERT {cname} in output:\n{out}"
    for cname in (forbid_nat_certs or []):
        assert f"NAT_CERT\t{cname}\t" not in out, f"[{tag}] unexpected NAT_CERT {cname} in output:\n{out}"
    if expect_str_cert:
        assert "STR_CERT\tisStrLit\t" in out, f"[{tag}] expected STR_CERT isStrLit in output:\n{out}"

    mmb = vdir / "out.mmb"
    assert mmb.exists() and mmb.stat().st_size > 0

    indep_mm0 = work / f"indep_{tag}.mm0"
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--natops", "--import", "natops.mm0", "--mmb", mmb, ndjson, indep_mm0,
        cwd=LEAN, env=env, expect_code=0, expect_text="ACCEPT:", timeout=timeout)
    spec_text = indep_mm0.read_text(encoding="utf-8")
    if expect_wconj_in_spec is True:
        assert "(wconj " in spec_text, f"[{tag}] expected wconj in independent statements!"
    elif expect_wconj_in_spec is False:
        assert "(wconj " not in spec_text, f"[{tag}] unexpected wconj in independent statements!"
    full_spec = join_natops_spec(spec_text, joined_natops)
    run(mm0_c, mmb, stdin=full_spec, env=env, expect_code=0, timeout=timeout)

    run(ARENA_BIN, "--natops", "--check-license", mmb, ndjson,
        env=env, expect_code=0, expect_text="ACCEPT: LICENSE OK", timeout=timeout)
    run(ARENA_BIN, "--natops", "--replay-claims", mmb, ndjson,
        env=env, expect_code=0, expect_text="VERIFIED:", timeout=timeout)

    if check_determinism:
        mmb2 = work / f"det_{tag}.mmb"
        run(ARENA_BIN, "--natops", "--prove-mmb", *flags, natops_base, ndjson, mmb2,
            env=env, expect_code=0, expect_text="EMITTED:", timeout=timeout)
        assert mmb.read_bytes() == mmb2.read_bytes(), f"[{tag}] nondeterministic MMB output!"
    print(f"  [OK] {tag}: ACCEPT ({mmb.stat().st_size} MMB bytes, {dt:.2f}s)")
    return out, mmb, indep_mm0


def check_base_convention(joined_natops: str) -> None:
    """Verify no sort, term, def, or axiom name in `joined_natops` starts with `_`."""
    decl_re = re.compile(
        r"^(?:(?:pure|strict|provable|free)\s+)*"
        r"(?:sort|term|def|axiom|theorem)\s+([A-Za-z0-9_]+)\b",
        re.M,
    )
    names = decl_re.findall(joined_natops)
    assert len(names) >= 15 + 114 + 242, f"Unexpectedly few base decls parsed: {len(names)}"
    bad = [nm for nm in names if nm.startswith("_")]
    assert not bad, f"Base-convention violation: names starting with '_': {bad}"
    print(f"[PASS] Base-convention check ({len(names)} base declarations, 0 starting with '_')")


def check_axioms_and_imports(env, work: Path) -> None:
    checked_files = [
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/NameLabel.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/NatOpsSpecTables.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/CompactNatOpsSemantics.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/CompactNatOpsSoundness.lean",
    ]
    for fp in checked_files:
        txt = fp.read_text(encoding="utf-8")
        for bad in FORBIDDEN_IMPORTS:
            assert bad not in txt, f"Forbidden import {bad!r} found in {fp.name}"
        stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        assert "sorry" not in stripped, f"Found 'sorry' in {fp.name}"
        assert "native_decide" not in stripped, f"Found 'native_decide' in {fp.name}"

    audit_file = work / "audit_compact_natops_14.lean"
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
    print(f"[PASS] #print axioms audit ({len(AUDIT_THEOREMS)} theorems, strictly standard axioms, 0 sorry)")


def first_theorem_label(mm0_text: str) -> str:
    m = re.search(r"^theorem\s+(\S+)\s+", mm0_text, re.M)
    assert m, f"No theorem label found in MM0 spec:\n{mm0_text[:400]}"
    return m.group(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", required=True, help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to")
    ap.add_argument("--fixtures", required=True,
                    help="directory with the B3 Nat-operation exports (see the module docstring)")
    ap.add_argument("--work", default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    args = ap.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_natops_14_")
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

    # 1. Pinned SHAs, `mm0-rs join natops.mm0` vs `natops_base.mmb`, and base-convention check.
    for lbl, (p, expected) in PINNED_SHAS.items():
        actual = sha256_file(p)
        assert actual == expected, f"Pinned SHA mismatch for {lbl}: {actual} != {expected}"
    p013 = HERE / "arena/013_thmProof.ndjson"
    if p013.exists():
        assert sha256_file(p013) == PINNED_013_SHA
    for req in ("natops.mm0", "natops_base.mmb"):
        assert (HERE / req).exists(), f"Missing {req}"
    assert (HERE / "natops.mm0").read_text(encoding="utf-8").startswith('import "strlit.mm0";\n')
    natops_base = HERE / "natops_base.mmb"
    strlit_base = HERE / "strlit_base.mmb"
    joined_natops = run(mm0_rs, "join", HERE / "natops.mm0", cwd=HERE, env=env, expect_code=0).stdout
    run(mm0_c, natops_base, stdin=joined_natops, env=env, expect_code=0)
    print("[PASS] Pinned SHAs intact (core..strlit_base); stock mm0-c accepts natops_base.mmb against mm0-rs join natops.mm0")
    check_base_convention(joined_natops)

    # 2. Formal `#print axioms`, zero-`sorry`, forbidden-import audit.
    check_axioms_and_imports(env, work)

    # 3. Real Arena `good/bugs/*` (3/3) and `bad/bugs/str-lit-utf8-bad.ndjson`.
    suite_root = extract_suite(Path(args.suite), work)
    suite = find_suite_files(suite_root)

    good_shift = suite["good/bugs/nat-shift-huge.ndjson"]
    good_log2_nonnat = suite["good/bugs/nat-log2-not-native.ndjson"]
    good_utf8 = suite["good/bugs/str-lit-utf8.ndjson"]
    bad_utf8 = suite["bad/bugs/str-lit-utf8-bad.ndjson"]
    referee_leanchecker(leanchecker, good_shift, expect_accept=True)
    referee_leanchecker(leanchecker, good_log2_nonnat, expect_accept=True)
    referee_leanchecker(leanchecker, good_utf8, expect_accept=True)
    referee_leanchecker(leanchecker, bad_utf8, expect_accept=False)

    _, shift_mmb, shift_indep = verify_accept_full(
        env, mm0_c, natops_base, joined_natops, good_shift, work, "arena_nat_shift_huge",
        expect_nat_certs=["Nat.shiftRight"], check_determinism=True,
    )
    verify_accept_full(
        env, mm0_c, natops_base, joined_natops, good_log2_nonnat, work, "arena_nat_log2_not_native",
        forbid_nat_certs=["Nat.log2"], check_determinism=True,
    )
    verify_accept_full(
        env, mm0_c, natops_base, joined_natops, good_utf8, work, "arena_str_lit_utf8",
        expect_str_cert=True, expect_wconj_in_spec=True,
    )
    run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, bad_utf8, work / "verify_str_lit_utf8_bad",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Real Arena good/bugs/* 3/3 ACCEPT (nat-shift-huge det + NAT_CERT, nat-log2-not-native 0 cert, str-lit-utf8 STR_CERT+wconj); bad DECLINE")

    # 4. All 10 real Prelude B3 ops + edge cases (refereed by official leanchecker).
    fixtures_dir = Path(args.fixtures)
    f_div = fixtures_dir / "test_div_mod_log2_shr.ndjson"
    f_gcd = fixtures_dir / "test_gcd.ndjson"
    f_bw = fixtures_dir / "test_bitwise.ndjson"
    f_ren = fixtures_dir / "test_natops_renamed_small.ndjson"
    for fp in (f_div, f_gcd, f_bw, f_ren):
        assert fp.exists(), f"Missing refereed B3 fixture: {fp}"
        referee_leanchecker(leanchecker, fp, expect_accept=True)

    verify_accept_full(
        env, mm0_c, natops_base, joined_natops, f_div, work, "prelude_div_mod_log2_shr",
        expect_nat_certs=["Nat.div", "Nat.modCore", "Nat.mod", "Nat.log2", "Nat.shiftRight"],
        check_determinism=True,
    )
    verify_accept_full(
        env, mm0_c, natops_base, joined_natops, f_gcd, work, "prelude_gcd",
        expect_nat_certs=["Nat.gcd"],
    )
    verify_accept_full(
        env, mm0_c, natops_base, joined_natops, f_bw, work, "prelude_bitwise",
        expect_nat_certs=["Nat.bitwise", "Nat.land", "Nat.lor", "Nat.xor"],
    )
    print("[PASS] All 10 real Prelude B3 ops + edge cases verified end-to-end (stock mm0-c + check-license + replay-claims)")

    # 5. Renamed copies (`MyDiv`..`MyShr`), proving name-independent certification.
    verify_accept_full(
        env, mm0_c, natops_base, joined_natops, f_ren, work, "renamed_my_natops",
        expect_nat_certs=["MyDiv", "MyModCore", "MyMod", "MyGcd", "MyLog2", "MyBitwise", "MyLand", "MyLor", "MyXor", "MyShr"],
    )
    print("[PASS] Renamed B3 ops (MyDiv..MyShr) certified & verified end-to-end")

    # 6. 4096-bit fast decline control naming `4096 bits`.
    b_4096 = NDJSONBuilder(load_records(f_div))
    u1_4 = b_4096.level_succ(0)
    nat_4 = b_4096.const("Nat")
    huge_a = b_4096.natVal(1 << 4096)
    three_e = b_4096.natVal(3)
    lhs_4 = b_4096.appN(b_4096.const("Nat.div"), [huge_a, three_e])
    rhs_4 = b_4096.natVal((1 << 4096) // 3)
    b_4096.add_thm("div4096", b_4096.eq_expr(u1_4, nat_4, lhs_4, rhs_4), b_4096.eq_refl(u1_4, nat_4, rhs_4))
    p_4096 = b_4096.write(work / "ctrl_4096_bits.ndjson")
    t0 = time.monotonic()
    run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, p_4096, work / "verify_4096_bits",
        env=env, expect_code=2, expect_text="4096 bits", timeout=60)
    dt_4096 = time.monotonic() - t0
    print(f"[PASS] 4096-bit fast decline ({dt_4096:.2f}s, names '4096 bits')")

    # 7. Right-name wrong-body controls (`Nat.div`, `Nat.log2`, `Nat.xor`, `Nat.shiftRight` := const 0).
    # Note: Lean's C++ kernel (`leanchecker`) dispatches `Nat.div`/`Nat.xor`/`Nat.shiftRight` by name
    # on literal arguments regardless of body, so we referee `Nat.log2` (non-native in C++ kernel)
    # plus symbolic `∀ a b, Nat.div a b = 0`, and verify our self-certifying `--natops` checker stays
    # strictly faithful to the actual definitions (accepting `= 0` with 0 certs, declining bogus `= 5`).
    prefix_eq_nat = load_prefix_through_inducts(good_utf8, 4)  # Eq, List, Array, Nat
    b_wb_log2 = NDJSONBuilder(prefix_eq_nat)
    u1_wl = b_wb_log2.level_succ(0)
    nat_wl = b_wb_log2.const("Nat")
    z0_wl = b_wb_log2.natVal(0)
    b_wb_log2.add_def("Nat.log2", b_wb_log2.arrow(nat_wl, nat_wl), b_wb_log2.lam("_", nat_wl, z0_wl))
    b_wb_log2.add_thm("wb_log2_0", b_wb_log2.eq_expr(u1_wl, nat_wl, b_wb_log2.app(b_wb_log2.const("Nat.log2"), b_wb_log2.natVal(100)), z0_wl),
                      b_wb_log2.eq_refl(u1_wl, nat_wl, z0_wl))
    p_wb_log2_ref = b_wb_log2.write(work / "ctrl_wrong_body_log2_ref.ndjson")
    referee_leanchecker(leanchecker, p_wb_log2_ref, expect_accept=True)

    b_wb = NDJSONBuilder(prefix_eq_nat)
    u1_w = b_wb.level_succ(0)
    nat_w = b_wb.const("Nat")
    z0_w = b_wb.natVal(0)
    b_wb.add_def("Nat.div", b_wb.arrow(nat_w, b_wb.arrow(nat_w, nat_w)),
                 b_wb.lam("_", nat_w, b_wb.lam("_", nat_w, z0_w)))
    b_wb.add_def("Nat.log2", b_wb.arrow(nat_w, nat_w), b_wb.lam("_", nat_w, z0_w))
    b_wb.add_def("Nat.xor", b_wb.arrow(nat_w, b_wb.arrow(nat_w, nat_w)),
                 b_wb.lam("_", nat_w, b_wb.lam("_", nat_w, z0_w)))
    b_wb.add_def("Nat.shiftRight", b_wb.arrow(nat_w, b_wb.arrow(nat_w, nat_w)),
                 b_wb.lam("_", nat_w, b_wb.lam("_", nat_w, z0_w)))
    b_wb.add_thm("wb_div_0", b_wb.eq_expr(u1_w, nat_w, b_wb.appN(b_wb.const("Nat.div"), [b_wb.natVal(10), b_wb.natVal(2)]), z0_w),
                 b_wb.eq_refl(u1_w, nat_w, z0_w))
    b_wb.add_thm("wb_log2_0", b_wb.eq_expr(u1_w, nat_w, b_wb.app(b_wb.const("Nat.log2"), b_wb.natVal(100)), z0_w),
                 b_wb.eq_refl(u1_w, nat_w, z0_w))
    b_wb.add_thm("wb_xor_0", b_wb.eq_expr(u1_w, nat_w, b_wb.appN(b_wb.const("Nat.xor"), [b_wb.natVal(7), b_wb.natVal(3)]), z0_w),
                 b_wb.eq_refl(u1_w, nat_w, z0_w))
    b_wb.add_thm("wb_shr_0", b_wb.eq_expr(u1_w, nat_w, b_wb.appN(b_wb.const("Nat.shiftRight"), [b_wb.natVal(16), b_wb.natVal(2)]), z0_w),
                 b_wb.eq_refl(u1_w, nat_w, z0_w))
    p_wb_ok = b_wb.write(work / "ctrl_wrong_body_ok.ndjson")
    verify_accept_full(
        env, mm0_c, natops_base, joined_natops, p_wb_ok, work, "wrong_body_ok",
        forbid_nat_certs=["Nat.div", "Nat.log2", "Nat.xor", "Nat.shiftRight"],
    )

    b_wb_bad = NDJSONBuilder(load_records(p_wb_ok))
    u1_wb = b_wb_bad.level_succ(0)
    nat_wb = b_wb_bad.const("Nat")
    five_wb = b_wb_bad.natVal(5)
    b_wb_bad.add_thm("wb_div_bogus",
                     b_wb_bad.eq_expr(u1_wb, nat_wb, b_wb_bad.appN(b_wb_bad.const("Nat.div"), [b_wb_bad.natVal(10), b_wb_bad.natVal(2)]), five_wb),
                     b_wb_bad.eq_refl(u1_wb, nat_wb, five_wb))
    p_wb_bad = b_wb_bad.write(work / "ctrl_wrong_body_bad.ndjson")
    run(ARENA_BIN, "--natops", "--verify-mmb", natops_base, p_wb_bad, work / "verify_wrong_body_bad",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Right-name wrong-body controls (0 cert on wrong-body Nat.div/log2/xor/shiftRight; bogus equality declined)")

    # 8. Forged certificate world-hypothesis negative controls (direct + inside wconj) & forged arithmetic.
    forged_dir = work / "forged"
    forged_dir.mkdir(parents=True, exist_ok=True)
    for fn in ("core.mm0", "alpha.mm0", "proj.mm0", "natlit.mm0", "conj.mm0", "strlit.mm0", "natops.mm0"):
        shutil.copy2(HERE / fn, forged_dir / fn)

    b_id = NDJSONBuilder([prefix_eq_nat[0]])
    b_id.add_def("idProp", b_id.sort(b_id.level_succ(0)), b_id.sort(0))
    id_ndjson = b_id.write(forged_dir / "id_prop.ndjson")
    id_spec = forged_dir / "id_prop_indep.mm0"
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--natops", "--import", "natops.mm0", id_ndjson, id_spec,
        cwd=LEAN, env=env, expect_code=0)
    id_spec_text = id_spec.read_text(encoding="utf-8")
    id_lbl = first_theorem_label(id_spec_text)
    id_joined = join_natops_spec(id_spec_text, joined_natops)

    forged_preds = [
        ("isBoolCond", "(isBoolCond E anon anon anon anon (univ base))"),
        ("isBoolBranch", "(isBoolBranch E anon anon anon anon (univ base) (univ base))"),
        ("isNatEager", "(isNatEager E anon (univ base))"),
        ("isNatDiv", "(isNatDiv E anon anon)"),
        ("isNatMod", "(isNatMod E anon anon)"),
        ("isNatGcd", "(isNatGcd E anon anon)"),
        ("isNatLog2", "(isNatLog2 E anon anon)"),
        ("isNatBitwise", "(isNatBitwise E anon anon anon anon anon)"),
        ("isNatLand", "(isNatLand E anon anon)"),
        ("isNatLor", "(isNatLor E anon anon)"),
        ("isNatXor", "(isNatXor E anon anon)"),
        ("isNatShr", "(isNatShr E anon anon)"),
    ]
    for pname, pexpr in forged_preds:
        # 8a. Direct forged hypothesis
        mm1 = forged_dir / f"forged_{pname}.mm1"
        mmb = forged_dir / f"forged_{pname}.mmb"
        mm1.write_text(
            'import "natops.mm0";\n'
            f"pub theorem {id_lbl} (E: world)\n"
            f"  (hForged: $ {pexpr} $):\n"
            "  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));\n",
            encoding="utf-8",
        )
        run(mm0_rs, "compile", mm1, mmb, cwd=forged_dir, env=env, expect_code=0)
        run(ARENA_BIN, "--natops", "--check-license", mmb, id_ndjson,
            env=env, expect_code=1, expect_text="unlicensed world hypothesis")
        run(ARENA_BIN, "--natops", "--replay-claims", mmb, id_ndjson,
            env=env, expect_code=1, expect_text="unlicensed world hypothesis")
        run(mm0_c, mmb, stdin=id_joined, env=env, expect_code="nonzero")

    # 8b. Forged certificate hidden inside `wconj`
    wmm1 = forged_dir / "forged_wconj_natops.mm1"
    wmmb = forged_dir / "forged_wconj_natops.mmb"
    wmm1.write_text(
        'import "natops.mm0";\n'
        f"pub theorem {id_lbl} (E: world)\n"
        "  (hBad: $ wconj (isNatDiv E anon anon) (isNatBitwise E anon anon anon anon anon) $):\n"
        "  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));\n",
        encoding="utf-8",
    )
    run(mm0_rs, "compile", wmm1, wmmb, cwd=forged_dir, env=env, expect_code=0)
    run(ARENA_BIN, "--natops", "--check-license", wmmb, id_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(ARENA_BIN, "--natops", "--replay-claims", wmmb, id_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(mm0_c, wmmb, stdin=id_joined, env=env, expect_code="nonzero")

    # 8c. Forged pure arithmetic claims (`bDivMod` r=b, wrong `bGcd`, `bShrHuge` k=e) refused by stock `mm0-rs`.
    bad_arith = [
        ("bDivMod_r_eq_b", "theorem bad_dm : $ bDivMod (bpos (pO p1)) (bpos (pO p1)) b0 (bpos (pO p1)) $ = '(bDivModPos (bMul0R) (bAdd0L) (bAdd0R));"),
        ("bGcd_wrong", "theorem bad_gcd : $ bGcd (bpos (pO p1)) (bpos (pI p1)) (bpos (pO p1)) $ = '(bGcd0L);"),
        ("bShrHuge_k_eq_e", "theorem bad_shr : $ bShr (bpos (pO p1)) (bpos p1) b0 $ = '(bShrHuge (bLog2_O bLog2_1 bSucc0) (bAdd0R));"),
    ]
    for btag, bstmt in bad_arith:
        bmm1 = forged_dir / f"forged_{btag}.mm1"
        bmm1.write_text('import "natops.mm0";\n' + bstmt + "\n", encoding="utf-8")
        run(mm0_rs, "compile", bmm1, forged_dir / f"forged_{btag}.mmb",
            cwd=forged_dir, env=env, expect_code="nonzero")
    print("[PASS] Forged world-hyp (all 12 new certs direct + wconj) & forged bDivMod/bGcd/bShrHuge arithmetic refused")

    # 9. Base-layer isolation & tampered MMB refusal.
    run(ARENA_BIN, "--strlit", "--verify-mmb", natops_base, good_shift, work / "verify_iso_strlit_natops",
        env=env, expect_code="nonzero")
    run(ARENA_BIN, "--natops", "--verify-mmb", strlit_base, good_shift, work / "verify_iso_natops_strlit",
        env=env, expect_code="nonzero")

    tampered = work / "tampered_shift.mmb"
    raw = bytearray(shift_mmb.read_bytes())
    raw[-17] ^= 0xFF
    tampered.write_bytes(raw)
    shift_joined = join_natops_spec(shift_indep.read_text(encoding="utf-8"), joined_natops)
    run(mm0_c, tampered, stdin=shift_joined, env=env, expect_code="nonzero")
    run(ARENA_BIN, "--natops", "--check-license", tampered, good_shift, env=env, expect_code=1)
    run(ARENA_BIN, "--natops", "--replay-claims", tampered, good_shift, env=env, expect_code=1)
    print("[PASS] Base-layer isolation (--strlit vs natops_base, --natops vs strlit_base) & tampered MMB refused")

    # 10. Uniform reversible injective mm0Label controls (colliding pairs, numeric components,
    #     base-keyword/symbol names, and shared corpus.tsv verification).
    b_lbl = NDJSONBuilder([prefix_eq_nat[0]])
    prop_l = b_lbl.sort(0)
    type0_l = b_lbl.sort(b_lbl.level_succ(0))
    for nm in ("Int.ofNat.inj", "Int.ofNat_inj", "eq", "theorem", "bDivMod", "natLit", "_leading"):
        b_lbl.add_def(nm, type0_l, prop_l)
    b_lbl.add_def_id(b_lbl.num_name("Foo", 1), type0_l, prop_l)
    b_lbl.add_def_id(b_lbl.num_name("Foo", 2), type0_l, prop_l)
    p_lbl = b_lbl.write(work / "ctrl_mm0label_injective.ndjson")
    referee_leanchecker(leanchecker, p_lbl, expect_accept=True)
    _, _, lbl_indep = verify_accept_full(
        env, mm0_c, natops_base, joined_natops, p_lbl, work, "mm0label_injective",
    )
    lbl_text = lbl_indep.read_text(encoding="utf-8")
    expected_labels = [
        "_dInt_dofNat_dinj",
        "_dInt_dofNat_uinj",
        "_deq",
        "_dtheorem",
        "_dbDivMod",
        "_dnatLit",
        "_d_uleading",
        "_dFoo_n1",
        "_dFoo_n2",
    ]
    for elbl in expected_labels:
        assert f"theorem {elbl} " in lbl_text, f"Missing expected injective label {elbl!r} in:\n{lbl_text}"
    assert "theorem decl_" not in lbl_text, f"Legacy decl_ prefix hack leaked into:\n{lbl_text}"

    corpus_path = HERE / "labels/corpus.tsv"
    assert corpus_path.exists(), f"Missing shared label corpus: {corpus_path}"
    corpus_lines = [ln for ln in corpus_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    assert len(corpus_lines) >= 101, f"Expected >= 100 corpus rows + header, got {len(corpus_lines)}"
    seen_corpus_labels: set[str] = set()
    for ln in corpus_lines[1:]:
        parts = ln.split("\t")
        assert len(parts) == 3, f"Bad corpus row: {ln!r}"
        mlbl = parts[2]
        assert mlbl.startswith("_") and "__" not in mlbl, f"Malformed corpus label: {mlbl!r}"
        assert mlbl not in seen_corpus_labels, f"Duplicate corpus label: {mlbl!r}"
        seen_corpus_labels.add(mlbl)
    print(f"[PASS] Reversible injective mm0Label controls (colliding pairs, numeric components, base keywords, {len(seen_corpus_labels)}-row corpus.tsv)")

    print("ALL COMPACT NATOPS B3 CHECKS PASSED")


if __name__ == "__main__":
    main()
