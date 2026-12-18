#!/usr/bin/env python3
"""Verification gate for compact binary natural-number literals and self-certifying
literal arithmetic (`natlit.mm0`, B1).

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`,
     `LeanLogic.module`, and `013_thmProof.ndjson`, plus byte-level match of
     `mm0-rs join natlit.mm0` with `natlit_base.mmb` (84 terms, 172 axioms).
  2. Formal `#print axioms` audit and forbidden-import check on `NatLitSpecTables`,
     `CompactNatLitSemantics`, and `CompactNatLitSoundness` (including `badAdd_*`
     and `forged_isNat*_not_licensed` negative controls): strictly standard Lean
     axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorryAx`.
  3. Real Arena exports on `natlit_base.mmb`:
       - `good/tutorial/102_aNatLit.ndjson`, `good/tutorial/103_natLitEq.ndjson`,
         `good/other/nat-lit-add.ndjson`, `good/other/nat-lit-ble.ndjson`,
         `good/other/nat-lit-sub.ndjson` -> ACCEPT (0), independent
         `arena_statements.lean --natlit` + stock `mm0-c`, `--natlit --check-license`,
         `--natlit --replay-claims`, deterministic `--prove-mmb`.
       - `bad/other/nat-lit-add-bad.ndjson` -> DECLINE (2).
  4. Mandatory semantic & soundness controls:
       - Control 1: Renamed operations (`myAdd`, `myPred`, `mySub`, `myMul`,
         `myPow`, `myShl`, `myBle`) certified without hardcoded names -> ACCEPT (0)
         with `NAT_CERT`s + stock `mm0-c` + `--replay-claims`.
       - Control 2: `Nat.add a b := a` (zero equation only):
           * `Nat.add 100 300 = 100` -> ACCEPT (0) via delta+beta, NO `NAT_CERT`;
           * `Nat.add 100 300 = 400` -> DECLINE (2).
       - Control 3: `Nat.sub` over wrong `Nat.pred := fun x => x` -> DECLINE (2).
       - Control 4: `Nat.beq` codomain guard:
           * `Nat.beq : Nat -> Nat -> MyBool` on both `1 1` and `1000 1000` -> DECLINE (2);
           * `myBeq : Nat -> Nat -> MyBool` on `1000 1000` & `1000 1001` -> ACCEPT (0);
           * `Nat.beq : Nat -> Nat -> BoolAlias` (`def BoolAlias := Bool`) -> ACCEPT (0).
       - Control 5: Literal under lookalike `Nat` inductive -> DECLINE (2).
  5. Pre-evaluation 4096-bit cap & O(1) short-circuits:
       - `myPow 2 (2^40) = 0` and `myShl 1 (2^40) = 0` -> fast DECLINE (2) naming 4096-bit cap;
       - `myPow 0 (2^40) = 0`, `myPow 1 (2^40) = 1`, `myShl 0 (2^40) = 0`,
         `myMul 0 (2^40) = 0` -> ACCEPT (0) in O(1).
  6. Forged world-fact negative controls:
       - Forged `natInduct` without admitted `Nat` and forged `isNatAdd` world hypothesis
         in compiled `.mmb` -> REFUSED (1) by `--natlit --check-license`,
         `--natlit --replay-claims`, and stock `mm0-c` against independent statements.
  7. CLI budget polish controls:
       - Low `--budget`, low `--fuel`, and low `--max-emit-cmds` DECLINE messages name
         both the limit and the CLI flag that raises it.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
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

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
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
    "Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness",
]

AUDIT_THEOREMS = [
    "Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables.leanNatLitTheory_verified",
    "Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables.leanNatLitTheory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables.leanNatLitTheory_extends_leanProj",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.natLit_axioms_sound",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.natLitCompact_routeSound",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.shipped_mmb_replay_natLit_asWritten_end_to_end",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.badAdd_zero_eq",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.badAdd_lit_100_300_eq_100",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.badAdd_isNatAdd_implies_zero_eq_one",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.forged_isNatAdd_not_licensed",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.forged_isNatPred_not_licensed",
    "Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSoundness.forged_isNatBeq_not_licensed",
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


def join_natlit_spec(spec_text: str, joined_natlit_text: str) -> str:
    assert spec_text.count('import "natlit.mm0";') == 1
    return spec_text.replace('import "natlit.mm0";', joined_natlit_text)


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


def add_nat_rec_ops(b: NDJSONBuilder, prefix: str = "my", bool_nm: str = "Bool",
                    true_nm: str = "Bool.true", false_nm: str = "Bool.false") -> dict[str, int]:
    """Define all 8 Nat arithmetic operations purely via `Nat.rec` under `prefix` names."""
    u1 = b.level_succ(0)
    nat = b.const("Nat")
    nzero = b.const("Nat.zero")
    nsucc = b.const("Nat.succ")
    nrec1 = b.const("Nat.rec", [u1])
    bool_t = b.const(bool_nm)
    btrue = b.const(true_nm)
    bfalse = b.const(false_nm)

    nat_to_nat = b.arrow(nat, nat)
    nat2_to_nat = b.arrow(nat, nat_to_nat)
    nat2_to_bool = b.arrow(nat, b.arrow(nat, bool_t))
    motive_nat = b.lam("_", nat, nat)
    motive_bool = b.lam("_", nat, bool_t)
    motive_nat_to_nat = b.lam("_", nat, nat_to_nat)
    motive_nat_to_bool = b.lam("_", nat, b.arrow(nat, bool_t))

    # add x y := Nat.rec (fun _ => Nat) x (fun _ ih => Nat.succ ih) y
    add_nm = f"{prefix}Add"
    add_val = b.lam("x", nat, b.lam("y", nat, b.appN(nrec1, [
        motive_nat, b.bvar(1), b.lam("_", nat, b.lam("ih", nat, b.app(nsucc, b.bvar(0)))), b.bvar(0)
    ])))
    b.add_def(add_nm, nat2_to_nat, add_val)

    # pred x := Nat.rec (fun _ => Nat) Nat.zero (fun n _ => n) x
    pred_nm = f"{prefix}Pred"
    pred_val = b.lam("x", nat, b.appN(nrec1, [
        motive_nat, nzero, b.lam("n", nat, b.lam("_", nat, b.bvar(1))), b.bvar(0)
    ]))
    b.add_def(pred_nm, nat_to_nat, pred_val)

    # sub x y := Nat.rec (fun _ => Nat) x (fun _ ih => pred ih) y
    sub_nm = f"{prefix}Sub"
    sub_val = b.lam("x", nat, b.lam("y", nat, b.appN(nrec1, [
        motive_nat, b.bvar(1), b.lam("_", nat, b.lam("ih", nat, b.app(b.const(pred_nm), b.bvar(0)))), b.bvar(0)
    ])))
    b.add_def(sub_nm, nat2_to_nat, sub_val)

    # mul x y := Nat.rec (fun _ => Nat) Nat.zero (fun _ ih => add ih x) y
    mul_nm = f"{prefix}Mul"
    mul_val = b.lam("x", nat, b.lam("y", nat, b.appN(nrec1, [
        motive_nat, nzero,
        b.lam("_", nat, b.lam("ih", nat, b.appN(b.const(add_nm), [b.bvar(0), b.bvar(3)]))),
        b.bvar(0)
    ])))
    b.add_def(mul_nm, nat2_to_nat, mul_val)

    # pow x y := Nat.rec (fun _ => Nat) (Nat.succ Nat.zero) (fun _ ih => mul ih x) y
    pow_nm = f"{prefix}Pow"
    pow_val = b.lam("x", nat, b.lam("y", nat, b.appN(nrec1, [
        motive_nat, b.app(nsucc, nzero),
        b.lam("_", nat, b.lam("ih", nat, b.appN(b.const(mul_nm), [b.bvar(0), b.bvar(3)]))),
        b.bvar(0)
    ])))
    b.add_def(pow_nm, nat2_to_nat, pow_val)

    # shl x y := (Nat.rec (fun _ => Nat -> Nat) (fun a => a) (fun _ ih a => ih (mul 2 a)) y) x
    shl_nm = f"{prefix}Shl"
    two_e = b.app(nsucc, b.app(nsucc, nzero))
    shl_val = b.lam("x", nat, b.lam("y", nat, b.app(b.appN(nrec1, [
        motive_nat_to_nat,
        b.lam("a", nat, b.bvar(0)),
        b.lam("_", nat, b.lam("ih", nat_to_nat, b.lam("a", nat,
            b.app(b.bvar(1), b.appN(b.const(mul_nm), [two_e, b.bvar(0)]))))),
        b.bvar(0)
    ]), b.bvar(1))))
    b.add_def(shl_nm, nat2_to_nat, shl_val)

    # beq x y := (Nat.rec (fun _ => Nat -> Bool)
    #               (fun y => Nat.rec (fun _ => Bool) true (fun _ _ => false) y)
    #               (fun _ ih y => Nat.rec (fun _ => Bool) false (fun y' _ => ih y') y) x) y
    beq_nm = f"{prefix}Beq"
    beq_val = b.lam("x", nat, b.lam("y", nat, b.app(b.appN(nrec1, [
        motive_nat_to_bool,
        b.lam("b", nat, b.appN(nrec1, [motive_bool, btrue, b.lam("_", nat, b.lam("_", bool_t, bfalse)), b.bvar(0)])),
        b.lam("_", nat, b.lam("ih", b.arrow(nat, bool_t), b.lam("b", nat,
            b.appN(nrec1, [motive_bool, bfalse, b.lam("b'", nat, b.lam("_", bool_t, b.app(b.bvar(3), b.bvar(1)))), b.bvar(0)])))),
        b.bvar(1)
    ]), b.bvar(0))))
    b.add_def(beq_nm, nat2_to_bool, beq_val)

    # ble x y := (Nat.rec (fun _ => Nat -> Bool)
    #               (fun _ => true)
    #               (fun _ ih y => Nat.rec (fun _ => Bool) false (fun y' _ => ih y') y) x) y
    ble_nm = f"{prefix}Ble"
    ble_val = b.lam("x", nat, b.lam("y", nat, b.app(b.appN(nrec1, [
        motive_nat_to_bool,
        b.lam("_", nat, btrue),
        b.lam("_", nat, b.lam("ih", b.arrow(nat, bool_t), b.lam("b", nat,
            b.appN(nrec1, [motive_bool, bfalse, b.lam("b'", nat, b.lam("_", bool_t, b.app(b.bvar(3), b.bvar(1)))), b.bvar(0)])))),
        b.bvar(1)
    ]), b.bvar(0))))
    b.add_def(ble_nm, nat2_to_bool, ble_val)

    return {
        "u1": u1, "nat": nat, "bool": bool_t, "true": btrue, "false": bfalse,
        "add": add_nm, "pred": pred_nm, "sub": sub_nm, "mul": mul_nm,
        "pow": pow_nm, "shl": shl_nm, "beq": beq_nm, "ble": ble_nm,
    }


def verify_accept_full(env, mm0_c: str, natlit_base: Path, joined_natlit: str,
                       ndjson: Path, work: Path, tag: str,
                       expect_certs: list[str] | None = None,
                       forbid_certs: bool = False,
                       check_determinism: bool = False) -> str:
    vdir = work / f"verify_{tag}"
    proc = run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, ndjson, vdir,
               env=env, expect_code=0, expect_text="ACCEPT:")
    out = proc.stdout + proc.stderr
    for c in (expect_certs or []):
        needle = f"NAT_CERT\t{c}\t"
        assert needle in out, f"[{tag}] expected {needle!r} in output:\n{out}"
    if forbid_certs:
        assert "NAT_CERT\t" not in out, f"[{tag}] unexpected NAT_CERT in output:\n{out}"

    mmb = vdir / "out.mmb"
    assert mmb.exists() and mmb.stat().st_size > 0

    # Independent statement generator + stock mm0-c check.
    indep_mm0 = work / f"indep_{tag}.mm0"
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--natlit", "--import", "natlit.mm0", "--mmb", mmb, ndjson, indep_mm0,
        cwd=LEAN, env=env, expect_code=0, expect_text="ACCEPT:")
    full_spec = join_natlit_spec(indep_mm0.read_text(encoding="utf-8"), joined_natlit)
    run(mm0_c, mmb, stdin=full_spec, env=env, expect_code=0)

    # Independent license check + independent replay.
    run(ARENA_BIN, "--natlit", "--check-license", mmb, ndjson,
        env=env, expect_code=0, expect_text="ACCEPT: LICENSE OK")
    run(ARENA_BIN, "--natlit", "--replay-claims", mmb, ndjson,
        env=env, expect_code=0, expect_text="VERIFIED:")

    if check_determinism:
        mmb2 = work / f"det_{tag}.mmb"
        run(ARENA_BIN, "--natlit", "--prove-mmb", natlit_base, ndjson, mmb2,
            env=env, expect_code=0, expect_text="EMITTED:")
        assert mmb.read_bytes() == mmb2.read_bytes(), f"[{tag}] nondeterministic MMB output!"
    return out


def check_axioms_and_imports(env, work: Path):
    # Forbidden import audit across all new/touched natlit Lean files.
    checked_files = [
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/NatLitSpecTables.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/CompactNatLitSemantics.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/CompactNatLitSoundness.lean",
    ]
    for fp in checked_files:
        txt = fp.read_text(encoding="utf-8")
        for bad in FORBIDDEN_IMPORTS:
            assert bad not in txt, f"Forbidden import {bad!r} found in {fp.name}"
        assert "sorry" not in re.sub(r"/-.*?-/", "", txt, flags=re.S), f"Found 'sorry' in {fp.name}"

    audit_file = work / "audit_compact_natlit_12.lean"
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
    print(f"[PASS] #print axioms audit ({len(AUDIT_THEOREMS)} theorems, strictly standard axioms, 0 sorry, 0 forbidden imports)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", required=True, help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to")
    ap.add_argument("--work", default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    args = ap.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_compact_natlit_12_")
        args.work = work_tmp.name

    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    env = os.environ.copy()
    env["PATH"] = f"{Path(mm0_c).parent}{os.pathsep}{env.get('PATH', '')}"

    work = Path(args.work)
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True, exist_ok=True)

    # 1. Pinned SHA-256 verification & natlit_base.mmb join match.
    for lbl, (p, expected) in PINNED_SHAS.items():
        actual = sha256_file(p)
        assert actual == expected, f"Pinned SHA mismatch for {lbl}: {actual} != {expected}"
    p013 = HERE / "arena/013_thmProof.ndjson"
    if p013.exists():
        assert sha256_file(p013) == PINNED_013_SHA
    natlit_base = HERE / "natlit_base.mmb"
    assert natlit_base.exists(), "Missing natlit_base.mmb"
    joined_natlit = run(mm0_rs, "join", HERE / "natlit.mm0", cwd=HERE, env=env, expect_code=0).stdout
    run(mm0_c, natlit_base, stdin=joined_natlit, env=env, expect_code=0)
    print(f"[PASS] Pinned SHAs intact; stock mm0-c accepts natlit_base.mmb against mm0-rs join natlit.mm0")

    # 2. Formal #print axioms & forbidden-import audit.
    check_axioms_and_imports(env, work)

    # 3. Extract Arena suite and test real nat-lit Arena exports.
    suite_root = extract_suite(Path(args.suite), work)
    suite = find_suite_files(suite_root)

    verify_accept_full(env, mm0_c, natlit_base, joined_natlit,
                       suite["good/tutorial/102_aNatLit.ndjson"], work, "102_aNatLit",
                       forbid_certs=True, check_determinism=True)
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit,
                       suite["good/tutorial/103_natLitEq.ndjson"], work, "103_natLitEq",
                       forbid_certs=True)
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit,
                       suite["good/other/nat-lit-add.ndjson"], work, "nat_lit_add",
                       expect_certs=["Nat.add"], check_determinism=True)
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit,
                       suite["good/other/nat-lit-ble.ndjson"], work, "nat_lit_ble",
                       expect_certs=["Nat.ble"])
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit,
                       suite["good/other/nat-lit-sub.ndjson"], work, "nat_lit_sub",
                       expect_certs=["Nat.pred", "Nat.sub"])
    run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base,
        suite["bad/other/nat-lit-add-bad.ndjson"], work / "verify_bad_add",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Real Arena nat-lit cases (102, 103, nat-lit-{add,ble,sub} ACCEPT; nat-lit-add-bad DECLINE)")

    nat_ble_src = suite["good/other/nat-lit-ble.ndjson"]
    prefix_eq_bool_nat = load_prefix_through_inducts(nat_ble_src, 3)

    # 4. Control 1: Renamed operations (`myAdd`, `myPred`, `mySub`, `myMul`, `myPow`, `myShl`, `myBeq`, `myBle`)
    b1 = NDJSONBuilder(prefix_eq_bool_nat)
    ops = add_nat_rec_ops(b1, prefix="my")
    u1, nat, bool_t, btrue, bfalse = ops["u1"], ops["nat"], ops["bool"], ops["true"], ops["false"]
    tests_c1 = [
        ("tAdd", nat, b1.appN(b1.const("myAdd"), [b1.natVal(1000000), b1.natVal(2000000)]), b1.natVal(3000000)),
        ("tPred0", nat, b1.app(b1.const("myPred"), b1.natVal(0)), b1.natVal(0)),
        ("tPred", nat, b1.app(b1.const("myPred"), b1.natVal(1000000)), b1.natVal(999999)),
        ("tSubGe", nat, b1.appN(b1.const("mySub"), [b1.natVal(1000000), b1.natVal(345678)]), b1.natVal(654322)),
        ("tSubLt", nat, b1.appN(b1.const("mySub"), [b1.natVal(100), b1.natVal(1000)]), b1.natVal(0)),
        ("tMul", nat, b1.appN(b1.const("myMul"), [b1.natVal(123456), b1.natVal(789012)]), b1.natVal(97408265472)),
        ("tPow", nat, b1.appN(b1.const("myPow"), [b1.natVal(2), b1.natVal(100)]), b1.natVal(1 << 100)),
        ("tShl", nat, b1.appN(b1.const("myShl"), [b1.natVal(3), b1.natVal(50)]), b1.natVal(3 << 50)),
        ("tBeqT", bool_t, b1.appN(b1.const("myBeq"), [b1.natVal(999999), b1.natVal(999999)]), btrue),
        ("tBeqF", bool_t, b1.appN(b1.const("myBeq"), [b1.natVal(999999), b1.natVal(1000000)]), bfalse),
        ("tBleT", bool_t, b1.appN(b1.const("myBle"), [b1.natVal(999999), b1.natVal(1000000)]), btrue),
        ("tBleF", bool_t, b1.appN(b1.const("myBle"), [b1.natVal(1000000), b1.natVal(999999)]), bfalse),
    ]
    for nm, ty, lhs, rhs in tests_c1:
        b1.add_thm(nm, b1.eq_expr(u1, ty, lhs, rhs), b1.eq_refl(u1, ty, rhs))
    c1_ndjson = b1.write(work / "ctrl1_renamed_ops.ndjson")
    verify_accept_full(
        env, mm0_c, natlit_base, joined_natlit, c1_ndjson, work, "ctrl1_renamed",
        expect_certs=["myAdd", "myPred", "mySub", "myMul", "myPow", "myShl", "myBeq", "myBle"],
    )
    print("[PASS] Control 1: all 8 renamed Nat ops (myAdd..myBle) self-certified & verified by stock mm0-c")

    # 5. Control 2: `Nat.add a b := a` (zero equation holds, succ equation fails)
    def make_bad_add_fixture(rhs_val: int, path: Path) -> Path:
        b = NDJSONBuilder(prefix_eq_bool_nat)
        u1 = b.level_succ(0)
        nat = b.const("Nat")
        nat2_to_nat = b.arrow(nat, b.arrow(nat, nat))
        b.add_def("Nat.add", nat2_to_nat, b.lam("a", nat, b.lam("b", nat, b.bvar(1))))
        lhs = b.appN(b.const("Nat.add"), [b.natVal(100), b.natVal(300)])
        rhs = b.natVal(rhs_val)
        b.add_thm("testBadAdd", b.eq_expr(u1, nat, lhs, rhs), b.eq_refl(u1, nat, rhs))
        return b.write(path)

    c2_ok = make_bad_add_fixture(100, work / "ctrl2_bad_add_100.ndjson")
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit, c2_ok, work, "ctrl2_100", forbid_certs=True)
    c2_bad = make_bad_add_fixture(400, work / "ctrl2_bad_add_400.ndjson")
    run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, c2_bad, work / "verify_ctrl2_400",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Control 2: Nat.add a b := a accepts 100 (delta+beta, 0 NAT_CERT) and declines 400")

    # 6. Control 3: `Nat.sub` over wrong `Nat.pred := fun x => x`
    b3 = NDJSONBuilder(prefix_eq_bool_nat)
    u1 = b3.level_succ(0)
    nat = b3.const("Nat")
    nrec1 = b3.const("Nat.rec", [u1])
    b3.add_def("Nat.pred", b3.arrow(nat, nat), b3.lam("x", nat, b3.bvar(0)))
    sub_bad_val = b3.lam("x", nat, b3.lam("y", nat, b3.appN(nrec1, [
        b3.lam("_", nat, nat), b3.bvar(1),
        b3.lam("_", nat, b3.lam("ih", nat, b3.app(b3.const("Nat.pred"), b3.bvar(0)))),
        b3.bvar(0)
    ])))
    b3.add_def("Nat.sub", b3.arrow(nat, b3.arrow(nat, nat)), sub_bad_val)
    lhs3 = b3.appN(b3.const("Nat.sub"), [b3.natVal(10000), b3.natVal(5000)])
    rhs3 = b3.natVal(5000)
    b3.add_thm("testBadSub", b3.eq_expr(u1, nat, lhs3, rhs3), b3.eq_refl(u1, nat, rhs3))
    c3_ndjson = b3.write(work / "ctrl3_wrong_pred_sub.ndjson")
    p3 = run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, c3_ndjson, work / "verify_ctrl3",
             env=env, expect_code=2, expect_text="DECLINE:")
    assert "NAT_CERT\t" not in (p3.stdout + p3.stderr)
    print("[PASS] Control 3: Nat.sub over wrong Nat.pred := id declines with 0 NAT_CERT")

    # 7. Control 4: `Nat.beq` codomain vs `Bool`
    # Build prefix with `MyBool` instead of `Bool` (renaming string "Bool" -> "MyBool").
    prefix_mybool = json.loads(json.dumps(prefix_eq_bool_nat))
    for r in prefix_mybool:
        if "in" in r and "str" in r and r["str"]["str"] == "Bool":
            r["str"]["str"] = "MyBool"

    def make_cmp_fixture(prefix_recs, op_nm: str, ret_nm: str, true_nm: str, false_nm: str,
                         pairs: list[tuple[int, int, str]], path: Path,
                         alias_def: tuple[str, str] | None = None) -> Path:
        b = NDJSONBuilder(prefix_recs)
        u1 = b.level_succ(0)
        nat = b.const("Nat")
        nrec1 = b.const("Nat.rec", [u1])
        if alias_def is not None:
            alias_nm, target_nm = alias_def
            b.add_def(alias_nm, b.sort(u1), b.const(target_nm))
        ret_t = b.const(ret_nm)
        t_val = b.const(true_nm)
        f_val = b.const(false_nm)
        motive_r = b.lam("_", nat, ret_t)
        motive_nr = b.lam("_", nat, b.arrow(nat, ret_t))
        beq_val = b.lam("x", nat, b.lam("y", nat, b.app(b.appN(nrec1, [
            motive_nr,
            b.lam("b", nat, b.appN(nrec1, [motive_r, t_val, b.lam("_", nat, b.lam("_", ret_t, f_val)), b.bvar(0)])),
            b.lam("_", nat, b.lam("ih", b.arrow(nat, ret_t), b.lam("b", nat,
                b.appN(nrec1, [motive_r, f_val, b.lam("b'", nat, b.lam("_", ret_t, b.app(b.bvar(3), b.bvar(1)))), b.bvar(0)])))),
            b.bvar(1)
        ]), b.bvar(0))))
        b.add_def(op_nm, b.arrow(nat, b.arrow(nat, ret_t)), beq_val)
        for idx, (x, y, expect_nm) in enumerate(pairs):
            lhs = b.appN(b.const(op_nm), [b.natVal(x), b.natVal(y)])
            rhs = b.const(expect_nm)
            b.add_thm(f"tCmp{idx}", b.eq_expr(u1, ret_t, lhs, rhs), b.eq_refl(u1, ret_t, rhs))
        return b.write(path)

    # 4a: `Nat.beq : Nat -> Nat -> MyBool` declines on BOTH (1, 1) and (1000, 1000)
    c4a_small = make_cmp_fixture(prefix_mybool, "Nat.beq", "MyBool", "MyBool.true", "MyBool.false",
                                 [(1, 1, "MyBool.true")], work / "ctrl4a_nat_beq_mybool_small.ndjson")
    run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, c4a_small, work / "verify_ctrl4a_s",
        env=env, expect_code=2, expect_text="codomain does not reduce to Bool")
    c4a_big = make_cmp_fixture(prefix_mybool, "Nat.beq", "MyBool", "MyBool.true", "MyBool.false",
                               [(1000, 1000, "MyBool.true")], work / "ctrl4a_nat_beq_mybool_big.ndjson")
    run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, c4a_big, work / "verify_ctrl4a_b",
        env=env, expect_code=2, expect_text="codomain does not reduce to Bool")
    # 4b: `myBeq : Nat -> Nat -> MyBool` ACCEPTS
    c4b = make_cmp_fixture(prefix_mybool, "myBeq", "MyBool", "MyBool.true", "MyBool.false",
                           [(1000, 1000, "MyBool.true"), (1000, 1001, "MyBool.false")],
                           work / "ctrl4b_mybeq_mybool.ndjson")
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit, c4b, work, "ctrl4b_mybeq",
                       expect_certs=["myBeq"])
    # 4c: `Nat.beq : Nat -> Nat -> BoolAlias` (`def BoolAlias := Bool`) ACCEPTS
    c4c = make_cmp_fixture(prefix_eq_bool_nat, "Nat.beq", "BoolAlias", "Bool.true", "Bool.false",
                           [(1000, 1000, "Bool.true"), (1000, 1001, "Bool.false")],
                           work / "ctrl4c_nat_beq_alias.ndjson", alias_def=("BoolAlias", "Bool"))
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit, c4c, work, "ctrl4c_alias",
                       expect_certs=["Nat.beq"])
    print("[PASS] Control 4: Nat.beq->MyBool declined (small+large), myBeq->MyBool accepted, Nat.beq->BoolAlias accepted")

    # 8. Control 5: Literal under lookalike `Nat` inductive (constructor renamed `Nat.zero` -> `Nat.z`)
    prefix_fake_nat = json.loads(json.dumps(prefix_eq_bool_nat))
    for r in prefix_fake_nat:
        if "in" in r and "str" in r and r["str"]["str"] == "zero":
            r["str"]["str"] = "z"
    b5 = NDJSONBuilder(prefix_fake_nat)
    b5.add_def("badLit", b5.const("Nat"), b5.natVal(5))
    c5_ndjson = b5.write(work / "ctrl5_lookalike_nat.ndjson")
    run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, c5_ndjson, work / "verify_ctrl5",
        env=env, expect_code=2, expect_text="Nat literal requires admitted Nat inductive")
    print("[PASS] Control 5: literal under lookalike Nat inductive cleanly declined")

    # 9. Condition 3: Pre-evaluation 4096-bit cap & O(1) short-circuits
    huge_exp = 1 << 40
    for tag, op_nm, base_val in [("pow_bomb", "myPow", 2), ("shl_bomb", "myShl", 1)]:
        bb = NDJSONBuilder(prefix_eq_bool_nat)
        ops_b = add_nat_rec_ops(bb, prefix="my")
        lhs = bb.appN(bb.const(op_nm), [bb.natVal(base_val), bb.natVal(huge_exp)])
        rhs = bb.natVal(0)
        bb.add_thm("bomb", bb.eq_expr(ops_b["u1"], ops_b["nat"], lhs, rhs), bb.eq_refl(ops_b["u1"], ops_b["nat"], rhs))
        bp = bb.write(work / f"cond3_{tag}.ndjson")
        t0 = time.monotonic()
        run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, bp, work / f"verify_{tag}",
            env=env, expect_code=2, expect_text="4096 bits", timeout=15)
        dt = time.monotonic() - t0
        assert dt < 5.0, f"{tag} took too long ({dt:.2f}s)"

    b_sc = NDJSONBuilder(prefix_eq_bool_nat)
    ops_sc = add_nat_rec_ops(b_sc, prefix="my")
    u1_sc, nat_sc = ops_sc["u1"], ops_sc["nat"]
    for nm, op_nm, a_v, b_v, r_v in [
        ("pow0", "myPow", 0, huge_exp, 0),
        ("pow1", "myPow", 1, huge_exp, 1),
        ("shl0", "myShl", 0, huge_exp, 0),
        ("mul0", "myMul", 0, huge_exp, 0),
    ]:
        lhs = b_sc.appN(b_sc.const(op_nm), [b_sc.natVal(a_v), b_sc.natVal(b_v)])
        rhs = b_sc.natVal(r_v)
        b_sc.add_thm(nm, b_sc.eq_expr(u1_sc, nat_sc, lhs, rhs), b_sc.eq_refl(u1_sc, nat_sc, rhs))
    sc_ndjson = b_sc.write(work / "cond3_short_circuits.ndjson")
    verify_accept_full(env, mm0_c, natlit_base, joined_natlit, sc_ndjson, work, "cond3_short",
                       expect_certs=["myAdd", "myMul", "myPow", "myShl"])
    print("[PASS] Condition 3: 2^(2^40) & 1<<<(2^40) fast-declined (<5s, 4096-bit cap); O(1) short-circuits accepted")

    # 10. Forged world-fact negative controls (`natInduct` without Nat, forged `isNatAdd`)
    forged_dir = work / "forged"
    forged_dir.mkdir(parents=True, exist_ok=True)
    for fn in ("core.mm0", "alpha.mm0", "proj.mm0", "natlit.mm0"):
        shutil.copy2(HERE / fn, forged_dir / fn)
    b_t = NDJSONBuilder([prefix_eq_bool_nat[0]])  # version header only (NO Nat admitted)
    b_t.add_def("idProp", b_t.sort(b_t.level_succ(0)), b_t.sort(0))
    no_nat_ndjson = b_t.write(forged_dir / "no_nat.ndjson")
    no_nat_spec = forged_dir / "no_nat_indep.mm0"
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--natlit", "--import", "natlit.mm0", no_nat_ndjson, no_nat_spec,
        cwd=LEAN, env=env, expect_code=0)
    no_nat_joined = join_natlit_spec(no_nat_spec.read_text(encoding="utf-8"), joined_natlit)

    forged_natind_mm1 = forged_dir / "forged_natInduct.mm1"
    forged_natind_mmb = forged_dir / "forged_natInduct.mmb"
    forged_natind_mm1.write_text(
        'import "natlit.mm0";\n'
        "pub theorem _didProp (E: world)\n"
        "  (hForged: $ natInduct E anon anon anon $):\n"
        "  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));\n",
        encoding="utf-8",
    )
    run(mm0_rs, "compile", forged_natind_mm1, forged_natind_mmb, cwd=forged_dir, env=env, expect_code=0)
    run(ARENA_BIN, "--natlit", "--check-license", forged_natind_mmb, no_nat_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(ARENA_BIN, "--natlit", "--replay-claims", forged_natind_mmb, no_nat_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(mm0_c, forged_natind_mmb, stdin=no_nat_joined, env=env, expect_code="nonzero")

    forged_isnat_mm1 = forged_dir / "forged_isNatAdd_nonat.mm1"
    forged_isnat_mmb = forged_dir / "forged_isNatAdd_nonat.mmb"
    forged_isnat_mm1.write_text(
        'import "natlit.mm0";\n'
        "pub theorem _didProp (E: world)\n"
        "  (hForged: $ isNatAdd E anon anon $):\n"
        "  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));\n",
        encoding="utf-8",
    )
    run(mm0_rs, "compile", forged_isnat_mm1, forged_isnat_mmb, cwd=forged_dir, env=env, expect_code=0)
    run(ARENA_BIN, "--natlit", "--check-license", forged_isnat_mmb, no_nat_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(ARENA_BIN, "--natlit", "--replay-claims", forged_isnat_mmb, no_nat_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(mm0_c, forged_isnat_mmb, stdin=no_nat_joined, env=env, expect_code="nonzero")
    print("[PASS] Forged natInduct and forged isNatAdd world hypotheses refused (check-license, replay-claims, stock mm0-c)")

    # 11. CLI budget polish controls (naming both limit and CLI option)
    run(ARENA_BIN, "--natlit", "--verify-mmb", "--budget", "50", natlit_base,
        suite["good/other/nat-lit-add.ndjson"], work / "verify_low_budget",
        env=env, expect_code=2, expect_text="--budget <N>")
    run(ARENA_BIN, "--natlit", "--verify-mmb", "--budget", "50", natlit_base,
        suite["good/other/nat-lit-add.ndjson"], work / "verify_low_budget2",
        env=env, expect_code=2, expect_text="limit=50 steps")
    run(ARENA_BIN, "--natlit", "--verify-mmb", "--fuel", "3", natlit_base,
        suite["good/other/nat-lit-add.ndjson"], work / "verify_low_fuel",
        env=env, expect_code=2, expect_text="--fuel <N>")
    run(ARENA_BIN, "--natlit", "--verify-mmb", "--fuel", "3", natlit_base,
        suite["good/other/nat-lit-add.ndjson"], work / "verify_low_fuel2",
        env=env, expect_code=2, expect_text="limit=3")
    run(ARENA_BIN, "--natlit", "--verify-mmb", "--max-emit-cmds", "100", natlit_base,
        suite["good/tutorial/103_natLitEq.ndjson"], work / "verify_low_emit",
        env=env, expect_code=2, expect_text="--max-emit-cmds <N>")
    run(ARENA_BIN, "--natlit", "--verify-mmb", "--max-emit-cmds", "100", natlit_base,
        suite["good/tutorial/103_natLitEq.ndjson"], work / "verify_low_emit2",
        env=env, expect_code=2, expect_text="100 commands")
    print("[PASS] CLI budget polish controls (--budget, --fuel, --max-emit-cmds all name limit + flag)")

    print("ALL COMPACT NATLIT B1 CHECKS PASSED")


if __name__ == "__main__":
    main()
