#!/usr/bin/env python3
"""Verification gate for the unified proof-search upgrade across both the core (`alpha.mm0`)
and projection (`proj.mm0`) Lean->MM0 routes (0 new MM0 axioms, 0 trust-surface changes).

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`, `LeanLogic.module`.
  2. Unified search strategy controls tested on BOTH `alpha.mm0` (core) and `proj.mm0` (proj),
     each positive control verified across `--verify-mmb`, independent `arena_statements.lean`,
     stock `mm0-c`, `--check-license`, `--replay-claims`, and deterministic `--prove-mmb`:
       - S1 (same-head args before unfold): `heavy (idNat n) = heavy n` avoids unfolding `heavy`;
       - S2 (lazy-delta height ordering): `regular 5` unfolds before `regular 0` (`low`), then
            same-head args avoids unfolding `low`;
       - S3 (`abbrev` before `regular`): `abbrev` unfolds before `regular 100`, matching syntactically
            without unfolding the heavy `regular 100` body;
       - S4 (early proof irrelevance before evaluation): `Eq P heavyProof hp := rfl` proves
            without unfolding the deep `heavyProof` chain;
       - S5 (memoized DAG sharing + determinism): repeated subproblem diamond accepts with
            bounded steps and byte-for-byte identical `--prove-mmb` output;
       - S6 (negative control): unequal `Nat.succ n = n` cleanly DECLINEs (2), never ACCEPTs;
       - S7 (`proj` indexed-inductive iota + K-rule): `Eq.ndrec` / `cast` + K-rule (`cast h a = a`)
            in a `proj` file ACCEPTs (0) under stock `mm0-c` and license/claim replay.
  3. Formal `#print axioms` audit on `BoundedReconstruct` soundness/adequacy theorems and
     `LeanAlphaConservativity.ctrlN9_illTyped_unused_let_refused`: strictly standard Lean axioms.

Inputs (command-line options; the gate reads no fixed local locations):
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
import tempfile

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

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AUDIT_THEOREMS = [
    "Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.checkDeclDepRefsInHist_sound",
    "Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.reconstructDeclBounded_sound",
    "Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct.reconstructDeclBounded_leanLogicSource",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.ctrlN9_illTyped_unused_let_refused",
]

META_LINE = json.dumps({
    "meta": {
        "format": {"version": "3.1.0"},
        "exporter": {"name": "lean4export", "version": "3.1.0"},
        "lean": {"version": "4.36.0", "githash": "0" * 40},
    }
})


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
        return ["lake", "env", "--packages=tcalc-packages.json"]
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
    if expect_code is not None and proc.returncode != expect_code:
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


class Builder:
    """Minimal self-contained Arena NDJSON builder."""

    def __init__(self):
        self.recs: list[dict] = []
        self.names: dict[str, int] = {"": 0}
        self.max_in = 0
        self.max_il = 0
        self.max_ie = -1

    def name(self, dotted: str) -> int:
        if dotted in self.names:
            return self.names[dotted]
        cur_id = 0
        cur_path = ""
        for part in dotted.split("."):
            cur_path = f"{cur_path}.{part}" if cur_path else part
            if cur_path in self.names:
                cur_id = self.names[cur_path]
            else:
                self.max_in += 1
                self.recs.append({"in": self.max_in, "str": {"pre": cur_id, "str": part}})
                self.names[cur_path] = self.max_in
                cur_id = self.max_in
        return cur_id

    def lzero(self) -> int:
        return 0

    def lsucc(self, l: int) -> int:
        self.max_il += 1
        self.recs.append({"il": self.max_il, "succ": l})
        return self.max_il

    def lparam(self, nm: str) -> int:
        self.max_il += 1
        self.recs.append({"il": self.max_il, "param": self.name(nm)})
        return self.max_il

    def _expr(self, body: dict) -> int:
        self.max_ie += 1
        rec = {"ie": self.max_ie}
        rec.update(body)
        self.recs.append(rec)
        return self.max_ie

    def bvar(self, i: int) -> int:
        return self._expr({"bvar": i})

    def sort(self, l: int) -> int:
        return self._expr({"sort": l})

    def const(self, nm: str, us: list[int] | None = None) -> int:
        return self._expr({"const": {"name": self.name(nm), "us": us or []}})

    def app(self, f: int, a: int) -> int:
        return self._expr({"app": {"fn": f, "arg": a}})

    def appN(self, f: int, args: list[int]) -> int:
        cur = f
        for a in args:
            cur = self.app(cur, a)
        return cur

    def lam(self, nm: str, ty: int, body: int) -> int:
        return self._expr({"lam": {"binderInfo": "default", "body": body, "name": self.name(nm), "type": ty}})

    def pi(self, nm: str, ty: int, body: int) -> int:
        return self._expr({"forallE": {"binderInfo": "default", "body": body, "name": self.name(nm), "type": ty}})

    def proj(self, tn: str, idx: int, struct_e: int) -> int:
        return self._expr({"proj": {"idx": idx, "struct": struct_e, "typeName": self.name(tn)}})

    def add_axiom(self, nm: str, ty: int, lparams: list[str] | None = None):
        self.recs.append({
            "axiom": {
                "isUnsafe": False,
                "levelParams": [self.name(p) for p in (lparams or [])],
                "name": self.name(nm),
                "type": ty,
            }
        })

    def add_def(self, nm: str, ty: int, val: int, hints=None, lparams: list[str] | None = None):
        if hints is None:
            hints = {"regular": 0}
        nid = self.name(nm)
        self.recs.append({
            "def": {
                "all": [nid],
                "hints": hints,
                "levelParams": [self.name(p) for p in (lparams or [])],
                "name": nid,
                "safety": "safe",
                "type": ty,
                "value": val,
            }
        })

    def add_thm(self, nm: str, ty: int, val: int, lparams: list[str] | None = None):
        self.recs.append({
            "thm": {
                "all": [self.name(nm)],
                "levelParams": [self.name(p) for p in (lparams or [])],
                "name": self.name(nm),
                "type": ty,
                "value": val,
            }
        })

    def add_nat(self):
        l1 = self.lsucc(0)
        eType = self.sort(l1)
        self.add_axiom("Nat", eType)
        eNat = self.const("Nat")
        self.add_axiom("Nat.zero", eNat)
        self.add_axiom("Nat.succ", self.pi("n", eNat, eNat))

    def add_eq(self):
        lu1 = self.lparam("u_1")
        lu = self.lparam("u")
        eSortU = self.sort(lu)
        eSortU1 = self.sort(lu1)
        eProp = self.sort(0)
        # Eq.{u} : (α : Sort u) -> α -> α -> Prop
        eq_ty = self.pi("α", eSortU, self.pi("a", self.bvar(0), self.pi("b", self.bvar(1), eProp)))
        # Eq.refl.{u} : (α : Sort u) -> (a : α) -> Eq.{u} α a a
        eEqU = self.const("Eq", [lu])
        eReflU = self.const("Eq.refl", [lu])
        refl_ty = self.pi("α", eSortU, self.pi("a", self.bvar(0),
                                               self.appN(eEqU, [self.bvar(1), self.bvar(0), self.bvar(0)])))
        # Eq.rec.{u_1, u} : (α : Sort u) -> (a : α) ->
        #   (motive : (x : α) -> Eq.{u} α a x -> Sort u_1) ->
        #   motive a (Eq.refl.{u} α a) ->
        #   (x : α) -> (t : Eq.{u} α a x) -> motive x t
        motive_ty = self.pi("x", self.bvar(1),
                            self.pi("h", self.appN(eEqU, [self.bvar(2), self.bvar(1), self.bvar(0)]), eSortU1))
        minor_ty = self.appN(self.bvar(0), [self.bvar(1), self.appN(eReflU, [self.bvar(2), self.bvar(1)])])
        rec_ty = self.pi("α", eSortU,
                         self.pi("a", self.bvar(0),
                                 self.pi("motive", motive_ty,
                                         self.pi("refl", minor_ty,
                                                 self.pi("x", self.bvar(3),
                                                         self.pi("t", self.appN(eEqU, [self.bvar(4), self.bvar(3), self.bvar(0)]),
                                                                 self.appN(self.bvar(3), [self.bvar(1), self.bvar(0)])))))))
        rec_rhs = self.lam("α", eSortU,
                           self.lam("a", self.bvar(0),
                                    self.lam("motive", motive_ty,
                                             self.lam("refl", minor_ty, self.bvar(0)))))
        nEq = self.name("Eq")
        nRefl = self.name("Eq.refl")
        nRec = self.name("Eq.rec")
        self.recs.append({
            "inductive": {
                "ctors": [{
                    "cidx": 0,
                    "induct": nEq,
                    "isUnsafe": False,
                    "levelParams": [self.name("u")],
                    "name": nRefl,
                    "numFields": 0,
                    "numParams": 2,
                    "type": refl_ty,
                }],
                "recs": [{
                    "all": [nEq],
                    "isUnsafe": False,
                    "k": True,
                    "levelParams": [self.name("u_1"), self.name("u")],
                    "name": nRec,
                    "numIndices": 1,
                    "numMinors": 1,
                    "numMotives": 1,
                    "numParams": 2,
                    "rules": [{"ctor": nRefl, "nfields": 0, "rhs": rec_rhs}],
                    "type": rec_ty,
                }],
                "types": [{
                    "all": [nEq],
                    "ctors": [nRefl],
                    "isRec": False,
                    "isReflexive": False,
                    "isUnsafe": False,
                    "levelParams": [self.name("u")],
                    "name": nEq,
                    "numIndices": 1,
                    "numNested": 0,
                    "numParams": 2,
                    "type": eq_ty,
                }],
            }
        })

    def add_proj_marker(self):
        """Add a harmless 1-field Box structure + projection decl so the file exercises `proj.mm0`."""
        l1 = self.lsucc(0)
        lu = self.lparam("u")
        eType = self.sort(l1)
        eSortU = self.sort(lu)
        eNat = self.const("Nat")
        eBox = self.const("Box")
        eMk = self.const("Box.mk")
        nBox = self.name("Box")
        nMk = self.name("Box.mk")
        nRec = self.name("Box.rec")
        motive_ty = self.pi("t", eBox, eSortU)
        minor_ty = self.pi("v", eNat, self.app(self.bvar(1), self.app(eMk, self.bvar(0))))
        rec_ty = self.pi("motive", motive_ty,
                         self.pi("mk", minor_ty,
                                 self.pi("t", eBox, self.app(self.bvar(2), self.bvar(0)))))
        rec_rhs = self.lam("motive", motive_ty,
                           self.lam("mk", minor_ty,
                                    self.lam("v", eNat, self.app(self.bvar(1), self.bvar(0)))))
        self.recs.append({
            "inductive": {
                "ctors": [{
                    "cidx": 0,
                    "induct": nBox,
                    "isUnsafe": False,
                    "levelParams": [],
                    "name": nMk,
                    "numFields": 1,
                    "numParams": 0,
                    "type": self.pi("v", eNat, eBox),
                }],
                "recs": [{
                    "all": [nBox],
                    "isUnsafe": False,
                    "k": False,
                    "levelParams": [self.name("u")],
                    "name": nRec,
                    "numIndices": 0,
                    "numMinors": 1,
                    "numMotives": 1,
                    "numParams": 0,
                    "rules": [{"ctor": nMk, "nfields": 1, "rhs": rec_rhs}],
                    "type": rec_ty,
                }],
                "types": [{
                    "all": [nBox],
                    "ctors": [nMk],
                    "isRec": False,
                    "isReflexive": False,
                    "isUnsafe": False,
                    "levelParams": [],
                    "name": nBox,
                    "numIndices": 0,
                    "numNested": 0,
                    "numParams": 0,
                    "type": eType,
                }],
            }
        })
        self.add_def("boxVal", self.pi("b", eBox, eNat), self.lam("b", eBox, self.proj("Box", 0, self.bvar(0))))

    def add_heavy_nat_chain(self, prefix: str, depth: int = 16, top_name: str = "heavy", top_hints=None):
        """Build a doubling chain `prefix0..prefix{depth}` whose full unfolding has >2^depth nodes."""
        eNat = self.const("Nat")
        eSucc = self.const("Nat.succ")
        eNatToNat = self.pi("n", eNat, eNat)
        # prefix0 n = Nat.succ n
        self.add_def(f"{prefix}0", eNatToNat, self.lam("n", eNat, self.app(eSucc, self.bvar(0))), hints={"regular": 0})
        for i in range(1, depth + 1):
            prev = self.const(f"{prefix}{i - 1}")
            nm = top_name if i == depth else f"{prefix}{i}"
            h = top_hints if (i == depth and top_hints is not None) else {"regular": i}
            # f_i n = f_{i-1} (f_{i-1} n)
            body = self.lam("n", eNat, self.app(prev, self.app(prev, self.bvar(0))))
            self.add_def(nm, eNatToNat, body, hints=h)

    def write(self, path: Path) -> Path:
        lines = [META_LINE] + [json.dumps(r, separators=(",", ":")) for r in self.recs]
        path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        return path


def parse_recon_steps(stdout: str) -> dict[str, int]:
    out = {}
    for ln in stdout.splitlines():
        m = re.match(r"^RECON\t(\S+)\tsteps=(\d+)$", ln)
        if m:
            out[m.group(1)] = int(m.group(2))
    return out


def verify_positive(
    tag: str,
    ndjson: Path,
    is_proj: bool,
    base_mmb: Path,
    joined_lib: str,
    work: Path,
    mm0_c: str,
    env: dict,
    max_test_steps: int | None = None,
    test_label: str = "test",
):
    out_dir = work / f"ver_{tag}"
    p = run(ARENA_BIN, "--verify-mmb", base_mmb, ndjson, out_dir, expect_code=0, expect_text="ACCEPT:", env=env)
    steps_map = parse_recon_steps(p.stdout)
    test_steps = steps_map.get(test_label, sum(steps_map.values()))
    if max_test_steps is not None:
        assert test_steps <= max_test_steps, f"{tag}: {test_label} took {test_steps} steps (> {max_test_steps})"
    mmb = out_dir / "out.mmb"
    # Independent statements + stock mm0-c + license + replay
    ind_mm0 = work / f"{tag}_ind.mm0"
    stmt_cmd = lake_env_cmd() + ["lean", "--run", "scripts/arena_statements.lean"]
    if is_proj:
        stmt_cmd.append("--proj")
    stmt_cmd += ["--mmb", str(mmb), str(ndjson), str(ind_mm0)]
    run(*stmt_cmd, cwd=LEAN, expect_code=0, env=env)
    spec_txt = ind_mm0.read_text(encoding="utf-8")
    imp = 'import "proj.mm0";' if is_proj else 'import "alpha.mm0";'
    assert spec_txt.count(imp) == 1
    run(mm0_c, mmb, stdin=spec_txt.replace(imp, joined_lib), expect_code=0, env=env)
    flag = ["--proj"] if is_proj else []
    run(ARENA_BIN, *flag, "--check-license", mmb, ndjson, expect_code=0, env=env)
    run(ARENA_BIN, *flag, "--replay-claims", mmb, ndjson, expect_code=0, env=env)
    print(f"  PASS {tag:34s} ACCEPT (0)  {test_label}_steps={test_steps:5d}  mmb={mmb.stat().st_size:7d} B")
    return mmb


def build_s1_same_head(is_proj: bool, path: Path) -> Path:
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    l1 = b.lsucc(0)
    eNat = b.const("Nat")
    eEq1 = b.const("Eq", [l1])
    eRefl1 = b.const("Eq.refl", [l1])
    b.add_def("idNat", b.pi("n", eNat, eNat), b.lam("n", eNat, b.bvar(0)), hints={"regular": 0})
    b.add_heavy_nat_chain("h", depth=16, top_name="heavy", top_hints={"regular": 20})
    eHeavy = b.const("heavy")
    eId = b.const("idNat")
    # theorem test (n : Nat) : Eq Nat (heavy (idNat n)) (heavy n) := Eq.refl Nat (heavy n)
    n0 = b.bvar(0)
    ty = b.pi("n", eNat, b.appN(eEq1, [eNat, b.app(eHeavy, b.app(eId, n0)), b.app(eHeavy, n0)]))
    val = b.lam("n", eNat, b.appN(eRefl1, [eNat, b.app(eHeavy, n0)]))
    b.add_thm("test", ty, val)
    return b.write(path)


def build_s2_height_order(is_proj: bool, path: Path) -> Path:
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    l1 = b.lsucc(0)
    eNat = b.const("Nat")
    eEq1 = b.const("Eq", [l1])
    eRefl1 = b.const("Eq.refl", [l1])
    b.add_def("idNat", b.pi("n", eNat, eNat), b.lam("n", eNat, b.bvar(0)), hints={"regular": 0})
    # `low` has a 2^16 heavy body but height regular(0)
    b.add_heavy_nat_chain("lo", depth=16, top_name="low", top_hints={"regular": 0})
    # `high` has height regular(5) and unfolds in 1 step to `low (idNat n)`
    eLow = b.const("low")
    eId = b.const("idNat")
    b.add_def("high", b.pi("n", eNat, eNat), b.lam("n", eNat, b.app(eLow, b.app(eId, b.bvar(0)))), hints={"regular": 5})
    eHigh = b.const("high")
    n0 = b.bvar(0)
    ty = b.pi("n", eNat, b.appN(eEq1, [eNat, b.app(eHigh, n0), b.app(eLow, n0)]))
    val = b.lam("n", eNat, b.appN(eRefl1, [eNat, b.app(eLow, n0)]))
    b.add_thm("test", ty, val)
    return b.write(path)


def build_s3_abbrev_before_regular(is_proj: bool, path: Path) -> Path:
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    l1 = b.lsucc(0)
    eNat = b.const("Nat")
    eEq1 = b.const("Eq", [l1])
    eRefl1 = b.const("Eq.refl", [l1])
    b.add_heavy_nat_chain("reg", depth=16, top_name="regHeavy", top_hints={"regular": 100})
    eReg = b.const("regHeavy")
    b.add_def("abbrWrap", b.pi("n", eNat, eNat), b.lam("n", eNat, b.app(eReg, b.bvar(0))), hints="abbrev")
    eAbbr = b.const("abbrWrap")
    n0 = b.bvar(0)
    ty = b.pi("n", eNat, b.appN(eEq1, [eNat, b.app(eAbbr, n0), b.app(eReg, n0)]))
    val = b.lam("n", eNat, b.appN(eRefl1, [eNat, b.app(eReg, n0)]))
    b.add_thm("test", ty, val)
    return b.write(path)


def build_s4_early_proof_irrel(is_proj: bool, path: Path) -> Path:
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    eProp = b.sort(0)
    b.add_axiom("P", eProp)
    eP = b.const("P")
    b.add_axiom("hp", eP)
    eHp = b.const("hp")
    # Build a 2^16 doubling proof-combinator chain `f_i (x : P) : P := f_{i-1} (f_{i-1} x)`
    ePToP = b.pi("x", eP, eP)
    b.add_def("pf0", ePToP, b.lam("x", eP, b.bvar(0)), hints={"regular": 0})
    for i in range(1, 17):
        prev = b.const(f"pf{i - 1}")
        nm = "heavyProofFn" if i == 16 else f"pf{i}"
        b.add_def(nm, ePToP, b.lam("x", eP, b.app(prev, b.app(prev, b.bvar(0)))), hints={"regular": i})
    eHeavyPf = b.const("heavyProofFn")
    eEq0 = b.const("Eq", [0])
    eRefl0 = b.const("Eq.refl", [0])
    # theorem test : Eq.{0} P (heavyProofFn hp) hp := Eq.refl.{0} P hp
    ty = b.appN(eEq0, [eP, b.app(eHeavyPf, eHp), eHp])
    val = b.appN(eRefl0, [eP, eHp])
    b.add_thm("test", ty, val)
    return b.write(path)


def build_s5_memo_diamond(is_proj: bool, path: Path) -> Path:
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    eNat = b.const("Nat")
    b.add_axiom("comb", b.pi("x", eNat, b.pi("y", eNat, eNat)))
    eComb = b.const("comb")
    # Build a depth-10 shared DAG of `comb d d` in NDJSON (1024 leaves if uncached, 11 distinct exprs!)
    cur = b.const("Nat.zero")
    for _ in range(10):
        cur = b.app(b.app(eComb, cur), cur)
    b.add_def("test", eNat, cur)
    return b.write(path)


def build_s6_unequal_refused(is_proj: bool, path: Path) -> Path:
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    l1 = b.lsucc(0)
    eNat = b.const("Nat")
    eSucc = b.const("Nat.succ")
    eEq1 = b.const("Eq", [l1])
    eRefl1 = b.const("Eq.refl", [l1])
    n0 = b.bvar(0)
    ty = b.pi("n", eNat, b.appN(eEq1, [eNat, b.app(eSucc, n0), n0]))
    val = b.lam("n", eNat, b.appN(eRefl1, [eNat, n0]))
    b.add_thm("bad_succ_eq_self", ty, val)
    return b.write(path)


def build_s8_discarded_arg(is_proj: bool, path: Path) -> Path:
    """`dropArg (heavy n) = dropArg (heavy (Nat.succ n))`: speculative same-head arg comparison
    must cap out and fall back to unfolding both `dropArg`s without exhausting the global budget."""
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    l1 = b.lsucc(0)
    eNat = b.const("Nat")
    eZero = b.const("Nat.zero")
    eSucc = b.const("Nat.succ")
    eEq1 = b.const("Eq", [l1])
    eRefl1 = b.const("Eq.refl", [l1])
    b.add_def("dropArg", b.pi("x", eNat, eNat), b.lam("x", eNat, eZero), hints={"regular": 1})
    b.add_heavy_nat_chain("da", depth=16, top_name="heavy", top_hints={"regular": 20})
    eDrop = b.const("dropArg")
    eHeavy = b.const("heavy")
    n0 = b.bvar(0)
    lhs = b.app(eDrop, b.app(eHeavy, n0))
    rhs = b.app(eDrop, b.app(eHeavy, b.app(eSucc, n0)))
    ty = b.pi("n", eNat, b.appN(eEq1, [eNat, lhs, rhs]))
    val = b.lam("n", eNat, b.appN(eRefl1, [eNat, rhs]))
    b.add_thm("test", ty, val)
    return b.write(path)


def build_s9_merged_stream_decline(is_proj: bool, path: Path) -> Path:
    """Emit > 8 KiB of RECON/BINARY stdout lines across 90 small definitions before declining,
    forcing C stdio block buffering to flush mid-buffer if stdout is not flushed before stderr."""
    b = Builder()
    b.add_nat()
    b.add_eq()
    if is_proj:
        b.add_proj_marker()
    l1 = b.lsucc(0)
    eNat = b.const("Nat")
    eZero = b.const("Nat.zero")
    eSucc = b.const("Nat.succ")
    eEq1 = b.const("Eq", [l1])
    eRefl1 = b.const("Eq.refl", [l1])
    for i in range(90):
        b.add_def(f"padding_decl_for_stdio_flush_check_{i:03d}", eNat, eZero, hints={"regular": 0})
    ty = b.appN(eEq1, [eNat, b.app(eSucc, eZero), eZero])
    val = b.appN(eRefl1, [eNat, eZero])
    b.add_thm("test", ty, val)
    return b.write(path)


def build_s7_proj_k_rule(path: Path) -> Path:
    """Test indexed-inductive iota (`Eq.rec`) + K-rule (`cast h a = a`) in a `proj` file."""
    b = Builder()
    b.add_nat()
    b.add_eq()
    b.add_proj_marker()
    l1 = b.lsucc(0)
    l2 = b.lsucc(l1)
    eType0 = b.sort(l1)
    eEq1 = b.const("Eq", [l1])
    eEq2 = b.const("Eq", [l2])
    eRefl1 = b.const("Eq.refl", [l1])
    # Eq.rec.{u, v} where u = 1 (target sort Type 0) and v = 2 (domain sort Type 1 for α : Type 0)
    eEqRec = b.const("Eq.rec", [l1, l2])
    # def cast0 (α β : Type 0) (h : Eq.{2} (Type 0) α β) (a : α) : β :=
    #   Eq.rec.{1, 2} (Type 0) α (fun (γ : Type 0) (_ : Eq (Type 0) α γ) => γ) a β h
    # In cast0 body: bvar 0 = a, bvar 1 = h, bvar 2 = β, bvar 3 = α
    motive = b.lam("γ", eType0, b.lam("_", b.appN(eEq2, [eType0, b.bvar(4), b.bvar(0)]), b.bvar(1)))
    cast_ty = b.pi("α", eType0, b.pi("β", eType0,
                   b.pi("h", b.appN(eEq2, [eType0, b.bvar(1), b.bvar(0)]),
                        b.pi("a", b.bvar(2), b.bvar(2)))))
    cast_val = b.lam("α", eType0, b.lam("β", eType0,
                     b.lam("h", b.appN(eEq2, [eType0, b.bvar(1), b.bvar(0)]),
                           b.lam("a", b.bvar(2),
                                 b.appN(eEqRec, [eType0, b.bvar(3), motive, b.bvar(0), b.bvar(2), b.bvar(1)])))))
    b.add_def("cast0", cast_ty, cast_val, hints={"regular": 1})
    eCast0 = b.const("cast0")
    # theorem test (α : Type 0) (h : Eq.{2} (Type 0) α α) (a : α) : Eq.{1} α (cast0 α α h a) a := Eq.refl.{1} α a
    # bvar 0 = a, bvar 1 = h, bvar 2 = α
    test_ty = b.pi("α", eType0,
                   b.pi("h", b.appN(eEq2, [eType0, b.bvar(0), b.bvar(0)]),
                        b.pi("a", b.bvar(1),
                             b.appN(eEq1, [b.bvar(2), b.appN(eCast0, [b.bvar(2), b.bvar(2), b.bvar(1), b.bvar(0)]), b.bvar(0)]))))
    test_val = b.lam("α", eType0,
                     b.lam("h", b.appN(eEq2, [eType0, b.bvar(0), b.bvar(0)]),
                           b.lam("a", b.bvar(1), b.appN(eRefl1, [b.bvar(2), b.bvar(0)]))))
    b.add_thm("test", test_ty, test_val)
    return b.write(path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work", type=Path, default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    args = ap.parse_args()

    assert ARENA_BIN.exists(), f"Missing {ARENA_BIN}; build arenaMM0 first"
    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    env = dict(os.environ)
    env["PATH"] = str(Path(mm0_c).parent) + ":" + str(Path(mm0_rs).parent) + ":" + env.get("PATH", "")

    print("=== 1. Pinned SHA-256 verification ===")
    for label, (path, expected) in PINNED_SHAS.items():
        actual = sha256_file(path)
        assert actual == expected, f"SHA mismatch on {label}: {actual} != {expected}"
        print(f"  PASS {label:18s} {actual[:16]}...")

    tmp_ctx = None
    if args.work is not None:
        work = args.work
        work.mkdir(parents=True, exist_ok=True)
    else:
        tmp_ctx = tempfile.TemporaryDirectory(prefix="search_upgrade_work_")
        work = Path(tmp_ctx.name)

    try:
        alpha_mmb = work / "alpha_base.mmb"
        proj_mmb = work / "proj_base.mmb"
        run(mm0_rs, "compile", HERE / "alpha.mm0", alpha_mmb, env=env)
        run(mm0_rs, "compile", HERE / "proj.mm0", proj_mmb, env=env)

        core_text = (HERE / "core.mm0").read_text(encoding="utf-8")
        alpha_text = (HERE / "alpha.mm0").read_text(encoding="utf-8")
        proj_text = (HERE / "proj.mm0").read_text(encoding="utf-8")
        joined_alpha = alpha_text.replace('import "core.mm0";', core_text)
        joined_proj = proj_text.replace('import "alpha.mm0";', joined_alpha)

        print("\n=== 2. Unified search controls on BOTH core (`alpha.mm0`) and proj (`proj.mm0`) ===")
        for route, is_proj, base_mmb, joined_lib in [
            ("core", False, alpha_mmb, joined_alpha),
            ("proj", True, proj_mmb, joined_proj),
        ]:
            # S1: same-head args before unfold (must NOT unfold 2^16 `heavy`)
            p1 = build_s1_same_head(is_proj, work / f"s1_{route}.ndjson")
            verify_positive(f"S1_same_head_{route}", p1, is_proj, base_mmb, joined_lib, work, mm0_c, env, max_test_steps=2000)

            # S2: height-ordered lazy delta (`regular 5` before `regular 0`)
            p2 = build_s2_height_order(is_proj, work / f"s2_{route}.ndjson")
            verify_positive(f"S2_height_order_{route}", p2, is_proj, base_mmb, joined_lib, work, mm0_c, env, max_test_steps=2000)

            # S3: `abbrev` before `regular 100`
            p3 = build_s3_abbrev_before_regular(is_proj, work / f"s3_{route}.ndjson")
            verify_positive(f"S3_abbrev_first_{route}", p3, is_proj, base_mmb, joined_lib, work, mm0_c, env, max_test_steps=2000)

            # S4: early proof irrelevance before evaluating 2^16 `heavyProofFn`
            p4 = build_s4_early_proof_irrel(is_proj, work / f"s4_{route}.ndjson")
            verify_positive(f"S4_early_proofIrrel_{route}", p4, is_proj, base_mmb, joined_lib, work, mm0_c, env, max_test_steps=2000)

            # S5: memoized DAG sharing + deterministic `--prove-mmb`
            p5 = build_s5_memo_diamond(is_proj, work / f"s5_{route}.ndjson")
            verify_positive(f"S5_memo_diamond_{route}", p5, is_proj, base_mmb, joined_lib, work, mm0_c, env, max_test_steps=500)
            out_a = work / f"s5_{route}_a.mmb"
            out_b = work / f"s5_{route}_b.mmb"
            run(ARENA_BIN, "--prove-mmb", base_mmb, p5, out_a, expect_code=0, env=env)
            run(ARENA_BIN, "--prove-mmb", base_mmb, p5, out_b, expect_code=0, env=env)
            assert out_a.read_bytes() == out_b.read_bytes(), f"S5_{route}: nondeterministic MMB bytes"
            print(f"  PASS S5_deterministic_{route:20s} byte-identical ({out_a.stat().st_size} B)")

            # S6: negative control (unequal terms declined cleanly)
            p6 = build_s6_unequal_refused(is_proj, work / f"s6_{route}.ndjson")
            run(ARENA_BIN, "--verify-mmb", base_mmb, p6, work / f"ver_s6_{route}",
                expect_code=2, expect_text="DECLINE:", env=env)
            print(f"  PASS S6_unequal_refused_{route:18s} DECLINE (2)")

            # S8: discarded-argument speculative fallback (`dropArg (heavy n) = dropArg (heavy (succ n))`)
            p8 = build_s8_discarded_arg(is_proj, work / f"s8_{route}.ndjson")
            verify_positive(f"S8_discarded_arg_{route}", p8, is_proj, base_mmb, joined_lib, work, mm0_c, env, max_test_steps=10000)

            # S9: merged stdout+stderr redirected to a single file (> 8 KiB stdout before DECLINE)
            p9 = build_s9_merged_stream_decline(is_proj, work / f"s9_merged_{route}.ndjson")
            merged_log = work / f"s9_merged_{route}.log"
            with merged_log.open("wb") as fh:
                proc_m = subprocess.run(
                    [str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(p9), str(work / f"ver_s9_{route}")],
                    stdout=fh,
                    stderr=subprocess.STDOUT,
                    env=env,
                    timeout=120,
                )
            assert proc_m.returncode == 2, f"S9_merged_{route}: expected rc=2, got {proc_m.returncode}"
            merged_txt = merged_log.read_text(encoding="utf-8")
            assert len(merged_txt) > 4096, f"S9_merged_{route}: expected > 4 KiB output to exercise stdio buffering, got {len(merged_txt)} B"
            nonempty = [ln for ln in merged_txt.splitlines() if ln.strip()]
            assert nonempty and nonempty[-1].startswith("DECLINE: "), (
                f"S9_merged_{route}: verdict line missing or spliced (last 3 lines: {nonempty[-3:]})"
            )
            assert "DECLINE:" not in "\n".join(nonempty[:-1]), (
                f"S9_merged_{route}: unexpected earlier DECLINE line in merged output"
            )
            print(f"  PASS S9_merged_streams_{route:19s} DECLINE (2), clean final line ({len(merged_txt)} B merged)")

        # S7: indexed-inductive iota + K-rule on `proj.mm0`
        p7 = build_s7_proj_k_rule(work / "s7_proj_k_rule.ndjson")
        verify_positive("S7_proj_indexed_iota_K_rule", p7, True, proj_mmb, joined_proj, work, mm0_c, env, max_test_steps=15000)

        print("\n=== 3. Formal `#print axioms` audit ===")
        audit_src = (
            "import Mettapedia.Languages.MM0.LeanLogic.BoundedReconstruct\n"
            "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity\n"
            + "".join(f"#print axioms {t}\n" for t in AUDIT_THEOREMS)
        )
        r_ax = run(*lake_env_cmd(), "lean", "--stdin", cwd=LEAN, stdin=audit_src, expect_code=0, env=env)
        normalized = re.sub(r"\n\s+", " ", r_ax.stdout + "\n" + r_ax.stderr)
        for t in AUDIT_THEOREMS:
            m = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", normalized)
            if not m:
                if f"'{t}' does not depend on any axioms" in normalized:
                    axs = set()
                else:
                    raise SystemExit(f"Missing #print axioms output for {t}:\n{normalized}")
            else:
                axs = {x.strip() for x in m.group(1).split(",") if x.strip()}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms on {t}: {bad}"
            print(f"  AXIOMS OK  {t.split('.')[-1]:44s} {sorted(axs)}")

        print("\nALL UNIFIED SEARCH-UPGRADE GATE CHECKS PASSED!")
    finally:
        if tmp_ctx is not None:
            tmp_ctx.cleanup()


if __name__ == "__main__":
    main()
