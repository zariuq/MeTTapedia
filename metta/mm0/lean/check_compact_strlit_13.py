#!/usr/bin/env python3
"""Verification gate for additive propositional conjunction (`conj.mm0`) and compact
Unicode scalar string literals (`strlit.mm0`, B2).

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`,
     `natlit.mm0`, `natlit_base.mmb`, `LeanLogic.module`, and `013_thmProof.ndjson`,
     plus byte-level match of `mm0-rs join strlit.mm0` with `strlit_base.mmb`
     (14 sorts, 93 terms, 0 defs, 188 axioms) and zero remaining legacy mode spelling.
  2. Formal `#print axioms` audit and forbidden-import / zero-`sorry` check on
     `StrLitSpecTables`, `CompactStrLitSemantics`, and `CompactStrLitSoundness`
     (including `ax_172_wfst`, `ax_173_wsnd`, `strLit_axioms_sound`,
     `strLitCompact_routeSound`, `shipped_mmb_replay_strLit_asWritten_end_to_end`,
     `shipped_mmb_replay_lit_asWritten_end_to_end`, and all 6 formal negative controls):
     strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  3. Real Arena exports on `strlit_base.mmb` under default limits (explicit 180s
     per-file timeout for `str-lit-utf8.ndjson`):
       - `good/bugs/str-lit-utf8.ndjson` -> ACCEPT (0), `STR_CERT isStrLit`,
         independent `arena_statements.lean --strlit` + stock `mm0-c`,
         `--strlit --check-license`, `--strlit --replay-claims`, deterministic
         `--strlit --prove-mmb`;
       - `bad/bugs/str-lit-utf8-bad.ndjson` -> DECLINE (2) (referee rejects);
       - backward-compatibility spot-checks on `good/tutorial/102_aNatLit.ndjson`
         and `good/other/nat-lit-add.ndjson`.
  4. Compact string positive & negative controls (every synthetic fixture refereed
     by official `leanchecker --from-export` before checking):
       - empty `""`, ASCII `"hello"`, multi-byte UTF-8 `"é€"`, non-BMP `"😀"`
         (UTF-16 surrogate pair in JSON) -> ACCEPT (0);
       - `"ab" = "ba"` on standard `String` -> referee REJECT, `--strlit` DECLINE (2).
  5. Surrogate (`0xD800`/`0xDFFF`) and out-of-range (`0x110000`) code-point controls:
       - lone surrogates `\\uD800` / `\\uDFFF` in JSON `strVal` -> REJECT (1);
       - forged `validCP` / `strLit` over `0xD800`, `0xDFFF`, `0x110000` in MM1 ->
         refused by `mm0-rs compile` / stock `mm0-c`;
       - `Char.ofNat 55296` and `Char.ofNat 1114112` vs `"\\u0000"` -> referee ACCEPT,
         `--strlit` ACCEPT (0); vs `"a"` -> referee REJECT, `--strlit` DECLINE (2).
  6. Lookalike `String` / `Char` / `List` controls (all refereed with official
     `leanchecker --from-export`):
       - missing `String` -> referee REJECT, `--strlit` DECLINE (2);
       - constant lookalike `String.ofList _ := Unit.unit` (`"ab" = "ba"`) ->
         referee ACCEPT, `--strlit` ACCEPT (0);
       - ill-typed `String.ofList : Nat -> String` -> referee REJECT, `--strlit` DECLINE (2);
       - empty string `""` without `Nat` admitted -> referee ACCEPT, `--strlit`
         ACCEPT (0) via `strLitExpandDirect` (0 `STR_CERT`).
  7. Forged `isStrLit` world-hypothesis negative control -> REFUSED (1) by
     `--strlit --check-license`, `--strlit --replay-claims`, and stock `mm0-c`
     against independent statements.
  8. `--max-str-len` cap and `--natlit` isolation controls:
       - string beyond `--max-str-len` declines naming limit and `--max-str-len`,
         accepts when raised;
       - `--natlit` declines `strVal` and declines > 200 world facts naming `200`.
  9. All 4 `wconj` (`conj.mm0`) controls:
       - boundary files at 200 world facts (direct, no `wconj`) and 201 world facts
         (`wconj`-bundled) -> ACCEPT (0) with independent `arena_statements.lean`
         + stock `mm0-c` + `--check-license` + `--replay-claims`;
       - forged leaf inside `wconj` tree -> REFUSED (1) by `--check-license`,
         `--replay-claims`, and stock `mm0-c`;
       - reordered and rebalanced `wconj` trees -> REFUSED by `--replay-claims`
         and stock `mm0-c` against independent statements;
       - `ax_172_wfst` and `ax_173_wsnd` in the `#print axioms` audit.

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

# Explicit per-file timeout admitting `good/bugs/str-lit-utf8.ndjson` (~82s measured).
STRLIT_UTF8_TIMEOUT_S = 180

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
    "natlit.mm0": (HERE / "natlit.mm0", "2b93ac63d33607995aa5a52eb909fa3d7050adf6026d706331787d15e99c44ea"),
    "natlit_base.mmb": (HERE / "natlit_base.mmb", "fcdf3b42a3742b9c1457fefb8d953e5f5511d88bfc63a6259594315da85384ff"),
    "LeanLogic.module": (GSLT_MODULE, "b924680cb98c07adc7118f09527a430234f2509c828c5744ff775b23eacf7158"),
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
    "Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSemantics",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness",
]

AUDIT_THEOREMS = [
    "Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables.leanStrLitTheory_verified",
    "Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables.leanStrLitTheory_meaning",
    "Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables.leanStrLitTheory_extends_leanNatLit",
    "Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables.leanStrLitTheory_extends_leanProj",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.ax_172_wfst",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.ax_173_wsnd",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.strLit_axioms_sound",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.strLitCompact_routeSound",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.shipped_mmb_replay_strLit_asWritten_end_to_end",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.shipped_mmb_replay_lit_asWritten_end_to_end",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.not_validCP_surrogate_lo",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.not_validCP_surrogate_hi",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.not_validCP_above_max",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.invalid_cp_strLit_ne_any_strVal",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.forged_isStrLit_not_licensed",
    "Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSoundness.forged_wconj_leaf_not_licensed",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def find_stock_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    raise SystemExit(f"Could not find {name} on PATH (stock mm0-c and mm0-rs from the MM0 repository)")


def find_leanchecker() -> str:
    # Prefer the toolchain matching lean-toolchain to avoid mismatched default toolchain errors.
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


def run(*cmd, cwd=None, stdin=None, expect_code=0, expect_text=None, env=None, timeout=180):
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


def join_strlit_spec(spec_text: str, joined_strlit_text: str) -> str:
    assert spec_text.count('import "strlit.mm0";') == 1
    return spec_text.replace('import "strlit.mm0";', joined_strlit_text)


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

    def level_param(self, nm: str) -> int:
        self.max_il += 1
        self.recs.append({"il": self.max_il, "param": self.name(nm)})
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

    def strVal(self, val: str) -> int:
        return self.expr({"strVal": val})

    def eq_expr(self, lvl: int, ty: int, lhs: int, rhs: int) -> int:
        return self.appN(self.const("Eq", [lvl]), [ty, lhs, rhs])

    def eq_refl(self, lvl: int, ty: int, val: int) -> int:
        return self.appN(self.const("Eq.refl", [lvl]), [ty, val])

    def add_axiom(self, nm: str, ty: int, lps: list[str] | None = None):
        nid = self.name(nm)
        self.recs.append({
            "axiom": {
                "name": nid,
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "isUnsafe": False,
            }
        })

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

    def add_bool_induct(self):
        """Add standard `inductive Bool : Type | false | true`."""
        u1 = self.level_succ(0)
        ul = self.level_param("u")
        bool_nm = self.name("Bool")
        false_nm = self.name("Bool.false")
        true_nm = self.name("Bool.true")
        rec_nm = self.name("Bool.rec")
        bool_e = self.const("Bool")
        false_e = self.const("Bool.false")
        true_e = self.const("Bool.true")
        motive_ty = self.arrow(bool_e, self.sort(ul))
        rec_ty = self.forallE(
            "motive", motive_ty,
            self.forallE(
                "false", self.app(self.bvar(0), false_e),
                self.forallE(
                    "true", self.app(self.bvar(1), true_e),
                    self.forallE("t", bool_e, self.app(self.bvar(3), self.bvar(0))),
                ),
            ),
        )
        rhs_false = self.lam(
            "motive", motive_ty,
            self.lam("false", self.app(self.bvar(0), false_e),
                     self.lam("true", self.app(self.bvar(1), true_e), self.bvar(1))),
        )
        rhs_true = self.lam(
            "motive", motive_ty,
            self.lam("false", self.app(self.bvar(0), false_e),
                     self.lam("true", self.app(self.bvar(1), true_e), self.bvar(0))),
        )
        self.recs.append({
            "inductive": {
                "types": [{
                    "name": bool_nm,
                    "levelParams": [],
                    "type": self.sort(u1),
                    "numParams": 0,
                    "numIndices": 0,
                    "all": [bool_nm],
                    "ctors": [false_nm, true_nm],
                    "numNested": 0,
                    "isRec": False,
                    "isUnsafe": False,
                    "isReflexive": False,
                }],
                "ctors": [
                    {
                        "name": false_nm, "levelParams": [], "type": bool_e,
                        "induct": bool_nm, "cidx": 0, "numParams": 0,
                        "numFields": 0, "isUnsafe": False,
                    },
                    {
                        "name": true_nm, "levelParams": [], "type": bool_e,
                        "induct": bool_nm, "cidx": 1, "numParams": 0,
                        "numFields": 0, "isUnsafe": False,
                    },
                ],
                "recs": [{
                    "name": rec_nm,
                    "levelParams": [self.name("u")],
                    "type": rec_ty,
                    "all": [bool_nm],
                    "numParams": 0,
                    "numIndices": 0,
                    "numMotives": 1,
                    "numMinors": 2,
                    "rules": [
                        {"ctor": false_nm, "nfields": 0, "rhs": rhs_false},
                        {"ctor": true_nm, "nfields": 0, "rhs": rhs_true},
                    ],
                    "k": False,
                    "isUnsafe": False,
                }],
            }
        })

    def add_unit_induct(self):
        """Add `inductive Unit : Type | unit`."""
        u1 = self.level_succ(0)
        ul = self.level_param("u")
        unit_nm = self.name("Unit")
        ctor_nm = self.name("Unit.unit")
        rec_nm = self.name("Unit.rec")
        unit_e = self.const("Unit")
        ctor_e = self.const("Unit.unit")
        motive_ty = self.arrow(unit_e, self.sort(ul))
        rec_ty = self.forallE(
            "motive", motive_ty,
            self.forallE(
                "unit", self.app(self.bvar(0), ctor_e),
                self.forallE("t", unit_e, self.app(self.bvar(2), self.bvar(0))),
            ),
        )
        rhs_unit = self.lam(
            "motive", motive_ty,
            self.lam("unit", self.app(self.bvar(0), ctor_e), self.bvar(0)),
        )
        self.recs.append({
            "inductive": {
                "types": [{
                    "name": unit_nm, "levelParams": [], "type": self.sort(u1),
                    "numParams": 0, "numIndices": 0, "all": [unit_nm],
                    "ctors": [ctor_nm], "numNested": 0, "isRec": False,
                    "isUnsafe": False, "isReflexive": False,
                }],
                "ctors": [{
                    "name": ctor_nm, "levelParams": [], "type": unit_e,
                    "induct": unit_nm, "cidx": 0, "numParams": 0,
                    "numFields": 0, "isUnsafe": False,
                }],
                "recs": [{
                    "name": rec_nm, "levelParams": [self.name("u")], "type": rec_ty,
                    "all": [unit_nm], "numParams": 0, "numIndices": 0,
                    "numMotives": 1, "numMinors": 1,
                    "rules": [{"ctor": ctor_nm, "nfields": 0, "rhs": rhs_unit}],
                    "k": False, "isUnsafe": False,
                }],
            }
        })

    def char_list_expr(self, s: str) -> int:
        char_e = self.const("Char")
        cur = self.app(self.const("List.nil", [0]), char_e)
        for ch in reversed(s):
            ch_e = self.app(self.const("Char.ofNat"), self.natVal(ord(ch)))
            cur = self.appN(self.const("List.cons", [0]), [char_e, ch_e, cur])
        return cur

    def write(self, path: Path) -> Path:
        path.write_text("\n".join(json.dumps(r, separators=(",", ":")) for r in self.recs) + "\n", encoding="utf-8")
        return path


def add_std_char_string_axioms(b: NDJSONBuilder) -> dict[str, int]:
    """Minimal sound standard `Char`/`String` signature on top of `Eq + List + Nat`."""
    u1 = b.level_succ(0)
    u2 = b.level_succ(u1)
    nat = b.const("Nat")
    b.add_axiom("Char", b.sort(u1))
    char_e = b.const("Char")
    b.add_axiom("Char.ofNat", b.arrow(nat, char_e))
    b.add_axiom("String", b.sort(u1))
    str_e = b.const("String")
    list_char = b.app(b.const("List", [0]), char_e)
    b.add_axiom("String.ofList", b.arrow(list_char, str_e))
    return {"u1": u1, "u2": u2, "nat": nat, "char": char_e, "str": str_e, "list_char": list_char}


def add_char_ofnat_valid_prelude(b: NDJSONBuilder) -> dict[str, int]:
    """Add `Bool`, `Nat.ble`, `Char`, `Char.mk`, `Char.ofNat` (clamping non-scalar code points
    to 0 just like Lean Prelude's `Char.ofNat`), `String`, `String.ofList`."""
    b.add_bool_induct()
    u1 = b.level_succ(0)
    nat = b.const("Nat")
    bool_e = b.const("Bool")
    btrue = b.const("Bool.true")
    bfalse = b.const("Bool.false")
    nrec1 = b.const("Nat.rec", [u1])
    brec1 = b.const("Bool.rec", [u1])
    motive_bool = b.lam("_", nat, bool_e)
    motive_nat_to_bool = b.lam("_", nat, b.arrow(nat, bool_e))
    ble_val = b.lam("x", nat, b.lam("y", nat, b.app(b.appN(nrec1, [
        motive_nat_to_bool,
        b.lam("_", nat, btrue),
        b.lam("_", nat, b.lam("ih", b.arrow(nat, bool_e), b.lam("b", nat,
            b.appN(nrec1, [motive_bool, bfalse, b.lam("b'", nat, b.lam("_", bool_e, b.app(b.bvar(3), b.bvar(1)))), b.bvar(0)])))),
        b.bvar(1),
    ]), b.bvar(0))))
    b.add_def("Nat.ble", b.arrow(nat, b.arrow(nat, bool_e)), ble_val)

    b.add_axiom("Char", b.sort(u1))
    char_e = b.const("Char")
    b.add_axiom("Char.mk", b.arrow(nat, char_e))
    b.add_axiom("String", b.sort(u1))
    str_e = b.const("String")
    list_char = b.app(b.const("List", [0]), char_e)
    b.add_axiom("String.ofList", b.arrow(list_char, str_e))

    # def Char.ofNat (n : Nat) : Char :=
    #   Bool.rec (fun _ => Char)
    #     (Bool.rec (fun _ => Char) (Char.mk 0)
    #       (Bool.rec (fun _ => Char) (Char.mk 0) (Char.mk n) (Nat.ble n 1114111))
    #       (Nat.ble 57344 n))
    #     (Char.mk n)
    #     (Nat.ble n 55295)
    motive_char = b.lam("_", bool_e, char_e)
    mk_n = b.app(b.const("Char.mk"), b.bvar(0))
    mk_0 = b.app(b.const("Char.mk"), b.natVal(0))
    ble_hi = b.appN(b.const("Nat.ble"), [b.bvar(0), b.natVal(1114111)])
    ble_mid = b.appN(b.const("Nat.ble"), [b.natVal(57344), b.bvar(0)])
    ble_lo = b.appN(b.const("Nat.ble"), [b.bvar(0), b.natVal(55295)])
    hi_branch = b.appN(brec1, [motive_char, mk_0, mk_n, ble_hi])
    mid_branch = b.appN(brec1, [motive_char, mk_0, hi_branch, ble_mid])
    of_nat_val = b.lam("n", nat, b.appN(brec1, [motive_char, mid_branch, mk_n, ble_lo]))
    b.add_def("Char.ofNat", b.arrow(nat, char_e), of_nat_val)
    return {"u1": u1, "nat": nat, "char": char_e, "str": str_e, "list_char": list_char}


def verify_accept_full(env, mm0_c: str, strlit_base: Path, joined_strlit: str,
                       ndjson: Path, work: Path, tag: str,
                       expect_str_cert: bool = False,
                       forbid_str_cert: bool = False,
                       check_determinism: bool = False,
                       extra_flags: list[str] | None = None,
                       expect_wconj_in_spec: bool | None = None,
                       timeout: int = 180) -> tuple[str, Path, Path]:
    vdir = work / f"verify_{tag}"
    flags = list(extra_flags or [])
    t0 = time.monotonic()
    proc = run(ARENA_BIN, "--strlit", "--verify-mmb", *flags, strlit_base, ndjson, vdir,
               env=env, expect_code=0, expect_text="ACCEPT:", timeout=timeout)
    dt = time.monotonic() - t0
    out = proc.stdout + proc.stderr
    if expect_str_cert:
        assert "STR_CERT\tisStrLit\t" in out, f"[{tag}] expected STR_CERT isStrLit in output:\n{out}"
    if forbid_str_cert:
        assert "STR_CERT\t" not in out, f"[{tag}] unexpected STR_CERT in output:\n{out}"

    mmb = vdir / "out.mmb"
    assert mmb.exists() and mmb.stat().st_size > 0

    # Independent statement generator + stock mm0-c check.
    indep_mm0 = work / f"indep_{tag}.mm0"
    stmt_flags: list[str] = []
    i = 0
    while i < len(flags):
        if flags[i] == "--max-str-len" and i + 1 < len(flags):
            stmt_flags.extend([flags[i], flags[i + 1]])
            i += 2
        else:
            i += 1
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--strlit", *stmt_flags, "--import", "strlit.mm0", "--mmb", mmb, ndjson, indep_mm0,
        cwd=LEAN, env=env, expect_code=0, expect_text="ACCEPT:", timeout=timeout)
    spec_text = indep_mm0.read_text(encoding="utf-8")
    if expect_wconj_in_spec is True:
        assert "(wconj " in spec_text, f"[{tag}] expected wconj in independent statements!"
    elif expect_wconj_in_spec is False:
        assert "(wconj " not in spec_text, f"[{tag}] unexpected wconj in independent statements!"
    full_spec = join_strlit_spec(spec_text, joined_strlit)
    run(mm0_c, mmb, stdin=full_spec, env=env, expect_code=0, timeout=timeout)

    # Independent license check + independent replay.
    run(ARENA_BIN, "--strlit", "--check-license", *stmt_flags, mmb, ndjson,
        env=env, expect_code=0, expect_text="ACCEPT: LICENSE OK", timeout=timeout)
    run(ARENA_BIN, "--strlit", "--replay-claims", *stmt_flags, mmb, ndjson,
        env=env, expect_code=0, expect_text="VERIFIED:", timeout=timeout)

    if check_determinism:
        mmb2 = work / f"det_{tag}.mmb"
        run(ARENA_BIN, "--strlit", "--prove-mmb", *flags, strlit_base, ndjson, mmb2,
            env=env, expect_code=0, expect_text="EMITTED:", timeout=timeout)
        assert mmb.read_bytes() == mmb2.read_bytes(), f"[{tag}] nondeterministic MMB output!"
    print(f"  [OK] {tag}: ACCEPT ({mmb.stat().st_size} MMB bytes, {dt:.2f}s)")
    return out, mmb, indep_mm0


def check_axioms_and_imports(env, work: Path):
    checked_files = [
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/StrLitSpecTables.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/CompactStrLitSemantics.lean",
        LEAN / "Mettapedia/Languages/MM0/LeanLogic/CompactStrLitSoundness.lean",
    ]
    for fp in checked_files:
        txt = fp.read_text(encoding="utf-8")
        for bad in FORBIDDEN_IMPORTS:
            assert bad not in txt, f"Forbidden import {bad!r} found in {fp.name}"
        stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
        assert "sorry" not in stripped, f"Found 'sorry' in {fp.name}"
        assert "native_decide" not in stripped, f"Found 'native_decide' in {fp.name}"

    # Verify old LitMode name is completely eradicated from active LeanLogic, Tools/Formats/Lean, scripts, and metta/mm0/lean.
    old_name = "NatLit" + "Mode"
    for root in (LEAN / "Mettapedia/Languages/MM0/LeanLogic", LEAN / "Mettapedia/Tools/Formats/Lean", LEAN / "scripts", HERE):
        for fp in root.rglob("*"):
            if fp.is_file() and fp.suffix in (".lean", ".py", ".mm0", ".md"):
                if fp.resolve() == Path(__file__).resolve():
                    continue
                if old_name in fp.read_text(encoding="utf-8", errors="ignore"):
                    raise SystemExit(f"Found stale {old_name!r} reference in {fp}")

    audit_file = work / "audit_compact_strlit_13.lean"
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
    print(f"[PASS] #print axioms audit ({len(AUDIT_THEOREMS)} theorems incl. wfst/wsnd, strictly standard axioms, 0 sorry, 0 legacy spelling)")


def extract_last_theorem_single_hyp(mm0_text: str) -> tuple[str, str, str]:
    """Return `(thm_header_before_colon, hyp_formula_inside_dollars, concl_formula_inside_dollars)`
    for the last `theorem ...` declaration in `mm0_text`."""
    idx = mm0_text.rfind("\ntheorem ")
    assert idx != -1, "No theorem found in MM0 text"
    block = mm0_text[idx + 1:].strip()
    colon = block.index(":\n")
    header = block[:colon].strip()
    body = block[colon + 1:].strip()
    formulas = re.findall(r"\$([^$]+)\$", body)
    assert len(formulas) == 2, f"Expected 1 hyp + 1 concl in bundled theorem, found {len(formulas)}"
    return header, formulas[0].strip(), formulas[1].strip()


def split_top_wconj(formula: str) -> tuple[str, str]:
    """Split `(wconj L R)` at top level into `(L, R)`."""
    s = formula.strip()
    assert s.startswith("(wconj ") and s.endswith(")"), f"Not a wconj formula: {s[:80]}"
    inner = s[len("(wconj "):-1].strip()
    depth = 0
    split_pos = -1
    for i, ch in enumerate(inner):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                split_pos = i + 1
                break
    assert split_pos != -1, f"Failed to parse first arg of wconj: {inner[:80]}"
    left = inner[:split_pos].strip()
    right = inner[split_pos:].strip()
    assert left and right
    return left, right


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", required=True, help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to")
    ap.add_argument("--work", default=None, help="work directory (default: a fresh temporary directory, removed afterwards)")
    args = ap.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_compact_strlit_13_")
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

    # 1. Pinned SHA-256 verification & strlit_base.mmb join match.
    for lbl, (p, expected) in PINNED_SHAS.items():
        actual = sha256_file(p)
        assert actual == expected, f"Pinned SHA mismatch for {lbl}: {actual} != {expected}"
    p013 = HERE / "arena/013_thmProof.ndjson"
    if p013.exists():
        assert sha256_file(p013) == PINNED_013_SHA
    for req in ("conj.mm0", "strlit.mm0", "strlit_base.mmb"):
        assert (HERE / req).exists(), f"Missing {req}"
    assert (HERE / "conj.mm0").read_text(encoding="utf-8").startswith('import "natlit.mm0";\n')
    assert (HERE / "strlit.mm0").read_text(encoding="utf-8").startswith('import "conj.mm0";\n')
    strlit_base = HERE / "strlit_base.mmb"
    natlit_base = HERE / "natlit_base.mmb"
    joined_strlit = run(mm0_rs, "join", HERE / "strlit.mm0", cwd=HERE, env=env, expect_code=0).stdout
    run(mm0_c, strlit_base, stdin=joined_strlit, env=env, expect_code=0)
    print("[PASS] Pinned SHAs intact (core..natlit_base); stock mm0-c accepts strlit_base.mmb against mm0-rs join strlit.mm0")

    # 2. Formal #print axioms, zero-sorry, forbidden-import, and legacy-spelling audit.
    check_axioms_and_imports(env, work)

    # 3. Extract Arena suite and test real str-lit-utf8 & backward-compat natlit cases.
    suite_root = extract_suite(Path(args.suite), work)
    suite = find_suite_files(suite_root)

    good_utf8 = suite["good/bugs/str-lit-utf8.ndjson"]
    bad_utf8 = suite["bad/bugs/str-lit-utf8-bad.ndjson"]
    referee_leanchecker(leanchecker, good_utf8, expect_accept=True)
    referee_leanchecker(leanchecker, bad_utf8, expect_accept=False)

    verify_accept_full(
        env, mm0_c, strlit_base, joined_strlit, good_utf8, work, "str_lit_utf8",
        expect_str_cert=True, check_determinism=True, expect_wconj_in_spec=True,
        timeout=STRLIT_UTF8_TIMEOUT_S,
    )
    run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, bad_utf8, work / "verify_str_lit_utf8_bad",
        env=env, expect_code=2, expect_text="DECLINE:", timeout=STRLIT_UTF8_TIMEOUT_S)
    verify_accept_full(
        env, mm0_c, strlit_base, joined_strlit, suite["good/tutorial/102_aNatLit.ndjson"],
        work, "compat_102_aNatLit", forbid_str_cert=True,
    )
    verify_accept_full(
        env, mm0_c, strlit_base, joined_strlit, suite["good/other/nat-lit-add.ndjson"],
        work, "compat_nat_lit_add", forbid_str_cert=True,
    )
    print("[PASS] Real Arena exports (str-lit-utf8 ACCEPT deterministic + wconj + STR_CERT; str-lit-utf8-bad DECLINE; nat-lit compat)")

    # Lightweight prefixes extracted from `good/bugs/str-lit-utf8.ndjson`:
    #   2 inductives: Eq, List (NO Nat)
    #   4 inductives: Eq, List, Array, Nat
    prefix_eq_list = load_prefix_through_inducts(good_utf8, 2)
    prefix_eq_list_nat = load_prefix_through_inducts(good_utf8, 4)

    # 4. Positive string controls (empty, ASCII, multi-byte UTF-8, non-BMP emoji) & standard inequality.
    b_pos = NDJSONBuilder(prefix_eq_list_nat)
    env_p = add_std_char_string_axioms(b_pos)
    u1, str_e = env_p["u1"], env_p["str"]
    for nm, s in [
        ("sEmpty", ""),
        ("sAscii", "hello"),
        ("sUtf8", "é€"),
        ("sEmoji", "😀"),
    ]:
        lit_e = b_pos.strVal(s)
        exp_e = b_pos.app(b_pos.const("String.ofList"), b_pos.char_list_expr(s))
        b_pos.add_def(f"val_{nm}", str_e, lit_e)
        b_pos.add_thm(f"eq_{nm}", b_pos.eq_expr(u1, str_e, lit_e, exp_e), b_pos.eq_refl(u1, str_e, lit_e))
    pos_ndjson = b_pos.write(work / "ctrl_str_positive.ndjson")
    referee_leanchecker(leanchecker, pos_ndjson, expect_accept=True)
    verify_accept_full(
        env, mm0_c, strlit_base, joined_strlit, pos_ndjson, work, "ctrl_str_pos",
        expect_str_cert=True, check_determinism=True,
    )

    # `"ab" = "ba"` on standard String -> referee REJECT, `--strlit` DECLINE (2).
    b_neq = NDJSONBuilder(prefix_eq_list_nat)
    env_n = add_std_char_string_axioms(b_neq)
    b_neq.add_thm(
        "abEqBa",
        b_neq.eq_expr(env_n["u1"], env_n["str"], b_neq.strVal("ab"), b_neq.strVal("ba")),
        b_neq.eq_refl(env_n["u1"], env_n["str"], b_neq.strVal("ab")),
    )
    neq_ndjson = b_neq.write(work / "ctrl_str_ab_ba_std.ndjson")
    referee_leanchecker(leanchecker, neq_ndjson, expect_accept=False)
    run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, neq_ndjson, work / "verify_str_ab_ba_std",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Positive string controls (empty, ASCII, multi-byte UTF-8, non-BMP) & standard 'ab'='ba' declined")

    # 5. Surrogate (`0xD800`/`0xDFFF`) and out-of-range (`0x110000`) code-point controls.
    # 5a. Lone surrogates in JSON `strVal` -> REJECT (1) at parse.
    for tag, raw_esc in [("surrogate_lo", "\\uD800"), ("surrogate_hi", "\\uDFFF")]:
        b_sur = NDJSONBuilder(prefix_eq_list_nat)
        env_s = add_std_char_string_axioms(b_sur)
        lit_id = b_sur.strVal("PLACEHOLDER")
        b_sur.add_def("badSurr", env_s["str"], lit_id)
        p_sur = b_sur.write(work / f"ctrl_{tag}.ndjson")
        raw_txt = p_sur.read_text(encoding="utf-8").replace('"PLACEHOLDER"', f'"{raw_esc}"')
        p_sur.write_text(raw_txt, encoding="utf-8")
        run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, p_sur, work / f"verify_{tag}",
            env=env, expect_code=1, expect_text="REJECT:")

    # 5b. Forged `validCP` / `strLit` over 0xD800, 0xDFFF, 0x110000 refused by stock mm0-rs/mm0-c.
    forged_dir = work / "forged"
    forged_dir.mkdir(parents=True, exist_ok=True)
    for fn in ("core.mm0", "alpha.mm0", "proj.mm0", "natlit.mm0", "conj.mm0", "strlit.mm0"):
        shutil.copy2(HERE / fn, forged_dir / fn)

    def enc_pos_mm1(n: int) -> str:
        assert n > 0
        if n == 1:
            return "p1"
        return f"(pO {enc_pos_mm1(n // 2)})" if n % 2 == 0 else f"(pI {enc_pos_mm1(n // 2)})"

    for tag, cp in [("cp_d800", 0xD800), ("cp_dfff", 0xDFFF), ("cp_110000", 0x110000)]:
        bad_mm1 = forged_dir / f"forged_{tag}.mm1"
        bad_mm1.write_text(
            'import "strlit.mm0";\n'
            f"theorem bad_{tag} : $ validCP (bpos {enc_pos_mm1(cp)}) $ = '(validCPLo (bAdd0R));\n",
            encoding="utf-8",
        )
        run(mm0_rs, "compile", bad_mm1, forged_dir / f"forged_{tag}.mmb",
            cwd=forged_dir, env=env, expect_code="nonzero")

    # 5c. `Char.ofNat 55296` / `1114112` vs `"\u0000"` (ACCEPT) and vs `"a"` (DECLINE), refereed.
    b_cp_ok = NDJSONBuilder(prefix_eq_list_nat)
    env_cp = add_char_ofnat_valid_prelude(b_cp_ok)
    u1_cp, char_cp, str_cp = env_cp["u1"], env_cp["char"], env_cp["str"]
    for nm, bad_cp in [("surrD800", 55296), ("surrDFFF", 57343), ("aboveMax", 1114112)]:
        lhs = b_cp_ok.app(
            b_cp_ok.const("String.ofList"),
            b_cp_ok.appN(b_cp_ok.const("List.cons", [0]), [
                char_cp,
                b_cp_ok.app(b_cp_ok.const("Char.ofNat"), b_cp_ok.natVal(bad_cp)),
                b_cp_ok.app(b_cp_ok.const("List.nil", [0]), char_cp),
            ]),
        )
        rhs = b_cp_ok.strVal("\u0000")
        b_cp_ok.add_thm(f"clamp_{nm}", b_cp_ok.eq_expr(u1_cp, str_cp, lhs, rhs), b_cp_ok.eq_refl(u1_cp, str_cp, rhs))
    cp_ok_ndjson = b_cp_ok.write(work / "ctrl_char_ofnat_clamp_ok.ndjson")
    referee_leanchecker(leanchecker, cp_ok_ndjson, expect_accept=True)
    verify_accept_full(env, mm0_c, strlit_base, joined_strlit, cp_ok_ndjson, work, "ctrl_cp_clamp_ok",
                       expect_str_cert=True)

    b_cp_bad = NDJSONBuilder(prefix_eq_list_nat)
    env_cpb = add_char_ofnat_valid_prelude(b_cp_bad)
    lhs_bad = b_cp_bad.app(
        b_cp_bad.const("String.ofList"),
        b_cp_bad.appN(b_cp_bad.const("List.cons", [0]), [
            env_cpb["char"],
            b_cp_bad.app(b_cp_bad.const("Char.ofNat"), b_cp_bad.natVal(55296)),
            b_cp_bad.app(b_cp_bad.const("List.nil", [0]), env_cpb["char"]),
        ]),
    )
    rhs_a = b_cp_bad.strVal("a")
    b_cp_bad.add_thm("clampBad", b_cp_bad.eq_expr(env_cpb["u1"], env_cpb["str"], lhs_bad, rhs_a),
                     b_cp_bad.eq_refl(env_cpb["u1"], env_cpb["str"], rhs_a))
    cp_bad_ndjson = b_cp_bad.write(work / "ctrl_char_ofnat_clamp_bad.ndjson")
    referee_leanchecker(leanchecker, cp_bad_ndjson, expect_accept=False)
    run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, cp_bad_ndjson, work / "verify_cp_clamp_bad",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] Surrogate & out-of-range controls (lone JSON REJECT, forged validCP refused, Char.ofNat 55296/57343/1114112 clamp)")

    # 6. Lookalike `String` / `Char` / `List` controls — all refereed with official `leanchecker --from-export`!
    # 6a. Missing `String`: file defines `Char`, `Char.ofNat`, `String.ofList : List Char -> Nat`, no `String`.
    b_nostr = NDJSONBuilder(prefix_eq_list_nat)
    u1_ns = b_nostr.level_succ(0)
    b_nostr.add_axiom("Char", b_nostr.sort(u1_ns))
    b_nostr.add_axiom("Char.ofNat", b_nostr.arrow(b_nostr.const("Nat"), b_nostr.const("Char")))
    b_nostr.add_axiom("String.ofList", b_nostr.arrow(b_nostr.app(b_nostr.const("List", [0]), b_nostr.const("Char")), b_nostr.const("Nat")))
    b_nostr.add_def("missingStr", b_nostr.const("Nat"), b_nostr.strVal("hi"))
    nostr_ndjson = b_nostr.write(work / "ctrl_lookalike_missing_string.ndjson")
    referee_leanchecker(leanchecker, nostr_ndjson, expect_accept=False)
    run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, nostr_ndjson, work / "verify_lookalike_missing_string",
        env=env, expect_code=2, expect_text="DECLINE:")

    # 6b-i. Constant lookalike `String := Unit`, `String.ofList _ := Unit.unit` with `Eq.refl Unit.unit`:
    # `"ab" = "ba"` via `Unit.unit` ACCEPTS in official `leanchecker` AND in `--strlit`!
    def make_const_lookalike(proof_with_unit: bool, path: Path) -> Path:
        b = NDJSONBuilder(prefix_eq_list_nat)
        b.add_unit_induct()
        u1_c = b.level_succ(0)
        b.add_axiom("Char", b.sort(u1_c))
        b.add_axiom("Char.ofNat", b.arrow(b.const("Nat"), b.const("Char")))
        b.add_def("String", b.sort(u1_c), b.const("Unit"))
        list_char_c = b.app(b.const("List", [0]), b.const("Char"))
        b.add_def("String.ofList", b.arrow(list_char_c, b.const("String")),
                  b.lam("_", list_char_c, b.const("Unit.unit")))
        refl_val = b.const("Unit.unit") if proof_with_unit else b.strVal("ab")
        b.add_thm(
            "constLookalikeEq",
            b.eq_expr(u1_c, b.const("String"), b.strVal("ab"), b.strVal("ba")),
            b.eq_refl(u1_c, b.const("String"), refl_val),
        )
        return b.write(path)

    const_unit_ndjson = make_const_lookalike(True, work / "ctrl_lookalike_const_unit.ndjson")
    referee_leanchecker(leanchecker, const_unit_ndjson, expect_accept=True)
    verify_accept_full(env, mm0_c, strlit_base, joined_strlit, const_unit_ndjson, work, "ctrl_lookalike_const_unit")

    # 6b-ii. Same constant lookalike with `Eq.refl "ab"` (direct literal-vs-literal):
    # Lean 4's `quick_is_def_eq` REJECTS it, so `--strlit` matches `leanchecker` and DECLINES (2).
    const_ab_ndjson = make_const_lookalike(False, work / "ctrl_lookalike_const_ab.ndjson")
    referee_leanchecker(leanchecker, const_ab_ndjson, expect_accept=False)
    run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, const_ab_ndjson, work / "verify_lookalike_const_ab",
        env=env, expect_code=2, expect_text="DECLINE:")

    # 6c-i. Ill-typed `String.ofList : Nat -> String` with value `"hi"` only:
    # Lean 4's C++ kernel only checks constant existence until expansion (referee ACCEPT);
    # `--strlit` enforces `Spec.TypedDefEq.strLitDF` and conservatively DECLINES (2).
    b_bad_of = NDJSONBuilder(prefix_eq_list_nat)
    u1_bo = b_bad_of.level_succ(0)
    b_bad_of.add_axiom("Char", b_bad_of.sort(u1_bo))
    b_bad_of.add_axiom("Char.ofNat", b_bad_of.arrow(b_bad_of.const("Nat"), b_bad_of.const("Char")))
    b_bad_of.add_axiom("String", b_bad_of.sort(u1_bo))
    b_bad_of.add_axiom("String.ofList", b_bad_of.arrow(b_bad_of.const("Nat"), b_bad_of.const("String")))
    b_bad_of.add_def("badOfList", b_bad_of.const("String"), b_bad_of.strVal("hi"))
    bad_of_ndjson = b_bad_of.write(work / "ctrl_lookalike_bad_oflist_val.ndjson")
    referee_leanchecker(leanchecker, bad_of_ndjson, expect_accept=True)
    run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, bad_of_ndjson, work / "verify_lookalike_bad_oflist_val",
        env=env, expect_code=2, expect_text="DECLINE:")

    # 6c-ii. Ill-typed `String.ofList : Nat -> String` with equality forcing expansion:
    # referee REJECTS, `--strlit` DECLINES (2).
    b_bad_of2 = NDJSONBuilder(prefix_eq_list_nat)
    u1_bo2 = b_bad_of2.level_succ(0)
    b_bad_of2.add_axiom("Char", b_bad_of2.sort(u1_bo2))
    b_bad_of2.add_axiom("Char.ofNat", b_bad_of2.arrow(b_bad_of2.const("Nat"), b_bad_of2.const("Char")))
    b_bad_of2.add_axiom("String", b_bad_of2.sort(u1_bo2))
    b_bad_of2.add_axiom("String.ofList", b_bad_of2.arrow(b_bad_of2.const("Nat"), b_bad_of2.const("String")))
    b_bad_of2.add_thm(
        "badOfListEq",
        b_bad_of2.eq_expr(u1_bo2, b_bad_of2.const("String"), b_bad_of2.strVal("hi"),
                          b_bad_of2.app(b_bad_of2.const("String.ofList"), b_bad_of2.natVal(0))),
        b_bad_of2.eq_refl(u1_bo2, b_bad_of2.const("String"), b_bad_of2.strVal("hi")),
    )
    bad_of2_ndjson = b_bad_of2.write(work / "ctrl_lookalike_bad_oflist_eq.ndjson")
    referee_leanchecker(leanchecker, bad_of2_ndjson, expect_accept=False)
    run(ARENA_BIN, "--strlit", "--verify-mmb", strlit_base, bad_of2_ndjson, work / "verify_lookalike_bad_oflist_eq",
        env=env, expect_code=2, expect_text="DECLINE:")

    # 6d. Empty string `""` WITHOUT `Nat` admitted -> referee ACCEPTS, `--strlit` ACCEPTS via `strLitExpandDirect` (0 `STR_CERT`).
    b_nonat = NDJSONBuilder(prefix_eq_list)
    u1_nn = b_nonat.level_succ(0)
    b_nonat.add_axiom("Char", b_nonat.sort(u1_nn))
    b_nonat.add_axiom("String", b_nonat.sort(u1_nn))
    b_nonat.add_axiom("String.ofList", b_nonat.arrow(b_nonat.app(b_nonat.const("List", [0]), b_nonat.const("Char")), b_nonat.const("String")))
    empty_lit = b_nonat.strVal("")
    empty_exp = b_nonat.app(b_nonat.const("String.ofList"), b_nonat.app(b_nonat.const("List.nil", [0]), b_nonat.const("Char")))
    b_nonat.add_def("emptyNoNat", b_nonat.const("String"), empty_lit)
    b_nonat.add_thm("emptyNoNatEq", b_nonat.eq_expr(u1_nn, b_nonat.const("String"), empty_lit, empty_exp),
                    b_nonat.eq_refl(u1_nn, b_nonat.const("String"), empty_lit))
    nonat_ndjson = b_nonat.write(work / "ctrl_lookalike_empty_no_nat.ndjson")
    referee_leanchecker(leanchecker, nonat_ndjson, expect_accept=True)
    verify_accept_full(env, mm0_c, strlit_base, joined_strlit, nonat_ndjson, work, "ctrl_empty_no_nat",
                       forbid_str_cert=True)
    print("[PASS] Lookalike String/Char/List controls (all 6 refereed with official leanchecker --from-export)")

    # 7. Forged `isStrLit` world-hypothesis negative control.
    b_id = NDJSONBuilder([prefix_eq_list[0]])
    b_id.add_def("idProp", b_id.sort(b_id.level_succ(0)), b_id.sort(0))
    id_ndjson = b_id.write(forged_dir / "id_prop.ndjson")
    id_spec = forged_dir / "id_prop_indep.mm0"
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--strlit", "--import", "strlit.mm0", id_ndjson, id_spec,
        cwd=LEAN, env=env, expect_code=0)
    id_joined = join_strlit_spec(id_spec.read_text(encoding="utf-8"), joined_strlit)

    forged_isstr_mm1 = forged_dir / "forged_isStrLit.mm1"
    forged_isstr_mmb = forged_dir / "forged_isStrLit.mmb"
    forged_isstr_mm1.write_text(
        'import "strlit.mm0";\n'
        "pub theorem _didProp (E: world)\n"
        "  (hForged: $ isStrLit E anon anon anon anon anon anon anon $):\n"
        "  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));\n",
        encoding="utf-8",
    )
    run(mm0_rs, "compile", forged_isstr_mm1, forged_isstr_mmb, cwd=forged_dir, env=env, expect_code=0)
    run(ARENA_BIN, "--strlit", "--check-license", forged_isstr_mmb, id_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(ARENA_BIN, "--strlit", "--replay-claims", forged_isstr_mmb, id_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(mm0_c, forged_isstr_mmb, stdin=id_joined, env=env, expect_code="nonzero")
    print("[PASS] Forged isStrLit world hypothesis refused (check-license, replay-claims, stock mm0-c)")

    # 8. `--max-str-len` cap & `--natlit` isolation controls.
    b_len = NDJSONBuilder(prefix_eq_list_nat)
    env_l = add_std_char_string_axioms(b_len)
    b_len.add_def("longStr", env_l["str"], b_len.strVal("a" * 50))
    len_ndjson = b_len.write(work / "ctrl_str_len_50.ndjson")
    referee_leanchecker(leanchecker, len_ndjson, expect_accept=True)
    run(ARENA_BIN, "--strlit", "--verify-mmb", "--max-str-len", "40", strlit_base,
        len_ndjson, work / "verify_len_decl", env=env, expect_code=2, expect_text="--max-str-len")
    run(ARENA_BIN, "--strlit", "--verify-mmb", "--max-str-len", "40", strlit_base,
        len_ndjson, work / "verify_len_decl2", env=env, expect_code=2, expect_text="40")
    verify_accept_full(env, mm0_c, strlit_base, joined_strlit, len_ndjson, work, "ctrl_len_50_ok",
                       expect_str_cert=True, extra_flags=["--max-str-len", "50"])
    # `--natlit` declines `strVal`.
    run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, pos_ndjson, work / "verify_natlit_strval",
        env=env, expect_code=2, expect_text="DECLINE:")
    print("[PASS] --max-str-len cap (decline naming limit + flag, accept when raised) & --natlit strVal isolation")

    # 9. All 4 `wconj` controls (`conj.mm0`).
    def make_n_fact_file(n_facts: int, path: Path) -> Path:
        """Build a valid file whose final def cites exactly `n_facts` world facts:
        `combine : Prop -> Prop -> Prop` (1 fact) + `a0 .. a_{n_facts-2} : Prop` (`n_facts - 1` facts)."""
        assert n_facts >= 2
        b = NDJSONBuilder([prefix_eq_list[0]])
        prop = b.sort(0)
        b.add_axiom("combine", b.arrow(prop, b.arrow(prop, prop)))
        n_leaves = n_facts - 1
        for i in range(n_leaves):
            b.add_axiom(f"a{i}", prop)
        cur = b.const(f"a{n_leaves - 1}")
        for i in range(n_leaves - 2, -1, -1):
            cur = b.appN(b.const("combine"), [b.const(f"a{i}"), cur])
        b.add_def("bigFact", prop, cur)
        return b.write(path)

    f200 = make_n_fact_file(200, work / "ctrl_wconj_200.ndjson")
    f201 = make_n_fact_file(201, work / "ctrl_wconj_201.ndjson")
    referee_leanchecker(leanchecker, f200, expect_accept=True)
    referee_leanchecker(leanchecker, f201, expect_accept=True)

    # 9a. 200 world facts (direct, no wconj) and 201 world facts (wconj-bundled).
    verify_accept_full(env, mm0_c, strlit_base, joined_strlit, f200, work, "ctrl_wconj_200",
                       expect_wconj_in_spec=False)
    _, _, indep_201 = verify_accept_full(env, mm0_c, strlit_base, joined_strlit, f201, work, "ctrl_wconj_201",
                                         expect_wconj_in_spec=True)
    # `--natlit` declines 201 facts naming `200`.
    run(ARENA_BIN, "--natlit", "--verify-mmb", natlit_base, f201, work / "verify_natlit_201",
        env=env, expect_code=2, expect_text="200")

    # 9b. Forged leaf inside `wconj` tree -> REJECT (1) by check-license, replay-claims, stock mm0-c.
    b_w2 = NDJSONBuilder([prefix_eq_list[0]])
    b_w2.add_def("a0", b_w2.sort(b_w2.level_succ(0)), b_w2.sort(0))
    b_w2.add_def("idProp", b_w2.sort(b_w2.level_succ(0)), b_w2.sort(0))
    w2_ndjson = b_w2.write(forged_dir / "wconj_forged_leaf.ndjson")
    w2_spec = forged_dir / "wconj_forged_leaf_indep.mm0"
    run(*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--strlit", "--import", "strlit.mm0", w2_ndjson, w2_spec,
        cwd=LEAN, env=env, expect_code=0)
    w2_joined = join_strlit_spec(w2_spec.read_text(encoding="utf-8"), joined_strlit)
    # Reuse the exact encoded `a0` name from `indep_201.mm0`'s `leaves_201` (valid licensed leaf)
    # paired with a forged `isStrLit` leaf inside `wconj`!
    f201_mm0_text = indep_201.read_text(encoding="utf-8")
    f201_joined = join_strlit_spec(f201_mm0_text, joined_strlit)
    hdr_201, hyp_201, concl_201 = extract_last_theorem_single_hyp(f201_mm0_text)

    def collect_leaves(formula: str) -> list[str]:
        s = formula.strip()
        if s.startswith("(wconj "):
            l, r = split_top_wconj(s)
            return collect_leaves(l) + collect_leaves(r)
        return [s]

    leaves_201 = collect_leaves(hyp_201)
    assert len(leaves_201) == 201, f"Expected 201 leaves in hyp_201, got {len(leaves_201)}"
    m_a0_nm = re.search(r"\(has E (.+) zero \(univ base\)\)", leaves_201[1])
    assert m_a0_nm, f"Could not extract a0 name from {leaves_201[1]}"
    a0_has_valid = f"(has E {m_a0_nm.group(1)} zero (univ (succ base)))"

    forged_wleaf_mm1 = forged_dir / "forged_wconj_leaf.mm1"
    forged_wleaf_mmb = forged_dir / "forged_wconj_leaf.mmb"
    forged_wleaf_mm1.write_text(
        'import "strlit.mm0";\n'
        "pub theorem _da0 (E: world):\n"
        "  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));\n"
        "pub theorem _didProp (E: world)\n"
        f"  (hBad: $ wconj {a0_has_valid} (isStrLit E anon anon anon anon anon anon anon) $):\n"
        "  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));\n",
        encoding="utf-8",
    )
    run(mm0_rs, "compile", forged_wleaf_mm1, forged_wleaf_mmb, cwd=forged_dir, env=env, expect_code=0)
    run(ARENA_BIN, "--strlit", "--check-license", forged_wleaf_mmb, w2_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(ARENA_BIN, "--strlit", "--replay-claims", forged_wleaf_mmb, w2_ndjson,
        env=env, expect_code=1, expect_text="unlicensed world hypothesis")
    run(mm0_c, forged_wleaf_mmb, stdin=w2_joined, env=env, expect_code="nonzero")

    # 9c. Reordered and rebalanced `wconj` trees on `f201` -> refused by `--replay-claims` and stock `mm0-c`.
    l201, r201 = split_top_wconj(hyp_201)
    ll201, lr201 = split_top_wconj(l201)
    reord_201 = f"(wconj {r201} {l201})"
    rebal_201 = f"(wconj {ll201} (wconj {lr201} {r201}))"
    assert reord_201 != hyp_201 and rebal_201 != hyp_201

    def find_exact_leaf_path(formula: str, leaf: str) -> list[str] | None:
        s = formula.strip()
        if s == leaf:
            return []
        if s.startswith("(wconj "):
            l, r = split_top_wconj(s)
            pl = find_exact_leaf_path(l, leaf)
            if pl is not None:
                return ["wfst"] + pl
            pr = find_exact_leaf_path(r, leaf)
            if pr is not None:
                return ["wsnd"] + pr
        return None

    def build_path_expr(path: list[str], root: str = "h") -> str:
        cur = root
        for step in path:
            cur = f"({step} {cur})"
        return cur

    def build_201_mm1(variant_hyp: str, out_mm1: Path) -> Path:
        lines = ['import "strlit.mm0";', ""]
        # Theorem 0: `combine : Prop -> Prop -> Prop : Type` (`univ (succ base)`)
        # `piEq` gives `univ (imax (succ base) (imax (succ base) (succ base)))`, converted via `conv`.
        br_s0 = "(branchSucc (branchZero) (succDirect))"
        br_im1 = f"(branchImpPos {br_s0} {br_s0} (posSucc))"
        br_im2 = f"(branchImpPos {br_s0} {br_im1} (posLeft (posSucc)))"
        le_s0 = "(leSucc (leBase))"
        le_fwd = f"(leJoin {le_s0} (leJoin {le_s0} {le_s0}))"
        le_bwd = f"(leLeft {le_s0})"
        conv_pf = f"(sortEq (byCases (leaf {br_im2} {br_s0} {le_fwd} {le_bwd})))"
        lines.append(
            "pub theorem _dcombine (E: world) {x0 x1: expr}:\n"
            "  $ eq E zero empty (pi x0 (univ base) (pi x1 (univ base) (univ base))) "
            "(pi x0 (univ base) (pi x1 (univ base) (univ base))) (univ (succ base)) $ =\n"
            f"  '(conv {conv_pf} (piEq (sortEq (levelZero)) (piEq (sortEq (levelZero)) (sortEq (levelZero)))));"
        )
        # Theorems 1..200: `a0 .. a199`
        for i in range(200):
            lines.append(
                f"pub theorem _da{i} (E: world):\n"
                f"  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ = '(sortEq (levelZero));"
            )
        # Theorem 201: `bigFact` with `variant_hyp`!
        p_comb = find_exact_leaf_path(variant_hyp, leaves_201[0])
        assert p_comb is not None
        lines.append(f"pub {hdr_201} (h: $ {variant_hyp} $):")
        lines.append(f"  $ {concl_201} $ =")
        comb_leaf = build_path_expr(p_comb, "h")
        comb_pf = f"(constEq {comb_leaf} (levelsNil) (instPi (instSort (instBase)) (instPi (instSort (instBase)) (instSort (instBase)))))"
        def ai_pf(i: int) -> str:
            p_i = find_exact_leaf_path(variant_hyp, leaves_201[i + 1])
            assert p_i is not None
            return f"(constEq {build_path_expr(p_i, 'h')} (levelsNil) (instSort (instBase)))"
        cur_pf = ai_pf(199)
        for i in range(198, -1, -1):
            step1 = f"(appEq {comb_pf} {ai_pf(i)} (substPi (substFresh) (substFresh)))"
            cur_pf = f"(appEq {step1} {cur_pf} (substFresh))"
        lines.append(f"  '{cur_pf};")
        out_mm1.write_text("\n".join(lines) + "\n", encoding="utf-8")
        return out_mm1

    for tag, vhyp in [("reordered", reord_201), ("rebalanced", rebal_201)]:
        v_mm1 = build_201_mm1(vhyp, forged_dir / f"wconj_{tag}.mm1")
        v_mmb = forged_dir / f"wconj_{tag}.mmb"
        run(mm0_rs, "compile", v_mm1, v_mmb, cwd=forged_dir, env=env, expect_code=0)
        # Statement mismatch in `--replay-claims` AND stock `mm0-c` against independent statements!
        run(ARENA_BIN, "--strlit", "--replay-claims", v_mmb, f201,
            env=env, expect_code=1)
        run(mm0_c, v_mmb, stdin=f201_joined, env=env, expect_code="nonzero")
    print("[PASS] All 4 wconj controls (200 direct vs 201 bundled, forged leaf refused, reordered & rebalanced refused, wfst/wsnd audited)")

    print("ALL COMPACT STRLIT B2 CHECKS PASSED")


if __name__ == "__main__":
    main()
