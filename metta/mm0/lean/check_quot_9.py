#!/usr/bin/env python3
"""Package 2c Item 9 verification gate: Lean quotients (`Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`, `quotDefEq` computation rule, and `Quot.sound` as an ordinary safe axiom)
with zero new MM0 axioms and zero new LeanLogic rules.

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`, `LeanLogic.module`.
  2. All 6 Arena quotient tutorials (`126_quotMkType`..`131_quotIndReduction`) ACCEPT (0)
     end-to-end across `arenaMM0 --verify-mmb`, independent `scripts/arena_statements.lean`,
     stock `mm0-c` (`0d414c0`), `--check-license`, `--replay-claims`, and deterministic
     `--prove-mmb` byte parity under both `alpha_base.mmb` and `proj_base.mmb`.
  3. Combined `quot` + `.proj` + `letE` file ACCEPTS (0) end-to-end on `proj.mm0` with
     `--proj --check-license` and `--proj --replay-claims`.
  4. Valid-export DECLINE (2) controls (must NEVER REJECT):
       D1. Partial `quot` (`type` only + EOF; `type` only + theorem; `type` + `ctor` + theorem).
       D2. Reordered `quot` (`ctor, type, lift, ind`; `type, lift, ctor, ind`).
       D3. `Eq`-later (`quot` 4-record block before `Eq`).
  5. Invalid-export REJECT (1) controls:
       R1. `bad/bugs/quot-bad-type.ndjson` (both `alpha` and `proj`).
       R2. Invalid `kind`, wrong `name`, wrong universe count, duplicate universe parameter,
           wrong `type` on `ctor`/`lift`/`ind`, `letE`-disguised `quot` type.
       R3. Duplicate `quot` record (`type, type`; second full `quot` block).
       R4. Quotient family name already taken (`axiom Quot` before full/partial `quot`;
           `axiom Quot.ind` after `quot`).
       R5. Non-standard `Eq` before `quot` (`axiom Eq : Prop` + 4 `quot` records;
           non-standard `inductive Eq` + 4 `quot` records).
  6. Semantic quotient controls (both `alpha` and `proj`):
       S1. `Quot.mk r a = Quot.mk r b` by `rfl` for related distinct `a, b` DECLINES (2);
           the identical statement proved via `Quot.sound` ACCEPTS (0).
       S2. `Quot.lift` whose function does not respect the relation DECLINES (2).
       S3. Wrong value for a reduced `Quot.lift` DECLINES (2).
       S4. `Quot.mk` at the wrong universe level DECLINES (2).
  7. Independent forged-MMB license/replay controls:
       F1. Replaying `126_quotMkType` and `130_quotLiftReduction` MMBs against exports with
           their `quot` records stripped fails `--check-license` (1) and `--replay-claims` (1).
  8. Replay script (`leanEvidence`) control:
       E1. Non-empty evidence on a `.quot` admission is rejected.
  9. Formal `#print axioms` audit across `InductiveAdmission`, `ArenaInductAdmit`,
     `ArenaReplay`, `LeanAlphaConservativity`, and `ProjLetSoundness`.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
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
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
# `ARENA_BIN` overrides the binary (default: Lake's build).
ARENA_BIN = Path(os.environ.get("ARENA_BIN", str(LEAN / ".lake/build/bin/arenaMM0")))
# `LEAN_EVIDENCE_BIN` overrides the replay binary (default: Lake's build).
REPLAY_BIN = Path(
    os.environ.get("LEAN_EVIDENCE_BIN", str(LEAN / ".lake/build/bin/leanEvidence"))
)
GSLT_MODULE = REPO / "metta/gslt/module/LeanLogic.module"

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
    "LeanLogic.module": (GSLT_MODULE, "02deb21b44b9e2288e95a8f2d7b3dfbf7ac91f83f6edf2470ec8dc6dd1999acc"),
}

GOOD_QUOT_6 = [
    "126_quotMkType",
    "127_quotIndType",
    "128_quotLiftType",
    "129_quotSoundType",
    "130_quotLiftReduction",
    "131_quotIndReduction",
]

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def run(*cmd, cwd=HERE, stdin=None, expect_code=0, expect_text=None, env=None):
    from verdict_check import assert_arena_verdict
    proc = subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd),
        input=stdin,
        text=True,
        capture_output=True,
        env=env,
    )
    assert_arena_verdict(cmd, proc)
    combined = proc.stdout + proc.stderr
    if expect_code == "nonzero":
        if proc.returncode == 0:
            raise RuntimeError(f"Expected non-zero exit from {cmd}, got 0\n{combined}")
    elif expect_code is not None and proc.returncode != expect_code:
        raise RuntimeError(
            f"Unexpected exit {proc.returncode} (expected {expect_code}) from {cmd}\n{combined}"
        )
    if expect_text is not None and expect_text not in combined:
        raise RuntimeError(f"Expected {expect_text!r} in output of {cmd}\n{combined}")
    return proc


def assert_verdict_line(proc: subprocess.CompletedProcess, label: str):
    combined = proc.stdout + proc.stderr
    rc = proc.returncode
    if rc == 0:
        ok = any(k in combined for k in ("ACCEPT:", "EMITTED:", "VERIFIED:"))
    elif rc == 1:
        ok = "REJECT:" in combined
    elif rc == 2:
        ok = "DECLINE:" in combined
    elif rc == 3:
        ok = "PRODUCER-ERROR:" in combined
    else:
        ok = False
    assert ok, f"Exit code {rc} did not match verdict line on {label}:\n{combined}"


def find_stock_tool(name: str) -> str:
    p = shutil.which(name)
    if p:
        return p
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


def join_spec(spec_text: str, joined_base: str) -> str:
    lines = spec_text.splitlines(keepends=True)
    idx = next((i for i, ln in enumerate(lines) if ln.startswith("import ")), None)
    assert idx is not None, f"Missing import line in spec header: {lines[:4]}"
    return joined_base + "\n" + "".join(lines[idx + 1:])


class NDJSONBuilder:
    """Minimal self-contained lean4export 3.1.0 NDJSON builder with optional base prefix loading."""

    def __init__(self, prefix_lines=None):
        self.lines = []
        self.name_to_idx = {"": 0}
        self.idx_to_name = {0: ""}
        self.next_in = 1
        self.next_il = 1
        self.next_ie = 0
        self.lvl_cache = {("zero",): 0}
        if prefix_lines is not None:
            for ln in prefix_lines:
                self.lines.append(ln)
                obj = json.loads(ln)
                if "in" in obj:
                    idx = obj["in"]
                    if "str" in obj:
                        pre = self.idx_to_name[obj["str"]["pre"]]
                        nm = f"{pre}.{obj['str']['str']}" if pre else obj["str"]["str"]
                    else:
                        pre = self.idx_to_name[obj["num"]["pre"]]
                        nm = f"{pre}.{obj['num']['i']}" if pre else str(obj["num"]["i"])
                    self.idx_to_name[idx] = nm
                    self.name_to_idx[nm] = idx
                    self.next_in = max(self.next_in, idx + 1)
                elif "il" in obj:
                    idx = obj["il"]
                    self.next_il = max(self.next_il, idx + 1)
                    if "param" in obj:
                        self.lvl_cache[("param", obj["param"])] = idx
                    elif "succ" in obj:
                        self.lvl_cache[("succ", obj["succ"])] = idx
                elif "ie" in obj:
                    self.next_ie = max(self.next_ie, obj["ie"] + 1)
        else:
            self.lines.append(json.dumps({
                "meta": {
                    "exporter": {"name": "lean4export", "version": "3.1.0"},
                    "format": {"version": "3.1.0"},
                    "lean": {"githash": "0", "version": "4.36.0"},
                }
            }))

    def name(self, dotted: str) -> int:
        if dotted in self.name_to_idx:
            return self.name_to_idx[dotted]
        parts = dotted.split(".")
        cur_str = ""
        cur_idx = 0
        for p in parts:
            nxt_str = f"{cur_str}.{p}" if cur_str else p
            if nxt_str in self.name_to_idx:
                cur_idx = self.name_to_idx[nxt_str]
            else:
                idx = self.next_in
                self.next_in += 1
                self.lines.append(json.dumps({"in": idx, "str": {"pre": cur_idx, "str": p}}))
                self.name_to_idx[nxt_str] = idx
                self.idx_to_name[idx] = nxt_str
                cur_idx = idx
            cur_str = nxt_str
        return cur_idx

    def lvl_zero(self) -> int:
        return 0

    def lvl_succ(self, l: int) -> int:
        k = ("succ", l)
        if k not in self.lvl_cache:
            idx = self.next_il
            self.next_il += 1
            self.lines.append(json.dumps({"il": idx, "succ": l}))
            self.lvl_cache[k] = idx
        return self.lvl_cache[k]

    def lvl_param(self, nm: str) -> int:
        nidx = self.name(nm)
        k = ("param", nidx)
        if k not in self.lvl_cache:
            idx = self.next_il
            self.next_il += 1
            self.lines.append(json.dumps({"il": idx, "param": nidx}))
            self.lvl_cache[k] = idx
        return self.lvl_cache[k]

    def _ie(self, payload: dict) -> int:
        idx = self.next_ie
        self.next_ie += 1
        d = {"ie": idx}
        d.update(payload)
        self.lines.append(json.dumps(d))
        return idx

    def bvar(self, i: int) -> int:
        return self._ie({"bvar": i})

    def sort(self, l: int) -> int:
        return self._ie({"sort": l})

    def const(self, nm: str, us=None) -> int:
        return self._ie({"const": {"name": self.name(nm), "us": list(us or [])}})

    def app(self, fn: int, arg: int) -> int:
        return self._ie({"app": {"fn": fn, "arg": arg}})

    def apps(self, fn: int, *args: int) -> int:
        cur = fn
        for a in args:
            cur = self.app(cur, a)
        return cur

    def lam(self, nm: str, ty: int, body: int, bi: str = "default") -> int:
        return self._ie({"lam": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": bi}})

    def forallE(self, nm: str, ty: int, body: int, bi: str = "default") -> int:
        return self._ie({"forallE": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": bi}})

    def letE(self, nm: str, ty: int, val: int, body: int, nondep: bool = False) -> int:
        return self._ie({"letE": {"name": self.name(nm), "type": ty, "value": val, "body": body, "nondep": nondep}})

    def proj(self, type_name: str, idx: int, struct: int) -> int:
        return self._ie({"proj": {"typeName": self.name(type_name), "idx": idx, "struct": struct}})

    def add_axiom(self, nm: str, lps: list, ty: int):
        self.lines.append(json.dumps({
            "axiom": {
                "name": self.name(nm),
                "levelParams": [self.name(u) for u in lps],
                "type": ty,
                "isUnsafe": False,
            }
        }))

    def add_def(self, nm: str, lps: list, ty: int, val: int, hints="abbrev"):
        n = self.name(nm)
        self.lines.append(json.dumps({
            "def": {
                "name": n,
                "levelParams": [self.name(u) for u in lps],
                "type": ty,
                "value": val,
                "hints": hints,
                "safety": "safe",
                "all": [n],
            }
        }))

    def add_thm(self, nm: str, lps: list, ty: int, val: int):
        n = self.name(nm)
        self.lines.append(json.dumps({
            "thm": {
                "name": n,
                "levelParams": [self.name(u) for u in lps],
                "type": ty,
                "value": val,
                "all": [n],
            }
        }))

    def import_inductive_from_lines(self, src_lines: list, target_primary: str):
        """Remap and import an inductive block (with its referenced names/levels/exprs) from src_lines."""
        s_names = {0: ""}
        s_lvls = {0: ("zero",)}
        s_exprs = {}
        ind_obj = None
        for ln in src_lines:
            obj = json.loads(ln)
            if "in" in obj:
                idx = obj["in"]
                if "str" in obj:
                    pre = s_names[obj["str"]["pre"]]
                    s_names[idx] = f"{pre}.{obj['str']['str']}" if pre else obj["str"]["str"]
                else:
                    pre = s_names[obj["num"]["pre"]]
                    s_names[idx] = f"{pre}.{obj['num']['i']}" if pre else str(obj["num"]["i"])
            elif "il" in obj:
                idx = obj["il"]
                if "succ" in obj:
                    s_lvls[idx] = ("succ", obj["succ"])
                elif "max" in obj:
                    s_lvls[idx] = ("max", obj["max"][0], obj["max"][1])
                elif "imax" in obj:
                    s_lvls[idx] = ("imax", obj["imax"][0], obj["imax"][1])
                elif "param" in obj:
                    s_lvls[idx] = ("param", obj["param"])
            elif "ie" in obj:
                s_exprs[obj["ie"]] = obj
            elif "inductive" in obj:
                tn = s_names[obj["inductive"]["types"][0]["name"]]
                if tn == target_primary:
                    ind_obj = obj["inductive"]
                    break
        assert ind_obj is not None, f"Inductive '{target_primary}' not found"

        lvl_map = {0: 0}
        expr_map = {}

        def map_name(i: int) -> int:
            return self.name(s_names[i]) if i != 0 else 0

        def map_lvl(i: int) -> int:
            if i in lvl_map:
                return lvl_map[i]
            spec = s_lvls[i]
            if spec[0] == "zero":
                res = 0
            elif spec[0] == "succ":
                res = self.lvl_succ(map_lvl(spec[1]))
            elif spec[0] == "param":
                res = self.lvl_param(s_names[spec[1]])
            elif spec[0] == "max":
                a, b = map_lvl(spec[1]), map_lvl(spec[2])
                idx = self.next_il
                self.next_il += 1
                self.lines.append(json.dumps({"il": idx, "max": [a, b]}))
                res = idx
            elif spec[0] == "imax":
                a, b = map_lvl(spec[1]), map_lvl(spec[2])
                idx = self.next_il
                self.next_il += 1
                self.lines.append(json.dumps({"il": idx, "imax": [a, b]}))
                res = idx
            else:
                raise RuntimeError(f"Unknown level spec {spec}")
            lvl_map[i] = res
            return res

        def map_expr(i: int) -> int:
            if i in expr_map:
                return expr_map[i]
            obj = s_exprs[i]
            if "bvar" in obj:
                res = self.bvar(obj["bvar"])
            elif "sort" in obj:
                res = self.sort(map_lvl(obj["sort"]))
            elif "const" in obj:
                c = obj["const"]
                res = self._ie({"const": {"name": map_name(c["name"]), "us": [map_lvl(u) for u in c["us"]]}})
            elif "app" in obj:
                a = obj["app"]
                res = self.app(map_expr(a["fn"]), map_expr(a["arg"]))
            elif "lam" in obj:
                b = obj["lam"]
                res = self._ie({"lam": {
                    "name": map_name(b["name"]),
                    "type": map_expr(b["type"]),
                    "body": map_expr(b["body"]),
                    "binderInfo": b["binderInfo"],
                }})
            elif "forallE" in obj:
                b = obj["forallE"]
                res = self._ie({"forallE": {
                    "name": map_name(b["name"]),
                    "type": map_expr(b["type"]),
                    "body": map_expr(b["body"]),
                    "binderInfo": b["binderInfo"],
                }})
            else:
                raise RuntimeError(f"Unsupported expr in inductive import: {obj}")
            expr_map[i] = res
            return res

        new_ind = {
            "types": [
                {
                    "name": map_name(t["name"]),
                    "levelParams": [map_name(u) for u in t["levelParams"]],
                    "type": map_expr(t["type"]),
                    "numParams": t["numParams"],
                    "numIndices": t["numIndices"],
                    "numNested": t["numNested"],
                    "all": [map_name(a) for a in t["all"]],
                    "ctors": [map_name(c) for c in t["ctors"]],
                    "isRec": t["isRec"],
                    "isReflexive": t["isReflexive"],
                    "isUnsafe": t["isUnsafe"],
                }
                for t in ind_obj["types"]
            ],
            "ctors": [
                {
                    "name": map_name(c["name"]),
                    "levelParams": [map_name(u) for u in c["levelParams"]],
                    "type": map_expr(c["type"]),
                    "induct": map_name(c["induct"]),
                    "cidx": c["cidx"],
                    "numParams": c["numParams"],
                    "numFields": c["numFields"],
                    "isUnsafe": c["isUnsafe"],
                }
                for c in ind_obj["ctors"]
            ],
            "recs": [
                {
                    "name": map_name(r["name"]),
                    "levelParams": [map_name(u) for u in r["levelParams"]],
                    "type": map_expr(r["type"]),
                    "all": [map_name(a) for a in r["all"]],
                    "numParams": r["numParams"],
                    "numIndices": r["numIndices"],
                    "numMotives": r["numMotives"],
                    "numMinors": r["numMinors"],
                    "rules": [
                        {
                            "ctor": map_name(ru["ctor"]),
                            "nfields": ru["nfields"],
                            "rhs": map_expr(ru["rhs"]),
                        }
                        for ru in r["rules"]
                    ],
                    "k": r["k"],
                    "isUnsafe": r["isUnsafe"],
                }
                for r in ind_obj["recs"]
            ],
        }
        self.lines.append(json.dumps({"inductive": new_ind}))

    def render(self) -> str:
        return "\n".join(self.lines) + "\n"


def verify_accept_both(
    label: str,
    ndjson_path: Path,
    work: Path,
    alpha_base: Path,
    proj_base: Path,
    joined_alpha: str,
    joined_proj: str,
    mm0_c: str,
    env: dict,
    proj_only: bool = False,
):
    results = {}
    modes = [("proj", proj_base, joined_proj, ["--proj"] if proj_only else ["--import", "proj.mm0"])]
    if not proj_only:
        modes.insert(0, ("alpha", alpha_base, joined_alpha, []))
    for mode, base, joined, extra_stmt in modes:
        vdir = work / f"accept_{label}_{mode}"
        t0 = time.perf_counter()
        r_ver = run(ARENA_BIN, "--verify-mmb", base, ndjson_path, vdir,
                    cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env)
        assert_verdict_line(r_ver, f"{label}:{mode}:verify-mmb")
        wall_ms = (time.perf_counter() - t0) * 1000.0
        mmb_path = vdir / "out.mmb"

        ind_mm0 = work / f"ind_{label}_{mode}.mm0"
        r_stmt = run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
            *extra_stmt, "--mmb", mmb_path, ndjson_path, ind_mm0,
            cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env,
        )
        assert_verdict_line(r_stmt, f"{label}:{mode}:arena_statements")
        run(mm0_c, mmb_path, stdin=join_spec(ind_mm0.read_text(encoding="utf-8"), joined),
            expect_code=0, env=env)

        lic_flags = ["--proj"] if proj_only else []
        r_lic = run(ARENA_BIN, *lic_flags, "--check-license", mmb_path, ndjson_path,
                    cwd=LEAN, expect_code=0, expect_text="ACCEPT: LICENSE OK", env=env)
        assert_verdict_line(r_lic, f"{label}:{mode}:check-license")
        r_rep = run(ARENA_BIN, *lic_flags, "--replay-claims", mmb_path, ndjson_path,
                    cwd=LEAN, expect_code=0, expect_text="VERIFIED:", env=env)
        assert_verdict_line(r_rep, f"{label}:{mode}:replay-claims")

        det1 = work / f"det_{label}_{mode}_1.mmb"
        det2 = work / f"det_{label}_{mode}_2.mmb"
        r_d1 = run(ARENA_BIN, "--prove-mmb", base, ndjson_path, det1,
                   cwd=LEAN, expect_code=0, expect_text="EMITTED:", env=env)
        assert_verdict_line(r_d1, f"{label}:{mode}:prove-mmb-1")
        r_d2 = run(ARENA_BIN, "--prove-mmb", base, ndjson_path, det2,
                   cwd=LEAN, expect_code=0, expect_text="EMITTED:", env=env)
        assert_verdict_line(r_d2, f"{label}:{mode}:prove-mmb-2")
        assert det1.read_bytes() == det2.read_bytes() == mmb_path.read_bytes(), (
            f"Non-deterministic MMB on {label} ({mode})"
        )
        thms = [ln for ln in r_ver.stdout.splitlines() if ln.startswith("BINARY\t")]
        results[mode] = (mmb_path, ind_mm0, mmb_path.stat().st_size, len(thms), wall_ms)
    return results


def assert_all_outcome(
    ndjson_path: Path,
    work: Path,
    tag: str,
    alpha_base: Path,
    proj_base: Path,
    expect_code: int,
    expect_text: str,
    env: dict,
    check_statements: bool = True,
):
    for mode, base, extra_stmt in (
        ("alpha", alpha_base, []),
        ("proj", proj_base, ["--proj"]),
    ):
        r1 = run(
            ARENA_BIN, "--verify-mmb", base, ndjson_path, work / f"{tag}_{mode}_v",
            cwd=LEAN, expect_code=expect_code, expect_text=expect_text, env=env,
        )
        assert_verdict_line(r1, f"{tag}:{mode}:verify-mmb")
        if check_statements:
            r2 = run(
                *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
                *extra_stmt, ndjson_path, work / f"{tag}_{mode}.mm0",
                cwd=LEAN, expect_code=expect_code, expect_text=expect_text, env=env,
            )
            assert_verdict_line(r2, f"{tag}:{mode}:arena_statements")


def split_126_sections(lines_126: list):
    """Split 126_quotMkType into (prefix_through_Eq, quot_chunks_by_kind, tail_after_quot)."""
    eq_end = next(i for i, ln in enumerate(lines_126) if '"inductive"' in ln)
    q_indices = [i for i, ln in enumerate(lines_126) if '"quot"' in ln]
    assert len(q_indices) == 4
    prefix_eq = lines_126[:eq_end + 1]
    chunks = {}
    prev = eq_end + 1
    for qi in q_indices:
        k = json.loads(lines_126[qi])["quot"]["kind"]
        chunks[k] = lines_126[prev:qi + 1]
        prev = qi + 1
    tail = lines_126[q_indices[-1] + 1:]
    return prefix_eq, chunks, tail


def build_semantic_base(lines_129: list, lines_punit: list, lines_bool: list) -> NDJSONBuilder:
    """Base env with Eq, Quot (4 records), Quot.sound, PUnit (PUnit.unit), Bool (Bool.false, Bool.true)."""
    ax_end = next(i for i, ln in enumerate(lines_129) if '"axiom"' in ln)
    b = NDJSONBuilder(lines_129[:ax_end + 1])
    b.import_inductive_from_lines(lines_punit, "PUnit")
    b.import_inductive_from_lines(lines_bool, "Bool")
    return b


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--suite",
        type=Path,
        required=True,
        help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to",
    )
    parser.add_argument(
        "--work",
        type=Path,
        default=None,
        help="work directory (default: a fresh temporary directory, removed afterwards)",
    )
    args = parser.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_quot_9_")
        args.work = Path(work_tmp.name)

    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    env = dict(**__import__("os").environ)
    env["PATH"] = f"{Path(mm0_c).parent}:{env.get('PATH', '')}"

    if not ARENA_BIN.exists():
        raise SystemExit(f"Missing binary: {ARENA_BIN}")
    if not REPLAY_BIN.exists():
        raise SystemExit(f"Missing binary: {REPLAY_BIN}")

    work = args.work.resolve()
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True, exist_ok=True)

    print("=== 1. Pinned SHA-256 verification (0 new MM0 axioms, 0 new LeanLogic rules) ===")
    for label, (path, expected) in PINNED_SHAS.items():
        actual = sha256_bytes(path.read_bytes())
        assert actual == expected, f"SHA-256 drift on {label}: {actual} != {expected}"
        print(f"  PASS {label}: {actual[:16]}...")

    alpha_base = work / "alpha_base.mmb"
    proj_base = work / "proj_base.mmb"
    run(mm0_rs, "compile", HERE / "alpha.mm0", alpha_base, cwd=HERE, env=env)
    run(mm0_rs, "compile", HERE / "proj.mm0", proj_base, cwd=HERE, env=env)
    joined_alpha = (HERE / "core.mm0").read_text() + "\n" + "\n".join(
        ln for ln in (HERE / "alpha.mm0").read_text().splitlines() if not ln.startswith("import ")
    )
    joined_proj = joined_alpha + "\n" + "\n".join(
        ln for ln in (HERE / "proj.mm0").read_text().splitlines() if not ln.startswith("import ")
    )

    suite_dir = extract_suite(args.suite, work)
    tut_dir = suite_dir / "good/tutorial"

    print("\n=== 2. All 6 valid Arena quotient tutorials (126..131) ACCEPT on alpha & proj ===")
    tut_results = {}
    for name in GOOD_QUOT_6:
        nd = tut_dir / f"{name}.ndjson"
        res = verify_accept_both(
            name, nd, work, alpha_base, proj_base, joined_alpha, joined_proj, mm0_c, env
        )
        tut_results[name] = res
        _, _, sz_a, nthms_a, ms_a = res["alpha"]
        _, _, sz_p, nthms_p, ms_p = res["proj"]
        print(f"  PASS {name:24s} alpha={sz_a:7d} B ({nthms_a} thms, {ms_a:5.0f} ms)  proj={sz_p:7d} B ({nthms_p} thms, {ms_p:5.0f} ms)")

    lines_126 = (tut_dir / "126_quotMkType.ndjson").read_text().splitlines()
    lines_129 = (tut_dir / "129_quotSoundType.ndjson").read_text().splitlines()
    lines_130 = (tut_dir / "130_quotLiftReduction.ndjson").read_text().splitlines()
    lines_prod = (tut_dir / "084_Prod.snd.ndjson").read_text().splitlines()
    lines_punit = (tut_dir / "042_pUnitType.ndjson").read_text().splitlines()
    lines_bool = (tut_dir / "037_boolType.ndjson").read_text().splitlines()
    prefix_eq, qchunks, tail_126 = split_126_sections(lines_126)

    print("\n=== 3. Combined quot + .proj + letE on proj.mm0 ===")
    b_comb = build_semantic_base(lines_129, lines_punit, lines_bool)
    b_comb.import_inductive_from_lines(lines_prod, "Prod")
    u0 = b_comb.lvl_zero()
    u1 = b_comb.lvl_succ(u0)
    bool_t = b_comb.const("Bool")
    true_t = b_comb.const("PUnit", [u0])
    true_i = b_comb.const("PUnit.unit", [u0])
    b_true = b_comb.const("Bool.true")
    b_false = b_comb.const("Bool.false")
    # r := fun _ _ : Bool => True
    r_const = b_comb.lam("x", bool_t, b_comb.lam("y", bool_t, true_t))
    # f := fun _ : Bool => Bool.true
    f_const = b_comb.lam("x", bool_t, b_true)
    # h : ∀ a b : Bool, r a b → Eq Bool (f a) (f b) := fun a b _ => Eq.refl Bool Bool.true
    h_proof = b_comb.lam("a", bool_t, b_comb.lam("b", bool_t, b_comb.lam("_", true_t,
        b_comb.apps(b_comb.const("Eq.refl", [u1]), bool_t, b_true))))
    # q := Quot.mk.{1} Bool r Bool.false
    q_mk_false = b_comb.apps(b_comb.const("Quot.mk", [u1]), bool_t, r_const, b_false)
    # lifted := Quot.lift.{1,1} Bool r Bool f h q_mk_false   (reduces to Bool.true)
    lifted = b_comb.apps(b_comb.const("Quot.lift", [u1, u1]), bool_t, r_const, bool_t, f_const, h_proof, q_mk_false)
    # pair := Prod.mk.{0,0} Bool Bool lifted Bool.false
    pair_ty = b_comb.apps(b_comb.const("Prod", [b_comb.lvl_zero(), b_comb.lvl_zero()]), bool_t, bool_t)
    pair_val = b_comb.apps(b_comb.const("Prod.mk", [b_comb.lvl_zero(), b_comb.lvl_zero()]), bool_t, bool_t, lifted, b_false)
    # let p : Prod Bool Bool := pair_val; Eq Bool (Prod.0 p) Bool.true
    # Inside letE body, #0 is p
    proj_p0 = b_comb.proj("Prod", 0, b_comb.bvar(0))
    eq_proj_true = b_comb.apps(b_comb.const("Eq", [u1]), bool_t, proj_p0, b_true)
    comb_ty = b_comb.letE("p", pair_ty, pair_val, eq_proj_true)
    comb_val = b_comb.letE("p", pair_ty, pair_val,
        b_comb.apps(b_comb.const("Eq.refl", [u1]), bool_t, b_true))
    b_comb.add_thm("quotProjLet", [], comb_ty, comb_val)
    comb_path = work / "comb_quot_proj_let.ndjson"
    comb_path.write_text(b_comb.render())
    res_comb = verify_accept_both(
        "comb_quot_proj_let", comb_path, work, alpha_base, proj_base,
        joined_alpha, joined_proj, mm0_c, env, proj_only=True
    )
    _, _, sz_c, nthms_c, ms_c = res_comb["proj"]
    print(f"  PASS comb_quot_proj_let (quot + .proj + letE on proj.mm0): {sz_c} B ({nthms_c} thms, {ms_c:.0f} ms)")

    print("\n=== 4. Valid-export DECLINE (2) controls (must NEVER REJECT) ===")
    # D1a: partial (type only + EOF)
    d1a = work / "d1a_partial_type_eof.ndjson"
    d1a.write_text("\n".join(prefix_eq + qchunks["type"]) + "\n")
    assert_all_outcome(d1a, work, "d1a", alpha_base, proj_base, 2, "DECLINE:", env)
    print("  PASS D1a partial quot (type only + EOF) -> DECLINE (2)")

    # D1b: partial (type only + theorem using Quot)
    d1b_b = NDJSONBuilder(prefix_eq + qchunks["type"])
    u0 = d1b_b.lvl_zero()
    u1_ = d1b_b.lvl_succ(u0)
    d1b_b.add_def("useQuot", ["u"],
        d1b_b.sort(d1b_b.lvl_succ(d1b_b.lvl_param("u"))),
        d1b_b.sort(d1b_b.lvl_param("u")))
    d1b = work / "d1b_partial_type_decl.ndjson"
    d1b.write_text(d1b_b.render())
    assert_all_outcome(d1b, work, "d1b", alpha_base, proj_base, 2, "DECLINE:", env)
    print("  PASS D1b partial quot (type only + decl) -> DECLINE (2)")

    # D1c: partial (type + ctor + decl)
    d1c_b = NDJSONBuilder(prefix_eq + qchunks["type"] + qchunks["ctor"])
    d1c_b.add_def("afterTwo", ["u"],
        d1c_b.sort(d1c_b.lvl_succ(d1c_b.lvl_param("u"))),
        d1c_b.sort(d1c_b.lvl_param("u")))
    d1c = work / "d1c_partial_type_ctor_decl.ndjson"
    d1c.write_text(d1c_b.render())
    assert_all_outcome(d1c, work, "d1c", alpha_base, proj_base, 2, "DECLINE:", env)
    print("  PASS D1c partial quot (type + ctor + decl) -> DECLINE (2)")

    # D2a: reordered (ctor before type, with table lines intact before quot lines)
    # Build table-first, then quot lines reordered!
    def reorder_126(order):
        eq_end = next(i for i, ln in enumerate(lines_126) if '"inductive"' in ln)
        q_lines = {}
        non_q = []
        for ln in lines_126[eq_end + 1:]:
            obj = json.loads(ln)
            if "quot" in obj:
                q_lines[obj["quot"]["kind"]] = ln
            elif "def" in obj:
                def_ln = ln
            else:
                non_q.append(ln)
        return "\n".join(lines_126[:eq_end + 1] + non_q + [q_lines[k] for k in order] + [def_ln]) + "\n"

    d2a = work / "d2a_reordered_ctor_type.ndjson"
    d2a.write_text(reorder_126(["ctor", "type", "lift", "ind"]))
    assert_all_outcome(d2a, work, "d2a", alpha_base, proj_base, 2, "DECLINE:", env)
    print("  PASS D2a reordered quot (ctor, type, lift, ind) -> DECLINE (2)")

    d2b = work / "d2b_reordered_lift_ctor.ndjson"
    d2b.write_text(reorder_126(["type", "lift", "ctor", "ind"]))
    assert_all_outcome(d2b, work, "d2b", alpha_base, proj_base, 2, "DECLINE:", env)
    print("  PASS D2b reordered quot (type, lift, ctor, ind) -> DECLINE (2)")

    # D3: Eq-later (4 canonical quot records BEFORE inductive Eq)
    eq_idx = next(i for i, ln in enumerate(lines_126) if '"inductive"' in ln)
    eq_line = lines_126[eq_idx]
    no_eq_before = [ln for i, ln in enumerate(lines_126) if i != eq_idx]
    # Place inductive Eq right before the final `def` line (after all 4 quot records)
    def_idx = next(i for i, ln in enumerate(no_eq_before) if '"def"' in ln)
    d3_lines = no_eq_before[:def_idx] + [eq_line] + no_eq_before[def_idx:]
    d3 = work / "d3_eq_later.ndjson"
    d3.write_text("\n".join(d3_lines) + "\n")
    assert_all_outcome(d3, work, "d3", alpha_base, proj_base, 2, "DECLINE:", env)
    print("  PASS D3 Eq-later (quot before Eq) -> DECLINE (2)")

    print("\n=== 5. Invalid-export REJECT (1) controls ===")
    # R1: bad/bugs/quot-bad-type.ndjson
    r1_src = suite_dir / "bad/bugs/quot-bad-type.ndjson"
    assert_all_outcome(r1_src, work, "r1_bad_type", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R1 bad/bugs/quot-bad-type.ndjson -> REJECT (1)")

    # Helper to mutate one quot line in 126
    def mutate_quot_126(target_kind: str, fn):
        out = []
        for ln in lines_126:
            obj = json.loads(ln)
            if "quot" in obj and obj["quot"]["kind"] == target_kind:
                fn(obj["quot"])
                out.append(json.dumps(obj))
            else:
                out.append(ln)
        return "\n".join(out) + "\n"

    # R2a: invalid kind
    r2a = work / "r2a_bad_kind.ndjson"
    r2a.write_text(mutate_quot_126("type", lambda q: q.__setitem__("kind", "bogus")))
    assert_all_outcome(r2a, work, "r2a", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R2a invalid quot kind -> REJECT (1)")

    # R2b: wrong name for kind
    r2b = work / "r2b_bad_name.ndjson"
    r2b.write_text(mutate_quot_126("type", lambda q: q.__setitem__("name", 1)))  # name 1 = Eq
    assert_all_outcome(r2b, work, "r2b", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R2b wrong quot name -> REJECT (1)")

    # R2c: wrong universe count (Quot with 0 uvars)
    r2c = work / "r2c_bad_uvars.ndjson"
    r2c.write_text(mutate_quot_126("type", lambda q: q.__setitem__("levelParams", [])))
    assert_all_outcome(r2c, work, "r2c", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R2c wrong quot universe count -> REJECT (1)")

    # R2d: duplicate universe param on Quot.lift
    r2d = work / "r2d_dup_lps.ndjson"
    r2d.write_text(mutate_quot_126("lift", lambda q: q.__setitem__("levelParams", [q["levelParams"][0], q["levelParams"][0]])))
    assert_all_outcome(r2d, work, "r2d", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R2d duplicate quot universe param -> REJECT (1)")

    # R2e: wrong type on ctor / lift / ind
    for k in ("ctor", "lift", "ind"):
        p = work / f"r2e_bad_type_{k}.ndjson"
        # expr 0 is Sort 0 (Prop) — not canonical for any quot record
        p.write_text(mutate_quot_126(k, lambda q: q.__setitem__("type", 0)))
        assert_all_outcome(p, work, f"r2e_{k}", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R2e wrong quot type on ctor/lift/ind -> REJECT (1)")

    # R2f: letE-disguised quot type (zeta-reduces to canonicalQuotType but has raw letE)
    b_letq = NDJSONBuilder(prefix_eq)
    u_p = b_letq.lvl_param("u")
    sort_u = b_letq.sort(u_p)
    sort_u1 = b_letq.sort(b_letq.lvl_succ(u_p))
    # let x : Sort (u+1) := Sort u; (α : Sort u) → (α → α → Prop) → Sort u
    r_ty = b_letq.forallE("a", b_letq.bvar(0), b_letq.forallE("b", b_letq.bvar(1), b_letq.sort(0)))
    body_q = b_letq.forallE("α", sort_u, b_letq.forallE("r", r_ty, sort_u))
    let_q_ty = b_letq.letE("unused", sort_u1, sort_u, body_q)
    b_letq.lines.append(json.dumps({
        "quot": {"kind": "type", "name": b_letq.name("Quot"), "levelParams": [b_letq.name("u")], "type": let_q_ty}
    }))
    r2f = work / "r2f_let_disguised_quot.ndjson"
    r2f.write_text(b_letq.render())
    assert_all_outcome(r2f, work, "r2f", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R2f letE-disguised quot type -> REJECT (1)")

    # R3a: duplicate quot record (type, type)
    q_type_ln = qchunks["type"][-1]
    r3a = work / "r3a_dup_type.ndjson"
    r3a.write_text("\n".join(prefix_eq + qchunks["type"] + [q_type_ln]) + "\n")
    assert_all_outcome(r3a, work, "r3a", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R3a duplicate quot 'type' record -> REJECT (1)")

    # R3b: second full 4-record quot block after valid quot block
    all_q_lines = [qchunks[k][-1] for k in ("type", "ctor", "lift", "ind")]
    r3b = work / "r3b_second_quot_block.ndjson"
    r3b.write_text("\n".join(lines_126 + all_q_lines) + "\n")
    assert_all_outcome(r3b, work, "r3b", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R3b second quot block after admission -> REJECT (1)")

    # R4a: Quot name already taken before full quot block
    b_r4a = NDJSONBuilder(prefix_eq)
    b_r4a.add_axiom("Quot", [], b_r4a.sort(0))
    # Append the 4 quot chunks (note: we must avoid re-defining existing names/exprs — use lines_126 with axiom inserted right after Eq)
    r4a_b = NDJSONBuilder(prefix_eq)
    # Build via clean builder: insert axiom Quot : Prop right after Eq using fresh indices in lines_126
    max_in = max(json.loads(l)["in"] for l in lines_126 if "in" in json.loads(l))
    max_ie = max(json.loads(l)["ie"] for l in lines_126 if "ie" in json.loads(l))
    # Find index of `Quot` in lines_126 and `Sort 0`
    q_name_idx = json.loads(qchunks["type"][-1])["quot"]["name"]
    q_ind_name_idx = json.loads(qchunks["ind"][-1])["quot"]["name"]
    # Move `in` line defining Quot before Eq, add `axiom Quot : Prop`, then keep rest of 126
    in_quot_ln = next(l for l in lines_126 if json.loads(l).get("in") == q_name_idx)
    rest_no_in_quot = [l for l in lines_126[len(prefix_eq):] if l != in_quot_ln]
    ax_quot_ln = json.dumps({"axiom": {"name": q_name_idx, "levelParams": [], "type": 0, "isUnsafe": False}})
    r4a = work / "r4a_name_taken_before.ndjson"
    r4a.write_text("\n".join(prefix_eq + [in_quot_ln, ax_quot_ln] + rest_no_in_quot) + "\n")
    assert_all_outcome(r4a, work, "r4a", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R4a Quot already taken before quot -> REJECT (1)")

    # R4b: Quot.ind declared AFTER valid quot block
    ax_qind_ln = json.dumps({"axiom": {"name": q_ind_name_idx, "levelParams": [], "type": 0, "isUnsafe": False}})
    r4b = work / "r4b_name_taken_after.ndjson"
    r4b.write_text("\n".join(lines_126 + [ax_qind_ln]) + "\n")
    assert_all_outcome(r4b, work, "r4b", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R4b Quot.ind declared after quot -> REJECT (1)")

    # R5a: Non-standard Eq (axiom Eq : Prop) before 4 canonical quot records
    eq_name_idx = json.loads(lines_126[eq_idx])["inductive"]["types"][0]["name"]
    fake_eq_ax = json.dumps({"axiom": {"name": eq_name_idx, "levelParams": [], "type": 0, "isUnsafe": False}})
    r5a = work / "r5a_axiom_eq.ndjson"
    r5a.write_text("\n".join(lines_126[:eq_idx] + [fake_eq_ax] + lines_126[eq_idx + 1:]) + "\n")
    assert_all_outcome(r5a, work, "r5a", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R5a non-standard Eq (axiom Eq : Prop) before quot -> REJECT (1)")

    # R5b: Non-standard inductive Eq (PUnit renamed to Eq!) before 4 canonical quot records
    b_r5b = NDJSONBuilder()
    renamed_punit = []
    for ln in lines_punit:
        obj = json.loads(ln)
        if "in" in obj and "str" in obj:
            if obj["str"]["str"] == "PUnit":
                obj["str"]["str"] = "Eq"
            elif obj["str"]["str"] == "unit":
                obj["str"]["str"] = "refl"
        renamed_punit.append(json.dumps(obj))
    b_r5b.import_inductive_from_lines(renamed_punit, "Eq")
    # Add 4 canonical quot records after this bogus inductive Eq
    u_p = b_r5b.lvl_param("u")
    v_p = b_r5b.lvl_param("v")
    rTy = b_r5b.forallE("a", b_r5b.bvar(0), b_r5b.forallE("b", b_r5b.bvar(1), b_r5b.sort(0)))
    qTy = b_r5b.forallE("α", b_r5b.sort(u_p), b_r5b.forallE("r", rTy, b_r5b.sort(u_p)))
    qMkTy = b_r5b.forallE("α", b_r5b.sort(u_p), b_r5b.forallE("r", rTy,
        b_r5b.forallE("a", b_r5b.bvar(1), b_r5b.apps(b_r5b.const("Quot", [u_p]), b_r5b.bvar(2), b_r5b.bvar(1)))))
    invTy = b_r5b.forallE("a", b_r5b.bvar(3), b_r5b.forallE("b", b_r5b.bvar(4),
        b_r5b.forallE("h", b_r5b.apps(b_r5b.bvar(4), b_r5b.bvar(1), b_r5b.bvar(0)),
            b_r5b.apps(b_r5b.const("Eq", [v_p]), b_r5b.bvar(4),
                b_r5b.app(b_r5b.bvar(3), b_r5b.bvar(2)), b_r5b.app(b_r5b.bvar(3), b_r5b.bvar(1))))))
    qLiftTy = b_r5b.forallE("α", b_r5b.sort(u_p), b_r5b.forallE("r", rTy,
        b_r5b.forallE("β", b_r5b.sort(v_p), b_r5b.forallE("f", b_r5b.forallE("_", b_r5b.bvar(2), b_r5b.bvar(1)),
            b_r5b.forallE("h", invTy,
                b_r5b.forallE("q", b_r5b.apps(b_r5b.const("Quot", [u_p]), b_r5b.bvar(4), b_r5b.bvar(3)), b_r5b.bvar(3)))))))
    qTy2 = b_r5b.apps(b_r5b.const("Quot", [u_p]), b_r5b.bvar(1), b_r5b.bvar(0))
    qTy4 = b_r5b.apps(b_r5b.const("Quot", [u_p]), b_r5b.bvar(3), b_r5b.bvar(2))
    qIndTy = b_r5b.forallE("α", b_r5b.sort(u_p), b_r5b.forallE("r", rTy,
        b_r5b.forallE("β", b_r5b.forallE("_", qTy2, b_r5b.sort(0)),
            b_r5b.forallE("h", b_r5b.forallE("a", b_r5b.bvar(2),
                b_r5b.app(b_r5b.bvar(1), b_r5b.apps(b_r5b.const("Quot.mk", [u_p]), b_r5b.bvar(3), b_r5b.bvar(2), b_r5b.bvar(0)))),
                b_r5b.forallE("q", qTy4, b_r5b.app(b_r5b.bvar(2), b_r5b.bvar(0)))))))
    for kind, nm, lps, ty in (
        ("type", "Quot", ["u"], qTy),
        ("ctor", "Quot.mk", ["u"], qMkTy),
        ("lift", "Quot.lift", ["u", "v"], qLiftTy),
        ("ind", "Quot.ind", ["u"], qIndTy),
    ):
        b_r5b.lines.append(json.dumps({
            "quot": {"kind": kind, "name": b_r5b.name(nm), "levelParams": [b_r5b.name(x) for x in lps], "type": ty}
        }))
    r5b = work / "r5b_nonstd_inductive_eq.ndjson"
    r5b.write_text(b_r5b.render())
    assert_all_outcome(r5b, work, "r5b", alpha_base, proj_base, 1, "REJECT:", env)
    print("  PASS R5b non-standard inductive Eq before quot -> REJECT (1)")

    print("\n=== 6. Semantic quotient controls (alpha & proj) ===")
    # S1a: Quot.mk r true = Quot.mk r false by rfl (related via r := fun _ _ => PUnit.{0}, distinct!) -> DECLINE (2)
    b_s1a = build_semantic_base(lines_129, lines_punit, lines_bool)
    u1 = b_s1a.lvl_succ(0)
    bool_t = b_s1a.const("Bool")
    true_t = b_s1a.const("PUnit", [0])
    b_true = b_s1a.const("Bool.true")
    b_false = b_s1a.const("Bool.false")
    r_all = b_s1a.lam("x", bool_t, b_s1a.lam("y", bool_t, true_t))
    q_ty = b_s1a.apps(b_s1a.const("Quot", [u1]), bool_t, r_all)
    mk_t = b_s1a.apps(b_s1a.const("Quot.mk", [u1]), bool_t, r_all, b_true)
    mk_f = b_s1a.apps(b_s1a.const("Quot.mk", [u1]), bool_t, r_all, b_false)
    eq_mk = b_s1a.apps(b_s1a.const("Eq", [u1]), q_ty, mk_t, mk_f)
    b_s1a.add_thm("mkEqByRfl", [], eq_mk, b_s1a.apps(b_s1a.const("Eq.refl", [u1]), q_ty, mk_t))
    s1a = work / "s1a_mk_rfl.ndjson"
    s1a.write_text(b_s1a.render())
    assert_all_outcome(s1a, work, "s1a", alpha_base, proj_base, 2, "DECLINE:", env, check_statements=False)
    print("  PASS S1a Quot.mk r true = Quot.mk r false by rfl -> DECLINE (2)")

    # S1b: IDENTICAL statement proved via Quot.sound -> ACCEPT (0)
    b_s1b = build_semantic_base(lines_129, lines_punit, lines_bool)
    u1 = b_s1b.lvl_succ(0)
    bool_t = b_s1b.const("Bool")
    true_t = b_s1b.const("PUnit", [0])
    true_i = b_s1b.const("PUnit.unit", [0])
    b_true = b_s1b.const("Bool.true")
    b_false = b_s1b.const("Bool.false")
    r_all = b_s1b.lam("x", bool_t, b_s1b.lam("y", bool_t, true_t))
    q_ty = b_s1b.apps(b_s1b.const("Quot", [u1]), bool_t, r_all)
    mk_t = b_s1b.apps(b_s1b.const("Quot.mk", [u1]), bool_t, r_all, b_true)
    mk_f = b_s1b.apps(b_s1b.const("Quot.mk", [u1]), bool_t, r_all, b_false)
    eq_mk = b_s1b.apps(b_s1b.const("Eq", [u1]), q_ty, mk_t, mk_f)
    snd_pf = b_s1b.apps(b_s1b.const("Quot.sound", [u1]), bool_t, r_all, b_true, b_false, true_i)
    b_s1b.add_thm("mkEqBySound", [], eq_mk, snd_pf)
    s1b = work / "s1b_mk_sound.ndjson"
    s1b.write_text(b_s1b.render())
    res_s1b = verify_accept_both(
        "s1b_mk_sound", s1b, work, alpha_base, proj_base, joined_alpha, joined_proj, mm0_c, env
    )
    print(f"  PASS S1b Quot.mk r true = Quot.mk r false via Quot.sound -> ACCEPT (0) (alpha={res_s1b['alpha'][2]} B)")

    # S2: Quot.lift whose function (id : Bool -> Bool) does not respect r := fun _ _ => PUnit.{0}
    b_s2 = build_semantic_base(lines_129, lines_punit, lines_bool)
    u1 = b_s2.lvl_succ(0)
    bool_t = b_s2.const("Bool")
    true_t = b_s2.const("PUnit", [0])
    b_true = b_s2.const("Bool.true")
    r_all = b_s2.lam("x", bool_t, b_s2.lam("y", bool_t, true_t))
    f_id = b_s2.lam("x", bool_t, b_s2.bvar(0))
    # Bogus respect proof: fun a b _ => Eq.refl Bool a (has type Eq Bool a a, NOT Eq Bool a b!)
    bad_h = b_s2.lam("a", bool_t, b_s2.lam("b", bool_t, b_s2.lam("_", true_t,
        b_s2.apps(b_s2.const("Eq.refl", [u1]), bool_t, b_s2.bvar(2)))))
    q_mk = b_s2.apps(b_s2.const("Quot.mk", [u1]), bool_t, r_all, b_true)
    bad_lift = b_s2.apps(b_s2.const("Quot.lift", [u1, u1]), bool_t, r_all, bool_t, f_id, bad_h, q_mk)
    b_s2.add_def("badLiftRespect", [], bool_t, bad_lift)
    s2 = work / "s2_bad_lift_respect.ndjson"
    s2.write_text(b_s2.render())
    assert_all_outcome(s2, work, "s2", alpha_base, proj_base, 2, "DECLINE:", env, check_statements=False)
    print("  PASS S2 Quot.lift non-respecting function -> DECLINE (2)")

    # S3: Wrong value for a reduced Quot.lift (f x = Bool.true, claiming lift f h (mk true) = Bool.false)
    b_s3 = build_semantic_base(lines_129, lines_punit, lines_bool)
    u1 = b_s3.lvl_succ(0)
    bool_t = b_s3.const("Bool")
    true_t = b_s3.const("PUnit", [0])
    b_true = b_s3.const("Bool.true")
    b_false = b_s3.const("Bool.false")
    r_all = b_s3.lam("x", bool_t, b_s3.lam("y", bool_t, true_t))
    f_const = b_s3.lam("x", bool_t, b_true)
    h_ok = b_s3.lam("a", bool_t, b_s3.lam("b", bool_t, b_s3.lam("_", true_t,
        b_s3.apps(b_s3.const("Eq.refl", [u1]), bool_t, b_true))))
    q_mk = b_s3.apps(b_s3.const("Quot.mk", [u1]), bool_t, r_all, b_true)
    lifted = b_s3.apps(b_s3.const("Quot.lift", [u1, u1]), bool_t, r_all, bool_t, f_const, h_ok, q_mk)
    wrong_eq = b_s3.apps(b_s3.const("Eq", [u1]), bool_t, lifted, b_false)
    b_s3.add_thm("wrongLiftVal", [], wrong_eq, b_s3.apps(b_s3.const("Eq.refl", [u1]), bool_t, b_false))
    s3 = work / "s3_wrong_lift_val.ndjson"
    s3.write_text(b_s3.render())
    assert_all_outcome(s3, work, "s3", alpha_base, proj_base, 2, "DECLINE:", env, check_statements=False)
    print("  PASS S3 wrong value for reduced Quot.lift -> DECLINE (2)")

    # S4: Quot.mk at the wrong universe level (Quot.mk.{0} Bool r true, when Bool : Sort 1)
    b_s4 = build_semantic_base(lines_129, lines_punit, lines_bool)
    u0 = b_s4.lvl_zero()
    u1 = b_s4.lvl_succ(u0)
    bool_t = b_s4.const("Bool")
    true_t = b_s4.const("PUnit", [0])
    b_true = b_s4.const("Bool.true")
    r_all = b_s4.lam("x", bool_t, b_s4.lam("y", bool_t, true_t))
    q_ty_1 = b_s4.apps(b_s4.const("Quot", [u1]), bool_t, r_all)
    mk_bad_u = b_s4.apps(b_s4.const("Quot.mk", [u0]), bool_t, r_all, b_true)
    b_s4.add_def("wrongUnivMk", [], q_ty_1, mk_bad_u)
    s4 = work / "s4_wrong_univ_mk.ndjson"
    s4.write_text(b_s4.render())
    assert_all_outcome(s4, work, "s4", alpha_base, proj_base, 2, "DECLINE:", env, check_statements=False)
    print("  PASS S4 Quot.mk at wrong universe -> DECLINE (2)")

    print("\n=== 7. Forged-MMB license & replay controls (quot facts refused without admission) ===")
    for name, src_lines in (("126_quotMkType", lines_126), ("130_quotLiftReduction", lines_130)):
        mmb_path = tut_results[name]["alpha"][0]
        stripped = work / f"stripped_{name}.ndjson"
        stripped.write_text("\n".join(ln for ln in src_lines if '"quot"' not in ln) + "\n")
        r_lic = run(ARENA_BIN, "--check-license", mmb_path, stripped,
                    cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        assert_verdict_line(r_lic, f"forged:{name}:check-license")
        r_rep = run(ARENA_BIN, "--replay-claims", mmb_path, stripped,
                    cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        assert_verdict_line(r_rep, f"forged:{name}:replay-claims")
        print(f"  PASS F1 forged {name} (quot dropped) -> --check-license=1, --replay-claims=1")

    print("\n=== 8. Replay script (leanEvidence) refuses non-empty evidence on quot ===")
    # Feed 126_quotMkType with empty evidence for Eq and NON-empty evidence for Quot
    ev_stdin = '[["Eq"],1,[],[]]\n[["Quot"],1,[],[["SortEq",["zero"],["zero"]]]]\n'
    for label, extra_flags in (("alpha", []), ("proj", ["--proj"])):
        r_ev = subprocess.run(
            [str(REPLAY_BIN), *extra_flags, "--check", str(tut_dir / "126_quotMkType.ndjson")],
            input=ev_stdin,
            text=True,
            capture_output=True,
            cwd=str(LEAN),
            env=env,
        )
        assert r_ev.returncode != 0, (
            f"leanEvidence ({label}) unexpectedly accepted non-empty quot evidence: {r_ev.stdout}{r_ev.stderr}"
        )
        assert "unexpected proof in a quotient admission" in (r_ev.stdout + r_ev.stderr), (
            f"Expected quotient evidence refusal from leanEvidence ({label}), got:\n{r_ev.stdout}{r_ev.stderr}"
        )
        print(f"  PASS E1 ({label}) leanEvidence refused non-empty proof on quot (rc={r_ev.returncode})")

    print("\n=== 9. Formal #print axioms audit ===")
    audit_code = "\n".join([
        "import Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission",
        "import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit",
        "import Mettapedia.Languages.MM0.LeanLogic.ArenaReplay",
        "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity",
        "import Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness",
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.InductiveAdmission.checkQuotStep_sound",
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit.admitInductBlocks5a_allAdmitted",
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.ArenaReplay.addQuot_envOfDeclHistory",
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_history_isErasure",
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_history_wf",
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_trust_theorem",
        "#print axioms Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.shipped_mmb_replay_proj_let_trust_theorem",
    ])
    audit_file = work / "audit_quot_axioms.lean"
    audit_file.write_text(audit_code + "\n")
    r_ax = run(*lake_env_cmd(), "lean", audit_file, cwd=LEAN, expect_code=0, env=env)
    found = 0
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r_ax.stdout, re.DOTALL):
        found += 1
        thm, raw = m.group(1), m.group(2)
        axs = {a.strip() for a in raw.split(",") if a.strip()}
        bad = axs - STD_AXIOMS
        assert not bad, f"Unexpected axioms on {thm}: {bad}"
        print(f"  PASS {thm}: {sorted(axs)}")
    assert found == 7, f"Expected 7 axiom lines, got {found}:\n{r_ax.stdout}\n{r_ax.stderr}"

    print("\nALL QUOTIENT GATE CHECKS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
