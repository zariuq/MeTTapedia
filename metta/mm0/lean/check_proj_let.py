#!/usr/bin/env python3
"""Verification gate for combined `let` + `proj` over `proj.mm0`, safe `opaque` declarations
over both `alpha.mm0` and `proj.mm0`, and supervisor parent-death worker cleanup.

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`, `LeanLogic.module`.
  2. Supervisor parent-death guard: killing the `arenaMM0` supervisor (`SIGKILL`) terminates
     its `--internal-worker-parent` child cleanly with no orphan worker left running.
  3. Safe `opaque` controls on BOTH `alpha.mm0` and `proj.mm0`:
       - O1: `opaque c : Nat := 1` with `Eq Nat c 1 := rfl` -> DECLINE (2);
             identical file with `def c : Nat := 1` -> ACCEPT (0);
             `opaque c : Nat := 1` with `def ok : Nat := c` -> ACCEPT (0).
       - O2: ill-typed `opaque bad : Nat := Prop` -> DECLINE (2).
       - O3: unsafe `opaque` (`isUnsafe: true`) -> DECLINE (2). An `opaque` written together with
             others (`all` with two names) stands alone, as in Lean: `proj.mm0` ACCEPTs (0) it when
             used, and DECLINEs (2) an ill-typed value or its unfolding; `alpha.mm0` DECLINEs (2).
       - O4: forged `equation` world hypothesis for an `opaque` constant (accepted by stock
             `mm0-c` relative to forged spec) -> REFUSED by independent stock `mm0-c`,
             `--check-license` (1), and `--replay-claims` (1) on BOTH `alpha.mm0` and `proj.mm0`.
       - O5: real Arena `bad/bugs/proj-of-subst-prop.ndjson` passes `opaque` and `letE`
             decoding and reaches the projection/reconstructor check (DECLINE 2, never ACCEPT).
  4. Synthetic positive `let` + `proj` (+ `opaque` + `natVal`) controls over `proj.mm0`,
     each verified across `--verify-mmb`, independent `arena_statements.lean --proj`,
     stock `mm0-c`, `--check-license`, `--replay-claims`, deterministic `--prove-mmb`,
     and exact theorem count:
       - P1: `proj` inside `let` under binder (`fun (p : And P Q) => let x : P := p.0; x`);
       - P2: `let` inside `proj` receiver (`projBeta`);
       - P3: `let` + `proj` under higher-order binder (nested `pi` in pushed scope type);
       - P4: `theorem` with `let` + `proj` in BOTH type and proof (`__let0`, `__let1`, `__prop`, main);
       - P5: `let` + `structEta`;
       - P6: `let` + `proj` + `natVal`;
       - P7: depth-6 `let` + `proj` sharing diamond (ACCEPT 0) and depth-24 exponential
             `letE` + `proj` bomb (fast DECLINE 2 via `specZetaSizeCapped`);
       - P8: `opaque` whose value combines `let` + `proj` (ACCEPT 0, no unfolding equation).
  5. MUST-NOT-ACCEPT `let` + `proj` controls:
       - M1: ill-typed UNUSED `let` in a `proj` file (`let x : Prop := Prop; h.0@And`):
             producer DECLINE (2); independent `arena_statements.lean --proj` emits `__let0` + main;
             forged value-only `.mmb` REFUSED by stock `mm0-c`, `--check-license` (1), `--replay-claims` (1).
       - M2: ill-typed `let` under binder in a `proj` file -> DECLINE (2).
       - M3: `094_projProp6`-style illegal dependent data projection inside an UNUSED `let` -> DECLINE (2).
  6. Forged `__let0` claim controls over `proj.mm0` (accepted by stock `mm0-c` against forged
     spec, REFUSED by independent stock `mm0-c`, `--check-license` (1), `--replay-claims` (1)):
       - F1: wrong scope (`empty`) in `__let0`;
       - F2: altered value/type in `__let0`;
       - F3: unlicensed `structInfo` hypothesis in `__let0`.
  7. Unified budget control: tight `--budget 10` on `let` + `proj` fixture -> DECLINE (2).
  8. Real Arena `let` + `proj` + `opaque` suite slice: ZERO `letE (combined with proj)` or
     `unsupported declaration kind 'opaque'` declines; 0 bad files accepted;
     `bad/bugs/ctor-num-fields.ndjson` REJECT (1); `bad/bugs/nested-rec-rule-nfields.ndjson`
     REJECT (1), its exported recursor disagreeing with the recomputed one.
  9. Formal `#print axioms` audit across `ProjLetSoundness`, `ArenaProjNDJSON` zeta lemmas,
     and `LeanAlphaConservativity.shipped_mmb_replay_decl_history_isErasure`: strictly
     standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorryAx`.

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
import signal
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

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

AUDIT_THEOREMS = [
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.specZeta_closedN",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.specZeta_levelWF",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.specZeta_noLetLit",
    "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.specZeta_of_noLetLit",
    "Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.readsTerm_projScopeApartAux_readsScope",
    "Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.typedDefEq_of_semClaimTerm_projJudgmentApartInScope",
    "Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.g_leanProj_eq_inScope_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.mm0_proj_derivesAlpha_judgmentApartInScope_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.mm0_proj_derives_judgmentApartInScope_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.mm0_proj_checks_judgmentApartInScope_sound",
    "Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.shipped_mmb_replay_proj_let_trust_theorem",
    "Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_history_isErasure",
]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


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
                raise SystemExit(
                    f"COMMAND UNEXPECTEDLY SUCCEEDED: {' '.join(map(str, cmd))}\n{combined}"
                )
        elif isinstance(expect_code, tuple):
            if proc.returncode not in expect_code:
                raise SystemExit(
                    f"COMMAND FAILED (got {proc.returncode}, expected {expect_code}): "
                    f"{' '.join(map(str, cmd))}\n{combined}"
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


def extract_suite(suite_path: Path, dest: Path) -> Path:
    if suite_path.is_dir():
        return suite_path
    out = dest / "suite"
    out.mkdir(parents=True, exist_ok=True)
    with tarfile.open(suite_path, "r:*") as tf:
        tf.extractall(out, filter="data")
    return out


def find_suite_files(suite_root: Path):
    by_rel = {}
    for p in sorted(suite_root.rglob("*.ndjson")):
        s = str(p)
        for marker in ("good/", "bad/"):
            idx = s.find(marker)
            if idx != -1:
                by_rel[s[idx:]] = p
                break
    return by_rel


def join_alpha_spec(spec_text: str, joined_alpha_text: str) -> str:
    assert spec_text.count('import "alpha.mm0";') == 1
    return spec_text.replace('import "alpha.mm0";', joined_alpha_text)


def join_proj_spec(spec_text: str, joined_proj_text: str) -> str:
    assert spec_text.count('import "proj.mm0";') == 1
    return spec_text.replace('import "proj.mm0";', joined_proj_text)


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
    val = 1
    for b in text.encode("utf-8"):
        val = (val << 8) | b
    return enc_bits(val)


def enc_name(parts: list[str]) -> str:
    cur = "anon"
    for part in parts:
        cur = f"(strName {cur} {enc_word_str(part)})"
    return cur


class NDJSONBuilder:
    """Append fresh name/level/expr/decl records onto an existing valid NDJSON prefix."""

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
        parts = dotted.split(".")
        cur_id = 0
        cur_path = ""
        for p in parts:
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

    def lam(self, nm: str, ty: int, body: int) -> int:
        return self.expr({"lam": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": "default"}})

    def pi(self, nm: str, ty: int, body: int) -> int:
        return self.expr({"forallE": {"name": self.name(nm), "type": ty, "body": body, "binderInfo": "default"}})

    def letE(self, nm: str, ty: int, val: int, body: int, nondep: bool = False) -> int:
        return self.expr({"letE": {"name": self.name(nm), "type": ty, "value": val, "body": body, "nondep": nondep}})

    def proj(self, type_name: str, idx: int, struct_e: int) -> int:
        return self.expr({"proj": {"typeName": self.name(type_name), "idx": idx, "struct": struct_e}})

    def natVal(self, val: int) -> int:
        return self.expr({"natVal": str(val)})

    def add_axiom(self, nm: str, ty: int, lps: list[str] | None = None, is_unsafe: bool = False):
        self.recs.append({
            "axiom": {
                "name": self.name(nm),
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "isUnsafe": is_unsafe,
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

    def add_opaque(
        self,
        nm: str,
        ty: int,
        val: int,
        lps: list[str] | None = None,
        is_unsafe: bool = False,
        all_names: list[str] | None = None,
    ):
        nid = self.name(nm)
        all_ids = [self.name(a) for a in all_names] if all_names is not None else [nid]
        self.recs.append({
            "opaque": {
                "name": nid,
                "levelParams": [self.name(u) for u in (lps or [])],
                "type": ty,
                "value": val,
                "isUnsafe": is_unsafe,
                "all": all_ids,
            }
        })

    def write(self, path: Path) -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            "\n".join(json.dumps(r, separators=(",", ":")) for r in self.recs) + "\n",
            encoding="utf-8",
        )
        return path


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


def verify_positive_proj(
    name: str,
    ndjson_path: Path,
    expected_thms: int,
    has_axioms: bool,
    proj_base: Path,
    joined_proj: str,
    work: Path,
    mm0_c: str,
    env: dict,
):
    cdir = work / f"pos_{name}"
    cdir.mkdir(parents=True, exist_ok=True)
    vdir = cdir / "verify_out"
    t0 = time.perf_counter()
    run(ARENA_BIN, "--verify-mmb", proj_base, ndjson_path, vdir, expect_code=0, expect_text="ACCEPT:", env=env)
    dt_ms = (time.perf_counter() - t0) * 1000.0
    mmb = vdir / "out.mmb"

    ind_mm0 = cdir / "indep.mm0"
    stmt_cmd = [*lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean", "--proj", "--import", "proj.mm0"]
    if has_axioms:
        stmt_cmd += ["--mmb", str(mmb)]
    stmt_cmd += [str(ndjson_path), str(ind_mm0)]
    run(*stmt_cmd, cwd=LEAN, expect_code=0, expect_text=f"wrote {expected_thms} public MM0 statements", env=env)
    ind_joined = join_proj_spec(ind_mm0.read_text(encoding="utf-8"), joined_proj)
    run(mm0_c, mmb, stdin=ind_joined, expect_code=0, env=env)

    run(ARENA_BIN, "--proj", "--check-license", mmb, ndjson_path, expect_code=0, expect_text="ACCEPT: LICENSE OK", env=env)
    run(ARENA_BIN, "--proj", "--replay-claims", mmb, ndjson_path, expect_code=0, expect_text="VERIFIED:", env=env)

    det1 = cdir / "det1.mmb"
    det2 = cdir / "det2.mmb"
    run(ARENA_BIN, "--prove-mmb", proj_base, ndjson_path, det1, expect_code=0, expect_text="EMITTED:", env=env)
    run(ARENA_BIN, "--prove-mmb", proj_base, ndjson_path, det2, expect_code=0, expect_text="EMITTED:", env=env)
    assert det1.read_bytes() == det2.read_bytes() == mmb.read_bytes(), f"Non-deterministic MMB on {name}"

    n_thms = len(re.findall(r"(?m)^theorem ", ind_mm0.read_text(encoding="utf-8")))
    assert n_thms == expected_thms, f"{name}: expected {expected_thms} theorems, got {n_thms}"
    print(f"  PASS {name:34s} thms={n_thms:2d}  mmb={mmb.stat().st_size:7d} B  {dt_ms:6.1f} ms")
    return mmb, ind_mm0


def verify_positive_alpha(
    name: str,
    ndjson_path: Path,
    expected_thms: int,
    alpha_base: Path,
    joined_alpha: str,
    work: Path,
    mm0_c: str,
    env: dict,
):
    cdir = work / f"alpha_pos_{name}"
    cdir.mkdir(parents=True, exist_ok=True)
    vdir = cdir / "verify_out"
    run(ARENA_BIN, "--verify-mmb", alpha_base, ndjson_path, vdir, expect_code=0, expect_text="ACCEPT:", env=env)
    mmb = vdir / "out.mmb"
    ind_mm0 = cdir / "indep.mm0"
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        str(ndjson_path), str(ind_mm0),
        cwd=LEAN, expect_code=0, expect_text=f"wrote {expected_thms} public MM0 statements", env=env,
    )
    run(mm0_c, mmb, stdin=join_alpha_spec(ind_mm0.read_text(encoding="utf-8"), joined_alpha), expect_code=0, env=env)
    run(ARENA_BIN, "--check-license", mmb, ndjson_path, expect_code=0, expect_text="ACCEPT: LICENSE OK", env=env)
    run(ARENA_BIN, "--replay-claims", mmb, ndjson_path, expect_code=0, expect_text="VERIFIED:", env=env)
    return mmb, ind_mm0


def test_supervisor_kills_worker(proj_base: Path, slow_ndjson: Path, work: Path, env: dict):
    """Kill the arenaMM0 supervisor with SIGKILL and verify its child worker exits cleanly."""
    vdir = work / "kill_parent_out"
    proc = subprocess.Popen(
        [str(ARENA_BIN), "--verify-mmb", str(proj_base), str(slow_ndjson), str(vdir)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
    )
    child_pid = None
    deadline = time.perf_counter() + 5.0
    while time.perf_counter() < deadline:
        ps = subprocess.run(
            ["ps", "-o", "pid=", "--ppid", str(proc.pid)],
            capture_output=True, text=True,
        )
        pids = [int(x) for x in ps.stdout.split() if x.strip().isdigit()]
        if pids:
            child_pid = pids[0]
            break
        if proc.poll() is not None:
            break
        time.sleep(0.02)
    assert child_pid is not None, "Could not observe spawned --internal-worker-parent child"

    # Hard-kill supervisor (SIGKILL)
    os.kill(proc.pid, signal.SIGKILL)
    proc.wait(timeout=5)

    # Child worker MUST exit on stdin EOF within 2 seconds (no orphan left alive!)
    end_deadline = time.perf_counter() + 2.0
    alive = True
    while time.perf_counter() < end_deadline:
        try:
            os.kill(child_pid, 0)
            # Check zombie state via /proc/<pid>/stat
            stat_path = Path(f"/proc/{child_pid}/stat")
            if not stat_path.exists() or " Z " in stat_path.read_text(encoding="utf-8"):
                alive = False
                break
        except ProcessLookupError:
            alive = False
            break
        time.sleep(0.02)
    assert not alive, f"Orphan worker PID {child_pid} still alive 2s after supervisor SIGKILL!"
    print(f"  PASS parent-death guard: SIGKILL on supervisor {proc.pid} terminated worker {child_pid} cleanly")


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
        work_tmp = tempfile.TemporaryDirectory(prefix="check_proj_let_")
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

    joined_alpha = run(mm0_rs, "join", "alpha.mm0", cwd=HERE, env=env).stdout
    joined_proj = run(mm0_rs, "join", "proj.mm0", cwd=HERE, env=env).stdout

    alpha_base = work / "alpha_base.mmb"
    proj_base = work / "proj_base.mmb"
    run(mm0_rs, "compile", HERE / "alpha.mm0", alpha_base, env=env)
    run(mm0_rs, "compile", HERE / "proj.mm0", proj_base, env=env)

    suite_root = extract_suite(args.suite.resolve(), work)
    by_rel = find_suite_files(suite_root)

    # 2. Supervisor parent-death guard
    print("\n=== 2. Supervisor parent-death guard ===")
    test_supervisor_kills_worker(proj_base, by_rel["good/tutorial/082_RBTree.id_spec.ndjson"], work, env)

    # Common inductive prefixes extracted from real Lean Arena exports
    eq_nat_prefix = load_prefix_through_inducts(by_rel["good/bugs/nat-log2-not-native.ndjson"], 2)  # Eq, Nat
    eq_nat_ofnat_prefix = load_prefix_through_inducts(by_rel["good/bugs/nat-log2-not-native.ndjson"], 3)  # Eq, Nat, OfNat
    prod_and_eq_prefix = load_prefix_through_inducts(by_rel["good/tutorial/112_structEta.ndjson"], 3)  # Prod, And, Eq
    prop6_prefix = load_prefix_through_inducts(by_rel["bad/tutorial/094_projProp6.ndjson"], 3)  # PUnit, Eq, PropStructure

    # 3. Safe `opaque` controls on BOTH alpha.mm0 and proj.mm0
    print("\n=== 3. Safe `opaque` controls (alpha.mm0 + proj.mm0) ===")
    opq_dir = work / "opaque_ctrls"
    opq_dir.mkdir(parents=True)

    def make_nat_eq_case(fname: str, is_opaque: bool, use_rfl: bool, bad_val: bool = False,
                         is_unsafe: bool = False, mutual: bool = False) -> Path:
        b = NDJSONBuilder(eq_nat_prefix)
        l1 = b.level_succ(0)
        e_prop = b.sort(0)
        e_nat = b.const("Nat", [])
        e_one = b.natVal(1)
        e_eq = b.const("Eq", [l1])
        e_refl = b.const("Eq.refl", [l1])
        val = e_prop if bad_val else e_one
        if is_opaque:
            all_nms = ["c", "c2"] if mutual else None
            b.add_opaque("c", e_nat, val, is_unsafe=is_unsafe, all_names=all_nms)
        else:
            b.add_def("c", e_nat, val)
        e_c = b.const("c", [])
        if use_rfl:
            e_eq_ty = b.appN(e_eq, [e_nat, e_c, e_one])
            e_eq_pf = b.appN(e_refl, [e_nat, e_c])
            b.add_def("checkEq", e_eq_ty, e_eq_pf)
        else:
            b.add_def("useC", e_nat, e_c)
        return b.write(opq_dir / fname)

    def make_proj_opaque_case(fname: str, is_opaque: bool, use_rfl: bool, bad_val: bool = False,
                              is_unsafe: bool = False, mutual: bool = False) -> Path:
        """Contains a real `.proj` expression so `proj_base` routes through `produceProjMMB`."""
        b = NDJSONBuilder(prod_and_eq_prefix)
        l1 = b.level_succ(0)
        e_prop = b.sort(0)
        e_type0 = b.sort(l1)
        e_prod_type = b.appN(b.const("Prod", [l1, l1]), [e_type0, e_type0])
        e_pair = b.appN(b.const("Prod.mk", [l1, l1]), [e_type0, e_type0, e_prop, e_prop])
        e_fst_pair = b.proj("Prod", 0, e_pair)
        e_eq = b.const("Eq", [b.level_succ(l1)])
        e_refl = b.const("Eq.refl", [b.level_succ(l1)])
        val = e_pair if bad_val else e_fst_pair
        if is_opaque:
            all_nms = ["c", "c2"] if mutual else None
            b.add_opaque("c", e_type0, val, is_unsafe=is_unsafe, all_names=all_nms)
        else:
            b.add_def("c", e_type0, val)
        e_c = b.const("c", [])
        if use_rfl:
            e_eq_ty = b.appN(e_eq, [e_type0, e_c, e_prop])
            e_eq_pf = b.appN(e_refl, [e_type0, e_c])
            b.add_def("checkEq", e_eq_ty, e_eq_pf)
        else:
            e_pair_c = b.appN(b.const("Prod.mk", [l1, l1]), [e_type0, e_type0, e_c, e_prop])
            b.add_def("useC", e_type0, b.proj("Prod", 0, e_pair_c))
        return b.write(opq_dir / fname)

    # O1a: opaque c := 1 with Eq c 1 := rfl -> DECLINE (2) on both alpha & proj (incl. real `.proj` route)
    o1_bad = make_nat_eq_case("o1_opaque_rfl.ndjson", is_opaque=True, use_rfl=True)
    run(ARENA_BIN, "--verify-mmb", alpha_base, o1_bad, opq_dir / "o1_bad_alpha", expect_code=2, expect_text="DECLINE:", env=env)
    run(ARENA_BIN, "--verify-mmb", proj_base, o1_bad, opq_dir / "o1_bad_proj", expect_code=2, expect_text="DECLINE:", env=env)
    o1_proj_bad = make_proj_opaque_case("o1_proj_opaque_rfl.ndjson", is_opaque=True, use_rfl=True)
    run(ARENA_BIN, "--verify-mmb", proj_base, o1_proj_bad, opq_dir / "o1_proj_bad", expect_code=2, expect_text="DECLINE:", env=env)
    # O1b: identical file with def -> ACCEPT (0) on both alpha & proj (real `.proj` route)
    o1_def = make_nat_eq_case("o1_def_rfl.ndjson", is_opaque=False, use_rfl=True)
    verify_positive_alpha("o1_def_rfl", o1_def, 2, alpha_base, joined_alpha, work, mm0_c, env)
    o1_proj_def = make_proj_opaque_case("o1_proj_def_rfl.ndjson", is_opaque=False, use_rfl=True)
    verify_positive_proj("o1_proj_def_rfl", o1_proj_def, 2, False, proj_base, joined_proj, work, mm0_c, env)
    # O1c: opaque used without unfolding -> ACCEPT (0) on both alpha & proj (real `.proj` route)
    o1_use = make_nat_eq_case("o1_opaque_use.ndjson", is_opaque=True, use_rfl=False)
    o1_alpha_mmb, o1_alpha_spec = verify_positive_alpha("o1_opaque_use", o1_use, 2, alpha_base, joined_alpha, work, mm0_c, env)
    o1_proj_use = make_proj_opaque_case("o1_proj_opaque_use.ndjson", is_opaque=True, use_rfl=False)
    o1_proj_mmb, o1_proj_spec = verify_positive_proj("o1_proj_opaque_use", o1_proj_use, 2, False, proj_base, joined_proj, work, mm0_c, env)
    print("  O1 PASS  opaque blocks rfl (DECLINE 2), def accepts rfl (ACCEPT 0), opaque use accepts (ACCEPT 0) on BOTH alpha & proj")

    # O2: ill-typed opaque value -> DECLINE (2) on both alpha & proj (real `.proj` route)
    o2_bad = make_nat_eq_case("o2_opaque_bad_val.ndjson", is_opaque=True, use_rfl=False, bad_val=True)
    run(ARENA_BIN, "--verify-mmb", alpha_base, o2_bad, opq_dir / "o2_alpha", expect_code=2, expect_text="DECLINE:", env=env)
    o2_proj_bad = make_proj_opaque_case("o2_proj_opaque_bad_val.ndjson", is_opaque=True, use_rfl=False, bad_val=True)
    run(ARENA_BIN, "--verify-mmb", proj_base, o2_proj_bad, opq_dir / "o2_proj", expect_code=2, expect_text="DECLINE:", env=env)
    print("  O2 PASS  ill-typed opaque value DECLINEs (2) on both alpha.mm0 and proj.mm0")

    # O3: unsafe opaque -> DECLINE (2) on both alpha & proj (real `.proj` route)
    o3_unsafe = make_nat_eq_case("o3_opaque_unsafe.ndjson", is_opaque=True, use_rfl=False, is_unsafe=True)
    o3_proj_unsafe = make_proj_opaque_case("o3_proj_opaque_unsafe.ndjson", is_opaque=True, use_rfl=False, is_unsafe=True)
    run(ARENA_BIN, "--verify-mmb", alpha_base, o3_unsafe, opq_dir / "o3_unsafe_alpha", expect_code=2, expect_text="DECLINE:", env=env)
    run(ARENA_BIN, "--verify-mmb", proj_base, o3_proj_unsafe, opq_dir / "o3_unsafe_proj", expect_code=2, expect_text="DECLINE:", env=env)
    # The `all` list of an opaque only says which declarations were written together: Lean checks each
    # alone, and so does the proj route. The alpha route takes no list of more than one name.
    o3_mutual = make_nat_eq_case("o3_opaque_mutual.ndjson", is_opaque=True, use_rfl=False, mutual=True)
    run(ARENA_BIN, "--verify-mmb", alpha_base, o3_mutual, opq_dir / "o3_mutual_alpha", expect_code=2, expect_text="DECLINE:", env=env)
    o3_proj_mutual = make_proj_opaque_case("o3_proj_opaque_mutual.ndjson", is_opaque=True, use_rfl=False, mutual=True)
    o3_mutual_mmb, o3_mutual_spec = verify_positive_proj("o3_proj_opaque_mutual", o3_proj_mutual, 2, False, proj_base, joined_proj, work, mm0_c, env)
    assert o3_mutual_mmb.read_bytes() == o1_proj_mmb.read_bytes(), "the `all` list of an opaque changed its proof"
    assert o3_mutual_spec.read_text() == o1_proj_spec.read_text(), "the `all` list of an opaque changed its statements"
    for tag, bad_val, use_rfl in [("bad_val", True, False), ("rfl", False, True)]:
        refused = make_proj_opaque_case(f"o3_proj_opaque_mutual_{tag}.ndjson", is_opaque=True, use_rfl=use_rfl, bad_val=bad_val, mutual=True)
        run(ARENA_BIN, "--verify-mmb", proj_base, refused, opq_dir / f"o3_mutual_{tag}_proj", expect_code=2, expect_text="DECLINE:", env=env)
    print("  O3 PASS  unsafe opaque DECLINEs (2) on both; the `all` list changes nothing on proj.mm0 and DECLINEs (2) on alpha.mm0")

    # O4: forged `equation` world hypothesis for an opaque constant (`opaque c : Nat := 0`)
    b_o4 = NDJSONBuilder(eq_nat_prefix)
    e_nat0 = b_o4.const("Nat", [])
    e_zero0 = b_o4.const("Nat.zero", [])
    b_o4.add_opaque("c", e_nat0, e_zero0)
    b_o4.add_def("useC", e_nat0, b_o4.const("c", []))
    o4_ndjson = b_o4.write(opq_dir / "o4_opaque_zero.ndjson")
    o4_alpha_mmb, o4_alpha_ind = verify_positive_alpha("o4_clean", o4_ndjson, 2, alpha_base, joined_alpha, work, mm0_c, env)
    o4_proj_ind = opq_dir / "o4_proj_indep.mm0"
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--proj", "--import", "proj.mm0", str(o4_ndjson), str(o4_proj_ind),
        cwd=LEAN, expect_code=0, expect_text="wrote 2 public MM0 statements", env=env,
    )

    nm_nat = enc_name(["Nat"])
    nm_zero = enc_name(["Nat", "zero"])
    nm_c = enc_name(["c"])
    forged_eq_hyp = (
        f"$ equation E zero (constant {nm_c} nil) (constant {nm_zero} nil) (constant {nm_nat} nil) $"
    )
    for route, imp_file, joined_lib, ind_spec_path, extra_flag in [
        ("alpha", "alpha.mm0", joined_alpha, o4_alpha_ind, []),
        ("proj", "proj.mm0", joined_proj, o4_proj_ind, ["--proj"]),
    ]:
        fdir = opq_dir / f"o4_forged_{route}"
        fdir.mkdir(parents=True)
        for fn in ("core.mm0", "alpha.mm0", "proj.mm0"):
            shutil.copy2(HERE / fn, fdir / fn)
        mm1_src = (
            f'import "{imp_file}";\n'
            f'pub theorem c (E: world)\n'
            f'  (h1: $ has E {nm_zero} zero (constant {nm_nat} nil) $):\n'
            f'  $ eq E zero empty (constant {nm_zero} nil) (constant {nm_zero} nil) (constant {nm_nat} nil) $ =\n'
            "'(constEq h1 levelsNil (instConst instNil));\n\n"
            f'pub theorem useC (E: world)\n'
            f'  (h1: $ has E {nm_c} zero (constant {nm_nat} nil) $)\n'
            f'  (h2: {forged_eq_hyp}):\n'
            f'  $ eq E zero empty (constant {nm_c} nil) (constant {nm_c} nil) (constant {nm_nat} nil) $ =\n'
            "'(constEq h1 levelsNil (instConst instNil));\n"
        )
        forged_spec = (
            f'import "{imp_file}";\n'
            f'theorem c (E: world):\n'
            f'  $ has E {nm_zero} zero (constant {nm_nat} nil) $ >\n'
            f'  $ eq E zero empty (constant {nm_zero} nil) (constant {nm_zero} nil) (constant {nm_nat} nil) $;\n\n'
            f'theorem useC (E: world):\n'
            f'  $ has E {nm_c} zero (constant {nm_nat} nil) $ >\n'
            f'  {forged_eq_hyp} >\n'
            f'  $ eq E zero empty (constant {nm_c} nil) (constant {nm_c} nil) (constant {nm_nat} nil) $;\n'
        )
        f_mm1 = fdir / "forged_opq_eq.mm1"
        f_mmb = fdir / "forged_opq_eq.mmb"
        f_mm1.write_text(mm1_src, encoding="utf-8")
        run(mm0_rs, "compile", f_mm1, f_mmb, cwd=fdir, expect_code=0, env=env)
        # Stock mm0-c accepts relative to forged spec
        forged_joined = forged_spec.replace(f'import "{imp_file}";', joined_lib)
        run(mm0_c, f_mmb, stdin=forged_joined, expect_code=0, env=env)
        # Stock mm0-c MUST refuse against independent NDJSON spec
        ind_joined = ind_spec_path.read_text(encoding="utf-8").replace(f'import "{imp_file}";', joined_lib)
        run(mm0_c, f_mmb, stdin=ind_joined, expect_code="nonzero", env=env)
        # --check-license and --replay-claims MUST REFUSE (exit 1)
        run(ARENA_BIN, *extra_flag, "--check-license", f_mmb, o4_ndjson, expect_code=1, expect_text="unlicensed world hypothesis", env=env)
        run(ARENA_BIN, *extra_flag, "--replay-claims", f_mmb, o4_ndjson, expect_code=1, expect_text="unlicensed world hypothesis", env=env)
    print("  O4 PASS  forged `equation` for opaque accepted on forged spec, REFUSED by independent mm0-c + --check-license (1) + --replay-claims (1) on BOTH alpha & proj")

    # O5: bad/bugs/proj-of-subst-prop.ndjson reaches projection/reconstructor check
    r_o5 = run(
        ARENA_BIN, "--verify-mmb", proj_base, by_rel["bad/bugs/proj-of-subst-prop.ndjson"],
        opq_dir / "o5_pr14806", expect_code=2, expect_text="DECLINE:", env=env,
    )
    o5_out = r_o5.stdout + r_o5.stderr
    assert "unsupported declaration kind 'opaque'" not in o5_out, f"Still blocked on opaque:\n{o5_out}"
    assert "letE (combined with proj)" not in o5_out, f"Still blocked on let+proj:\n{o5_out}"
    o5_last = [ln for ln in o5_out.splitlines() if ln.strip()][-1]
    print(f"  O5 PASS  bad/bugs/proj-of-subst-prop reaches check -> rc=2  {o5_last}")

    # 4. Synthetic positive `let` + `proj` (+ `natVal` + `opaque`) controls
    print("\n=== 4. Synthetic positive `let` + `proj` controls (`proj.mm0`) ===")
    syn_dir = work / "syn_proj_let"
    syn_dir.mkdir(parents=True)

    def add_pq_axioms(b: NDJSONBuilder):
        e_prop = b.sort(0)
        b.add_axiom("P", e_prop)
        b.add_axiom("Q", e_prop)
        return e_prop, b.const("P"), b.const("Q")

    # P1: proj inside let under binder: def f : (p : And P Q) -> P := fun p => let x : P := p.0@And; x
    b = NDJSONBuilder(prod_and_eq_prefix)
    _, eP, eQ = add_pq_axioms(b)
    eAndPQ = b.appN(b.const("And"), [eP, eQ])
    eBv0 = b.bvar(0)
    eProj0 = b.proj("And", 0, eBv0)
    eLet = b.letE("x", eP, eProj0, eBv0)
    b.add_def("f", b.pi("p", eAndPQ, eP), b.lam("p", eAndPQ, eLet))
    p1_ndjson = b.write(syn_dir / "p1_proj_in_let_under_binder.ndjson")
    p1_mmb, p1_ind = verify_positive_proj("P1_proj_in_let_under_binder", p1_ndjson, 4, True, proj_base, joined_proj, work, mm0_c, env)

    def add_type0_axioms(b: NDJSONBuilder):
        l1 = b.level_succ(0)
        e_type0 = b.sort(l1)
        b.add_axiom("P", e_type0)
        b.add_axiom("Q", e_type0)
        return l1, e_type0, b.const("P"), b.const("Q")

    # P2: let inside proj receiver (projBeta): def f : P := let p : Prod.{0,0} P Q := Prod.mk P Q a b; p.0@Prod
    b = NDJSONBuilder(prod_and_eq_prefix)
    _, _, eP, eQ = add_type0_axioms(b)
    b.add_axiom("a", eP)
    b.add_axiom("b", eQ)
    eProdPQ = b.appN(b.const("Prod", [0, 0]), [eP, eQ])
    eMk = b.appN(b.const("Prod.mk", [0, 0]), [eP, eQ, b.const("a"), b.const("b")])
    eLet = b.letE("p", eProdPQ, eMk, b.proj("Prod", 0, b.bvar(0)))
    b.add_def("f", eP, eLet)
    p2_ndjson = b.write(syn_dir / "p2_let_in_proj_receiver_beta.ndjson")
    verify_positive_proj("P2_let_in_proj_receiver_beta", p2_ndjson, 6, True, proj_base, joined_proj, work, mm0_c, env)

    # P3: let + proj under higher-order binder (nested pi inside pushed scope type + chained let)
    b = NDJSONBuilder(prod_and_eq_prefix)
    _, eP, eQ = add_pq_axioms(b)
    eAndPQ = b.appN(b.const("And"), [eP, eQ])
    eHoTy = b.pi("p", eAndPQ, eP)
    eFnTy = b.pi("g", eHoTy, b.pi("q", eAndPQ, eP))
    # under g (#1), q (#0): let x : P := g q; let y : P := q.0@And; y
    eInner = b.letE("y", eP, b.proj("And", 0, b.bvar(1)), b.bvar(0))
    eOuter = b.letE("x", eP, b.app(b.bvar(1), b.bvar(0)), eInner)
    b.add_def("f", eFnTy, b.lam("g", eHoTy, b.lam("q", eAndPQ, eOuter)))
    p3_ndjson = b.write(syn_dir / "p3_let_proj_under_ho_binder.ndjson")
    verify_positive_proj("P3_let_proj_under_ho_binder", p3_ndjson, 5, True, proj_base, joined_proj, work, mm0_c, env)

    # P4: theorem with let + proj in BOTH type and proof (__let0, __let1, __prop, main)
    b = NDJSONBuilder(prod_and_eq_prefix)
    eProp, eP, eQ = add_pq_axioms(b)
    eAndT_Q = b.appN(b.const("And"), [b.bvar(0), eQ])
    eThmTy = b.letE("T", eProp, eP, b.pi("h", eAndT_Q, b.bvar(1)))
    eAndPQ = b.appN(b.const("And"), [eP, eQ])
    eThmVal = b.lam("h", eAndPQ, b.letE("r", eP, b.proj("And", 0, b.bvar(0)), b.bvar(0)))
    b.add_thm("t", eThmTy, eThmVal)
    p4_ndjson = b.write(syn_dir / "p4_thm_let_proj_both.ndjson")
    verify_positive_proj("P4_thm_let_proj_type_and_proof", p4_ndjson, 6, True, proj_base, joined_proj, work, mm0_c, env)

    # P5: let + structEta
    b = NDJSONBuilder(prod_and_eq_prefix)
    l1, _, eP, eQ = add_type0_axioms(b)
    eProdPQ = b.appN(b.const("Prod", [0, 0]), [eP, eQ])
    b.add_axiom("x", eProdPQ)
    eX = b.const("x")
    eEta = b.appN(b.const("Prod.mk", [0, 0]), [eP, eQ, b.proj("Prod", 0, eX), b.proj("Prod", 1, eX)])
    eEqTy = b.appN(b.const("Eq", [l1]), [eProdPQ, eX, eEta])
    eReflZ = b.appN(b.const("Eq.refl", [l1]), [eProdPQ, b.bvar(0)])
    b.add_thm("tEta", eEqTy, b.letE("z", eProdPQ, eX, eReflZ))
    p5_ndjson = b.write(syn_dir / "p5_let_structEta.ndjson")
    verify_positive_proj("P5_let_structEta", p5_ndjson, 6, True, proj_base, joined_proj, work, mm0_c, env)

    # P6: let + proj + natVal (using OfNat single-field structure)
    b = NDJSONBuilder(eq_nat_ofnat_prefix)
    eNat = b.const("Nat")
    e3 = b.natVal(3)
    e5 = b.natVal(5)
    eOfNatTy = b.appN(b.const("OfNat", [0]), [eNat, e3])
    eOfNatMk = b.appN(b.const("OfNat.mk", [0]), [eNat, e3, e5])
    b.add_def("fNat", eNat, b.letE("o", eOfNatTy, eOfNatMk, b.proj("OfNat", 0, b.bvar(0))))
    p6_ndjson = b.write(syn_dir / "p6_let_proj_natlit.ndjson")
    verify_positive_proj("P6_let_proj_natlit", p6_ndjson, 4, False, proj_base, joined_proj, work, mm0_c, env)

    # P7a: depth-6 let + proj sharing diamond (ACCEPT 0)
    def build_proj_diamond(fname: str, depth: int) -> Path:
        b = NDJSONBuilder(prod_and_eq_prefix)
        eProp, eP, _ = add_pq_axioms(b)
        eAndPP = b.appN(b.const("And"), [eP, eP])
        b.add_axiom("h0", eAndPP)
        b.add_axiom("op", b.pi("a", eP, b.pi("b", eP, eP)))
        eOp = b.const("op")
        eH0 = b.const("h0")
        eSeed = b.proj("And", 0, eH0)
        eStep = b.appN(eOp, [b.bvar(0), b.bvar(0)])
        cur = b.bvar(0)
        for _ in range(depth - 1):
            cur = b.letE("x", eP, eStep, cur)
        cur = b.letE("x", eP, eSeed, cur)
        b.add_def("diamond", eP, cur)
        return b.write(syn_dir / fname)

    p7_good = build_proj_diamond("p7_diamond_d6.ndjson", 6)
    verify_positive_proj("P7a_let_proj_diamond_d6", p7_good, 4 + 6 + 1, True, proj_base, joined_proj, work, mm0_c, env)

    # P7b: depth-24 exponential letE + proj bomb -> fast DECLINE (2) via specZetaSizeCapped
    p7_bomb = build_proj_diamond("p7_bomb_d24.ndjson", 24)
    t0 = time.perf_counter()
    run(ARENA_BIN, "--verify-mmb", proj_base, p7_bomb, syn_dir / "p7_bomb_out",
        expect_code=2, expect_text="zeta-expanded expression exceeds limit", env=env)
    dt_bomb = time.perf_counter() - t0
    assert dt_bomb < 2.0, f"Bomb cap too slow: {dt_bomb:.2f}s"
    print(f"  PASS P7b_let_proj_bomb_d24              rc=2  {dt_bomb * 1000.0:6.1f} ms  (specZetaSizeCapped)")

    # P8: opaque combining let + proj
    b = NDJSONBuilder(prod_and_eq_prefix)
    _, _, eP, eQ = add_type0_axioms(b)
    b.add_axiom("a", eP)
    b.add_axiom("b", eQ)
    eProdPQ = b.appN(b.const("Prod", [0, 0]), [eP, eQ])
    eMk = b.appN(b.const("Prod.mk", [0, 0]), [eP, eQ, b.const("a"), b.const("b")])
    b.add_opaque("cOpq", eP, b.letE("p", eProdPQ, eMk, b.proj("Prod", 0, b.bvar(0))))
    b.add_def("useCOpq", eP, b.const("cOpq"))
    p8_ndjson = b.write(syn_dir / "p8_opaque_let_proj.ndjson")
    verify_positive_proj("P8_opaque_with_let_and_proj", p8_ndjson, 7, True, proj_base, joined_proj, work, mm0_c, env)

    # 5. MUST-NOT-ACCEPT `let` + `proj` controls (M1-M3)
    print("\n=== 5. MUST-NOT-ACCEPT `let` + `proj` controls (M1-M3) ===")
    neg_dir = work / "neg_proj_let"
    neg_dir.mkdir(parents=True)

    # M1: ill-typed UNUSED let in a proj file (`let x : Prop := Prop; h.0@And`)
    b = NDJSONBuilder(prod_and_eq_prefix)
    eProp, eP, eQ = add_pq_axioms(b)
    b.add_axiom("h", b.appN(b.const("And"), [eP, eQ]))
    eHProj = b.proj("And", 0, b.const("h"))
    b.add_def("d", eP, b.letE("x", eProp, eProp, eHProj))
    m1_bad = b.write(neg_dir / "m1_unused_illtyped_let_proj.ndjson")

    run(ARENA_BIN, "--verify-mmb", proj_base, m1_bad, neg_dir / "m1_out", expect_code=2, expect_text="DECLINE:", env=env)
    # Independent statement generator MUST emit 5 theorems (3 axioms + d__let0 + d)
    m1_spec = neg_dir / "m1_indep.mm0"
    # Build clean value-only version (`def d : P := h.0@And`) to obtain valid axiom levels & forged MMB
    b_val = NDJSONBuilder(prod_and_eq_prefix)
    _, eP2, eQ2 = add_pq_axioms(b_val)
    b_val.add_axiom("h", b_val.appN(b_val.const("And"), [eP2, eQ2]))
    b_val.add_def("d", eP2, b_val.proj("And", 0, b_val.const("h")))
    m1_val_only = b_val.write(neg_dir / "m1_value_only.ndjson")
    m1_val_mmb, _ = verify_positive_proj("M1_value_only_baseline", m1_val_only, 4, True, proj_base, joined_proj, work, mm0_c, env)
    # Build a clean no-axiom `proj + let` fixture to verify independent spec count & value-only refusal.
    b_noax = NDJSONBuilder(prod_and_eq_prefix)
    eProp0 = b_noax.sort(0)
    eAnd00 = b_noax.appN(b_noax.const("And"), [b_noax.bvar(0), b_noax.bvar(0)])
    # def d : (P : Prop) -> And P P -> P := fun P h => let x : Prop := Prop; h.0@And
    eBodyBad = b_noax.letE("x", eProp0, eProp0, b_noax.proj("And", 0, b_noax.bvar(1)))
    b_noax.add_def(
        "d",
        b_noax.pi("P", eProp0, b_noax.pi("h", eAnd00, b_noax.bvar(1))),
        b_noax.lam("P", eProp0, b_noax.lam("h", eAnd00, eBodyBad)),
    )
    m1_noax_bad = b_noax.write(neg_dir / "m1_noax_bad.ndjson")
    b_noax_v = NDJSONBuilder(prod_and_eq_prefix)
    eProp1 = b_noax_v.sort(0)
    eAnd11 = b_noax_v.appN(b_noax_v.const("And"), [b_noax_v.bvar(0), b_noax_v.bvar(0)])
    b_noax_v.add_def(
        "d",
        b_noax_v.pi("P", eProp1, b_noax_v.pi("h", eAnd11, b_noax_v.bvar(1))),
        b_noax_v.lam("P", eProp1, b_noax_v.lam("h", eAnd11, b_noax_v.proj("And", 0, b_noax_v.bvar(0)))),
    )
    m1_noax_val = b_noax_v.write(neg_dir / "m1_noax_val.ndjson")
    m1_noax_mmb, _ = verify_positive_proj("M1_noax_val_only", m1_noax_val, 1, False, proj_base, joined_proj, work, mm0_c, env)
    run(ARENA_BIN, "--verify-mmb", proj_base, m1_noax_bad, neg_dir / "m1_noax_out", expect_code=2, expect_text="DECLINE:", env=env)
    run(
        *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
        "--proj", "--import", "proj.mm0", str(m1_noax_bad), str(m1_spec),
        cwd=LEAN, expect_code=0, expect_text="wrote 2 public MM0 statements", env=env,
    )
    m1_spec_txt = m1_spec.read_text(encoding="utf-8")
    assert "d__let0" in m1_spec_txt
    # Forged value-only MMB MUST BE REFUSED by stock mm0-c, --check-license (1), and --replay-claims (1)!
    run(mm0_c, m1_noax_mmb, stdin=join_proj_spec(m1_spec_txt, joined_proj), expect_code="nonzero", env=env)
    run(ARENA_BIN, "--proj", "--check-license", m1_noax_mmb, m1_noax_bad, expect_code=1, env=env)
    run(ARENA_BIN, "--proj", "--replay-claims", m1_noax_mmb, m1_noax_bad, expect_code=1, env=env)
    print("  M1 PASS  unused ill-typed let in proj file DECLINEs (2); value-only MMB REFUSED by mm0-c, --check-license (1), --replay-claims (1)")

    # M2: ill-typed let under binder in a proj file
    b = NDJSONBuilder(prod_and_eq_prefix)
    l1 = b.level_succ(0)
    eType = b.sort(l1)
    _, eP, eQ = add_pq_axioms(b)
    eAndPQ = b.appN(b.const("And"), [eP, eQ])
    eP0 = b.proj("And", 0, b.bvar(0))
    b.add_def("dBad", b.pi("p", eAndPQ, eP), b.lam("p", eAndPQ, b.letE("x", eType, eP0, eP0)))
    m2_bad = b.write(neg_dir / "m2_bad_binder_let_proj.ndjson")
    run(ARENA_BIN, "--verify-mmb", proj_base, m2_bad, neg_dir / "m2_out", expect_code=2, expect_text="DECLINE:", env=env)
    print("  M2 PASS  ill-typed let under binder in proj file DECLINEs (2)")

    # M3: 094_projProp6-style illegal dependent data projection inside an UNUSED let!
    b = NDJSONBuilder(prop6_prefix)
    l1 = b.level_succ(0)
    eProp = b.sort(0)
    ePUnit0 = b.const("PUnit", [0])
    ePS = b.const("PropStructure", [0, l1])
    # def unusedProp6 : (x : PropStructure.{0, 1}) -> Prop := fun x => let bad : PUnit.{0} := x.5@PropStructure; Prop
    eProjBad = b.proj("PropStructure", 5, b.bvar(0))
    eUnused = b.letE("bad", ePUnit0, eProjBad, eProp)
    b.add_def("unusedProp6", b.pi("x", ePS, eProp), b.lam("x", ePS, eUnused))
    m3_bad = b.write(neg_dir / "m3_unused_projProp6_in_let.ndjson")
    r_m3 = run(ARENA_BIN, "--verify-mmb", proj_base, m3_bad, neg_dir / "m3_out",
               expect_code=2, expect_text="DECLINE:", env=env)
    m3_msg = [ln for ln in (r_m3.stdout + r_m3.stderr).splitlines() if ln.strip()][-1]
    assert "depends on non-Prop field" in m3_msg, f"Unexpected M3 message: {m3_msg}"
    print(f"  M3 PASS  illegal projProp6 hidden in UNUSED let DECLINEs (2): {m3_msg}")

    # 6. Forged `__let0` claim controls over `proj.mm0` (F1 wrong scope, F2 altered val/type, F3 unlicensed structInfo)
    print("\n=== 6. Forged `__let0` claim controls over `proj.mm0` (F1-F3) ===")
    fdir = work / "forged_proj_lets"
    fdir.mkdir(parents=True)
    b_f2 = NDJSONBuilder(prod_and_eq_prefix)
    eProp2 = b_f2.sort(0)
    b_f2.add_axiom("P", eProp2)
    eP2 = b_f2.const("P")
    eAndPP2 = b_f2.appN(b_f2.const("And"), [eP2, eP2])
    b_f2.add_axiom("h", eAndPP2)
    eH2 = b_f2.const("h")
    # def projHelper : P := h.0@And (empty scope -> exercises real `.proj` on proj.mm0 cleanly)
    b_f2.add_def("projHelper", eP2, b_f2.proj("And", 0, eH2))
    # def projLet : (p : Prop) -> P := fun p => let q : Prop := p; projHelper
    b_f2.add_def("projLet", b_f2.pi("p", eProp2, eP2), b_f2.lam("p", eProp2, b_f2.letE("q", eProp2, b_f2.bvar(0), b_f2.const("projHelper"))))
    f2_ndjson = b_f2.write(fdir / "f2_fixture.ndjson")
    f2_mmb, f2_ind = verify_positive_proj("F_fixture_clean", f2_ndjson, 5, True, proj_base, joined_proj, work, mm0_c, env)

    # Extract exact P, h, projHelper, projLet__let0, projLet declarations from f2_ind
    f2_txt = f2_ind.read_text(encoding="utf-8")
    m_P = re.search(r"theorem _dP \(E: world\):\n  (\$ [^\n]+ \$);", f2_txt)
    m_h = re.search(r"theorem _dh \(E: world\)( \{[^}]+\})?:\n(.*?)\n  (\$ [^\n]+ \$);", f2_txt, re.S)
    m_ph = re.search(r"theorem _dprojHelper \(E: world\)( \{[^}]+\})?:\n(.*?)\n  (\$ [^\n]+ \$);", f2_txt, re.S)
    m_let = re.search(r"theorem _dprojLet__let0 \(E: world\)( \{[^}]+\})?:\n(.*?)\n  (\$ [^\n]+ \$);", f2_txt, re.S)
    m_main = re.search(r"theorem _dprojLet \(E: world\)( \{[^}]+\})?:\n(.*?)\n  (\$ [^\n]+ \$);", f2_txt, re.S)
    assert m_P and m_h and m_ph and m_let and m_main, f2_txt

    def fmt_mm1_hyps(raw_hyps: str) -> str:
        lines = [ln.strip() for ln in raw_hyps.splitlines() if ln.strip()]
        out_h = []
        for idx, ln in enumerate(lines, 1):
            body = ln[:-1].strip() if ln.endswith(">") else ln.strip()
            out_h.append(f"  (h{idx}: {body})")
        return "\n".join(out_h)

    nm_and = enc_name(["And"])
    nm_p = enc_name(["P"])
    nm_h = enc_name(["h"])
    nm_ph = enc_name(["projHelper"])
    h_hyps = [ln.strip() for ln in m_h.group(2).splitlines() if ln.strip()]
    h_and_i = next(f"h{i}" for i, ln in enumerate(h_hyps, 1) if f"(has E {nm_and} " in ln)
    h_p_i = next(f"h{i}" for i, ln in enumerate(h_hyps, 1) if f"(has E {nm_p} " in ln)

    ph_hyps = [ln.strip() for ln in m_ph.group(2).splitlines() if ln.strip()]
    ph_and_i = next(f"h{i}" for i, ln in enumerate(ph_hyps, 1) if f"(has E {nm_and} " in ln)
    ph_p_i = next(f"h{i}" for i, ln in enumerate(ph_hyps, 1) if f"(has E {nm_p} " in ln)
    ph_h_i = next(f"h{i}" for i, ln in enumerate(ph_hyps, 1) if f"(has E {nm_h} " in ln)
    ph_si_i = next(f"h{i}" for i, ln in enumerate(ph_hyps, 1) if f"(structInfo E {nm_and} " in ln)

    main_hyps = [ln.strip() for ln in m_main.group(2).splitlines() if ln.strip()]
    m_ph_i = next(f"h{i}" for i, ln in enumerate(main_hyps, 1) if f"(has E {nm_ph} " in ln)

    def mk_const_and(hv):
        return f"(constEq {hv} (levelsNil) (instPi (instSort (instBase)) (instPi (instSort (instBase)) (instSort (instBase)))))"
    def mk_const_p(hv):
        return f"(constEq {hv} (levelsNil) (instSort (instBase)))"

    proof_h = f"(appEq (appEq {mk_const_and(h_and_i)} {mk_const_p(h_p_i)} (substFresh)) {mk_const_p(h_p_i)} (substFresh))"
    eq_p = mk_const_p(ph_p_i)
    eq_and = mk_const_and(ph_and_i)
    eq_and_p = f"(appEq {eq_and} {eq_p} (substFresh))"
    eq_and_pp = f"(appEq {eq_and_p} {eq_p} (substFresh))"
    eq_h = f"(constEq {ph_h_i} (levelsNil) (instApp (instApp (instConst (instNil)) (instConst (instNil))) (instConst (instNil))))"
    inst_ctor = "(instPi (instSort (instBase)) (instPi (instSort (instBase)) (instPi (instVar) (instPi (instVar) (instApp (instApp (instConst (instNil)) (instVar)) (instVar))))))"
    s0 = "(sortEq (levelZero))"
    # Literal walk of `And.intro`'s declared type over `P P`: each step renames the product's
    # binder to a fresh dummy (`alphaPiRename`), as the step's bound variable may occur in no
    # argument that does not depend on it (the product itself included); the final step too.
    walk_a1 = (
        "(! alphaPiRename _ d0 _ _ _ (substPi (substFresh) (substPi (substVar) "
        "(substPi (substFresh) (substApp (substApp (substFresh) (substVar)) (substFresh))))))"
    )
    sub1 = (
        "(substPi (substFresh) (substPi (substVar) "
        "(substPi (substFresh) (substApp (substApp (substFresh) (substVar)) (substFresh)))))"
    )
    walk_a2 = (
        "(! alphaPiRename _ d1 _ _ _ (substPi (substFresh) (substPi (substVar) "
        "(substApp (substFresh) (substVar)))))"
    )
    sub2 = "(substPi (substFresh) (substPi (substVar) (substApp (substFresh) (substVar))))"
    final_alpha = "(! alphaPiRename _ d2 _ _ _ (substFresh))"
    proof_proj_helper = (
        f"(projEqProp {ph_si_i} (belowZero) (levelsNil) {inst_ctor} (instBase) "
        "(appCons (appCons (appNil))) (appNil) "
        f"{eq_and_pp} {eq_h} "
        f"(walkParamsCons {walk_a1} {sub1} (walkParamsCons {walk_a2} {sub2} (walkParamsNil))) "
        f"(walkFieldsGNil) {final_alpha} {eq_p} (levelZero))"
    )
    proof_main = f"(lamEq {s0} (constEq {m_ph_i} (levelsNil) (instConst (instNil))))"
    ph_bind_dummies = (m_ph.group(1) or "").replace(": expr}", " .d0 .d1 .d2: expr}")
    bogus_nm = enc_name(["BogusStruct"])
    forged_si = f"$ structInfo E {bogus_nm} {bogus_nm} zero zero zero zero (univ base) base $"

    forged_let_variants = [
        (
            "F1_wrong_scope",
            'pub theorem _dprojLet__let0 (E: world):\n  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $ =\n\'(sortEq levelZero);\n\n',
            'theorem _dprojLet__let0 (E: world):\n  $ eq E zero empty (univ base) (univ base) (univ (succ base)) $;\n\n',
        ),
        (
            "F2_altered_val_type",
            'pub theorem _dprojLet__let0 (E: world) {x0: expr}:\n  $ eq E zero (push empty x0 (univ base)) (univ base) (univ base) (univ (succ base)) $ =\n\'(sortEq levelZero);\n\n',
            'theorem _dprojLet__let0 (E: world) {x0: expr}:\n  $ eq E zero (push empty x0 (univ base)) (univ base) (univ base) (univ (succ base)) $;\n\n',
        ),
        (
            "F3_unlicensed_structInfo",
            f'pub theorem _dprojLet__let0 (E: world) {{x0: expr}}\n  (h1: {forged_si}):\n  $ eq E zero (push empty x0 (univ base)) x0 x0 (univ base) $ =\n\'(var here);\n\n',
            f'theorem _dprojLet__let0 (E: world) {{x0: expr}}:\n  {forged_si} >\n  $ eq E zero (push empty x0 (univ base)) x0 x0 (univ base) $;\n\n',
        ),
    ]

    f2_ind_joined = join_proj_spec(f2_txt, joined_proj)
    for tag, let_mm1, let_mm0 in forged_let_variants:
        cdir = fdir / tag
        cdir.mkdir(parents=True)
        for fn in ("core.mm0", "alpha.mm0", "proj.mm0"):
            shutil.copy2(HERE / fn, cdir / fn)
        mm1_full = (
            'import "proj.mm0";\n'
            f'pub theorem _dP (E: world):\n  {m_P.group(1)} =\n\'(sortEq (levelZero));\n\n'
            f'pub theorem _dh (E: world){m_h.group(1) or ""}\n{fmt_mm1_hyps(m_h.group(2))}:\n  {m_h.group(3)} =\n\'{proof_h};\n\n'
            f'pub theorem _dprojHelper (E: world){ph_bind_dummies}\n{fmt_mm1_hyps(m_ph.group(2))}:\n  {m_ph.group(3)} =\n\'{proof_proj_helper};\n\n'
            + let_mm1
            + f'pub theorem _dprojLet (E: world){m_main.group(1) or ""}\n{fmt_mm1_hyps(m_main.group(2))}:\n  {m_main.group(3)} =\n\'{proof_main};\n'
        )
        mm0_full = (
            'import "proj.mm0";\n'
            f'theorem _dP (E: world):\n  {m_P.group(1)};\n\n'
            f'theorem _dh (E: world){m_h.group(1) or ""}:\n'
            + "".join(f"  {ln}\n" for ln in h_hyps)
            + f'  {m_h.group(3)};\n\n'
            + f'theorem _dprojHelper (E: world){m_ph.group(1) or ""}:\n'
            + "".join(f"  {ln}\n" for ln in ph_hyps)
            + f'  {m_ph.group(3)};\n\n'
            + let_mm0
            + f'theorem _dprojLet (E: world){m_main.group(1) or ""}:\n'
            + "".join(f"  {ln}\n" for ln in main_hyps)
            + f'  {m_main.group(3)};\n'
        )
        f_mm1 = cdir / f"{tag}.mm1"
        f_mmb = cdir / f"{tag}.mmb"
        f_mm1.write_text(mm1_full, encoding="utf-8")
        run(mm0_rs, "compile", f_mm1, f_mmb, cwd=cdir, expect_code=0, env=env)
        # Stock mm0-c accepts relative to forged spec...
        run(mm0_c, f_mmb, stdin=join_proj_spec(mm0_full, joined_proj), expect_code=0, env=env)
        # ...and MUST refuse against independent NDJSON spec!
        run(mm0_c, f_mmb, stdin=f2_ind_joined, expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", f_mmb, f2_ndjson, expect_code=1, env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", f_mmb, f2_ndjson, expect_code=1, env=env)
        print(f"  {tag:24s} PASS  accepted on forged spec, REFUSED by independent mm0-c + --check-license (1) + --replay-claims (1)")

    # 7. Tight `--budget 10` on let+proj fixture
    print("\n=== 7. Unified ReconBudget tight `--budget 10` control ===")
    run(
        ARENA_BIN, "--verify-mmb", "--budget", "10", proj_base, p1_ndjson, work / "budget_10_out",
        expect_code=2, expect_text="derivation size budget exhausted", env=env,
    )
    print("  PASS tight --budget 10 on P1_proj_in_let_under_binder cleanly DECLINEs (2)")

    # 8. Real Arena `let` + `proj` + `opaque` suite slice
    print("\n=== 8. Real Arena `let` + `proj` + `opaque` files ===")
    real_cases = [
        ("bad/bugs/ctor-num-fields.ndjson", 1),
        ("bad/bugs/nested-rec-rule-nfields.ndjson", 1),
        ("bad/bugs/nat-log2-not-native-bad.ndjson", 2),
        ("bad/bugs/proj-of-subst-prop.ndjson", 2),
        ("bad/perf/proj-applied-struct-bad.ndjson", 2),
        ("good/bugs/nat-log2-not-native.ndjson", (0, 2)),
        ("good/perf/let-fold.ndjson", (0, 2)),
        ("good/perf/let-ladder.ndjson", (0, 2)),
        ("good/perf/shift-cascade.ndjson", (0, 2)),
        ("good/perf/magma-list-pair-n7.ndjson", (0, 2)),
    ]
    for rel, exp_rc in real_cases:
        p = by_rel[rel]
        r = run(ARENA_BIN, "--verify-mmb", proj_base, p, work / "real" / p.stem,
                expect_code=exp_rc, env=env,
                expect_text=("disagrees with recomputed Block.recInfos"
                             if rel == "bad/bugs/nested-rec-rule-nfields.ndjson" else None))
        comb = r.stdout + r.stderr
        assert "letE (combined with proj)" not in comb, f"{rel} still blocked on let+proj:\n{comb}"
        assert "unsupported declaration kind 'opaque'" not in comb, f"{rel} still blocked on opaque:\n{comb}"
        last = [ln for ln in comb.splitlines() if ln.strip()][-1]
        print(f"  REAL OK  {rel:44s} rc={r.returncode}  {last[:90]}")

    # 9. Formal `#print axioms` audit
    print("\n=== 9. Formal `#print axioms` audit ===")
    audit_src = (
        "import Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness\n"
        "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity\n"
        + "".join(f"#print axioms {t}\n" for t in AUDIT_THEOREMS)
    )
    r_ax = run(*lake_env_cmd(), "lean", "--stdin", cwd=LEAN, stdin=audit_src, expect_code=0, env=env)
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
        print(f"  AXIOMS OK  {t.split('.')[-1]:52s} {sorted(axs)}")

    print("\nALL `let` + `proj` + `opaque` + parent-death GATE CHECKS PASSED!")


if __name__ == "__main__":
    main()
