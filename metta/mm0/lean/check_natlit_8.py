#!/usr/bin/env python3
"""Package 2c Item 8 verification gate: unary `natVal` constructor translation under
checked `env.ContainsLits` (`Nat`, `Nat.zero`, `Nat.succ`), cap `B = 64`, no new LeanLogic
rules and no new MM0 axioms.

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`, `LeanLogic.module`.
  2. Both Arena `natVal` tutorials (`102_aNatLit`, `103_natLitEq`) ACCEPT end-to-end under
     BOTH `alpha_base.mmb` and `proj_base.mmb` across `arenaMM0 --verify-mmb`, independent
     `scripts/arena_statements.lean`, stock `mm0-c` (`0d414c0`), `--check-license`,
     `--replay-claims`, and deterministic `--prove-mmb` byte parity.
  3. Non-trivial literal equality via δ/ι on `Nat`'s own `Nat.rec`-defined `Nat.add`:
     `Eq Nat (Nat.add 2 3) 5 := Eq.refl Nat 5` ACCEPTS (no special-cased arithmetic);
     wrong equality `Eq Nat (Nat.add 2 3) 6` DECLINES.
  4. Mandatory controls:
       C1. `natVal` without admitted `Nat` (empty env, fake `axiom Nat : Type`, or `natVal`
           before `Nat` is declared) DECLINES (exit 2) across `alpha` and `proj`.
       C2. Unary cap `B = 64`: `natVal "64"` ACCEPTS; `natVal "65"` and `natVal "2^64"`
           DECLINE (exit 2) with `Nat literal too large for unary translation (n > 64)`;
           malformed `natVal "-1"` REJECTS (exit 1).
       C3. Forged statements with wrong literal values (`1` instead of `0` on `102_aNatLit`,
           `2` instead of `3` on `103_natLitEq`) accepted by stock `mm0-c` relative to the
           forged export, then REFUSED by stock `mm0-c` against the independent `.mm0` spec
           AND REFUSED (exit 1) by `--check-license` and `--replay-claims`.
       C4. `strVal` DECLINES (exit 2) with `unsupported expression constructor 'strVal'`.
  5. Formal `#print axioms` audit across `ArenaNDJSON`, `ArenaProjNDJSON`, and
     `NatLitSoundness`: strictly standard Lean axioms, zero `sorryAx`.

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
GSLT_MODULE = REPO / "metta/gslt/module/LeanLogic.module"

PINNED_SHAS = {
    "core.mm0": (HERE / "core.mm0", "0c27bdb3bf1aadc1c854b45f20fe7c66ef207e4728a31cfbb5bcd52e72afcfae"),
    "alpha.mm0": (HERE / "alpha.mm0", "0d9fb8d4cfe4313c6dff1675a58b40398bab14f81a6ee202bbaafd842ed2bb80"),
    "proj.mm0": (HERE / "proj.mm0", "f938accb96ee1a1d2f00795e36a0cc2d987cce5a55270243250470ad98e36b1b"),
    "LeanLogic.module": (GSLT_MODULE, "b924680cb98c07adc7118f09527a430234f2509c828c5744ff775b23eacf7158"),
}

BOUND_B = 64
GOOD_NATLIT_2 = ["102_aNatLit", "103_natLitEq"]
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
    """Ensure every checked exit code matches an explicit verdict line (never an OOM/panic crash)."""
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
):
    results = {}
    for mode, base, joined, extra_stmt in (
        ("alpha", alpha_base, joined_alpha, []),
        ("proj", proj_base, joined_proj, ["--import", "proj.mm0"]),
    ):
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

        r_lic = run(ARENA_BIN, "--check-license", mmb_path, ndjson_path,
                    cwd=LEAN, expect_code=0, expect_text="ACCEPT: LICENSE OK", env=env)
        assert_verdict_line(r_lic, f"{label}:{mode}:check-license")
        r_rep = run(ARENA_BIN, "--replay-claims", mmb_path, ndjson_path,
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


def assert_all_4_outcome(
    ndjson_path: Path,
    work: Path,
    tag: str,
    alpha_base: Path,
    proj_base: Path,
    expect_code: int,
    expect_text: str,
    env: dict,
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
        r2 = run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
            *extra_stmt, ndjson_path, work / f"{tag}_{mode}.mm0",
            cwd=LEAN, expect_code=expect_code, expect_text=expect_text, env=env,
        )
        assert_verdict_line(r2, f"{tag}:{mode}:arena_statements")


def build_nat_def_ndjson(nat_102_lines: list, lit_str: str) -> str:
    """Replace the `natVal` literal in 102_aNatLit with `lit_str`."""
    out = []
    replaced = False
    for ln in nat_102_lines:
        if '"natVal"' in ln:
            obj = json.loads(ln)
            obj["natVal"] = lit_str
            out.append(json.dumps(obj))
            replaced = True
        else:
            out.append(ln)
    assert replaced
    return "\n".join(out) + "\n"


def build_nat_add_ndjson(eq_103_lines: list, a_str: str, b_str: str, sum_str: str) -> str:
    """Construct `Eq`, `Nat`, `def Nat.add := Nat.rec ...`, and
    `theorem add_eq : Eq Nat (Nat.add a b) sum := Eq.refl Nat sum` using `natVal` literals."""
    # Prefix of 103_natLitEq through `inductive Nat` (last 13 lines are `natLitEq`).
    # Known indices in 103_natLitEq prefix:
    #   in=1 Eq, in=9 Eq.refl, in=15 Nat, in=16 Nat.zero, in=17 Nat.succ, in=19 Nat.rec
    #   il=3 succ 0 (= Type 0), ie=43 Nat, ie=46 Nat.zero, ie=49 Nat.succ
    #   ie=1 bvar 0, ie=2 bvar 1, ie=43 Nat, ie=44 (Nat -> Nat)
    prefix = list(eq_103_lines[:-13])
    # Next free indices: in=23, ie=73
    extra = [
        '{"in":23,"str":{"pre":15,"str":"add"}}',
        '{"in":24,"str":{"pre":0,"str":"a"}}',
        '{"in":25,"str":{"pre":0,"str":"b"}}',
        '{"in":26,"str":{"pre":0,"str":"ih"}}',
        '{"in":27,"str":{"pre":0,"str":"add_eq"}}',
        # ie=73: Nat -> Nat -> Nat
        '{"ie":73,"forallE":{"binderInfo":"default","body":44,"name":24,"type":43}}',
        # ie=74: Nat.rec.{1} (il=3 is Type 0 = succ 0)
        '{"ie":74,"const":{"name":19,"us":[3]}}',
        # ie=75: fun (_ : Nat) => Nat   (motive)
        '{"ie":75,"lam":{"binderInfo":"default","body":43,"name":25,"type":43}}',
        # ie=76: Nat.rec.{1} motive
        '{"ie":76,"app":{"fn":74,"arg":75}}',
        # ie=77: (Nat.rec.{1} motive) (bvar 1)   [under fun a b => ..., bvar 1 = a]
        '{"ie":77,"app":{"fn":76,"arg":2}}',
        # ie=78: Nat.succ (bvar 0)               [under fun (_ : Nat) (ih : Nat) => Nat.succ ih]
        '{"ie":78,"app":{"fn":49,"arg":1}}',
        # ie=79: fun (ih : Nat) => Nat.succ ih
        '{"ie":79,"lam":{"binderInfo":"default","body":78,"name":26,"type":43}}',
        # ie=80: fun (_ : Nat) (ih : Nat) => Nat.succ ih
        '{"ie":80,"lam":{"binderInfo":"default","body":79,"name":25,"type":43}}',
        # ie=81: Nat.rec.{1} motive a succStep
        '{"ie":81,"app":{"fn":77,"arg":80}}',
        # ie=82: Nat.rec.{1} motive a succStep b  [b = bvar 0]
        '{"ie":82,"app":{"fn":81,"arg":1}}',
        # ie=83: fun (b : Nat) => ...
        '{"ie":83,"lam":{"binderInfo":"default","body":82,"name":25,"type":43}}',
        # ie=84: fun (a : Nat) (b : Nat) => ...
        '{"ie":84,"lam":{"binderInfo":"default","body":83,"name":24,"type":43}}',
        '{"def":{"all":[23],"hints":"abbrev","levelParams":[],"name":23,"safety":"safe","type":73,"value":84}}',
        # ie=85: Nat.add
        '{"ie":85,"const":{"name":23,"us":[]}}',
        # ie=86, 87, 88: natVal a, b, sum
        json.dumps({"ie": 86, "natVal": a_str}),
        json.dumps({"ie": 87, "natVal": b_str}),
        json.dumps({"ie": 88, "natVal": sum_str}),
        # ie=89: Nat.add a, ie=90: Nat.add a b
        '{"ie":89,"app":{"fn":85,"arg":86}}',
        '{"ie":90,"app":{"fn":89,"arg":87}}',
        # ie=91: Eq.{1}, ie=92: Eq Nat, ie=93: Eq Nat (Nat.add a b), ie=94: Eq Nat (Nat.add a b) sum
        '{"ie":91,"const":{"name":1,"us":[3]}}',
        '{"ie":92,"app":{"fn":91,"arg":43}}',
        '{"ie":93,"app":{"fn":92,"arg":90}}',
        '{"ie":94,"app":{"fn":93,"arg":88}}',
        # ie=95: Eq.refl.{1}, ie=96: Eq.refl Nat, ie=97: Eq.refl Nat sum
        '{"ie":95,"const":{"name":9,"us":[3]}}',
        '{"ie":96,"app":{"fn":95,"arg":43}}',
        '{"ie":97,"app":{"fn":96,"arg":88}}',
        '{"thm":{"all":[27],"levelParams":[],"name":27,"type":94,"value":97}}',
    ]
    return "\n".join(prefix + extra) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__)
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
        work_tmp = tempfile.TemporaryDirectory(prefix="check_natlit_8_")
        args.work = Path(work_tmp.name)
    work = args.work.resolve()
    if work.exists():
        shutil.rmtree(work)
    work.mkdir(parents=True)

    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    import os
    env = os.environ.copy()
    tool_dir = str(Path(mm0_c).parent)
    if tool_dir not in env.get("PATH", "").split(":"):
        env["PATH"] = tool_dir + ":" + env.get("PATH", "")

    assert ARENA_BIN.exists(), f"Missing compiled binary {ARENA_BIN}; build arenaMM0 first"

    # 1. Pinned SHA-256 verification (ZERO new MM0 axioms / ZERO new LeanLogic rules)
    print("=== 1. Pinned SHA-256 hashes (no new MM0 axioms, no new LeanLogic rules) ===")
    for label, (path, expected) in PINNED_SHAS.items():
        actual = sha256_bytes(path.read_bytes())
        assert actual == expected, f"SHA mismatch for {label}: {actual} != {expected}"
        print(f"  PIN OK  {label:18s} {actual}")

    alpha_base = work / "alpha_base.mmb"
    proj_base = work / "proj_base.mmb"
    run(mm0_rs, "compile", HERE / "alpha.mm0", alpha_base, env=env)
    run(mm0_rs, "compile", HERE / "proj.mm0", proj_base, env=env)
    joined_alpha = run(mm0_rs, "join", HERE / "alpha.mm0", env=env).stdout
    joined_proj = run(mm0_rs, "join", HERE / "proj.mm0", env=env).stdout

    suite_root = extract_suite(args.suite.resolve(), work)
    p102 = suite_root / "good/tutorial/102_aNatLit.ndjson"
    p103 = suite_root / "good/tutorial/103_natLitEq.ndjson"
    assert p102.exists() and p103.exists()
    lines102 = p102.read_text(encoding="utf-8").splitlines()
    lines103 = p103.read_text(encoding="utf-8").splitlines()
    meta_line = lines102[0]

    # 2. Both good Arena natVal tutorials ACCEPT under BOTH alpha and proj
    print("\n=== 2. Both Arena `natVal` tutorials ACCEPT (alpha.mm0 AND proj.mm0) ===")
    good_res = {}
    for name, p in (("102_aNatLit", p102), ("103_natLitEq", p103)):
        res = verify_accept_both(name, p, work, alpha_base, proj_base,
                                 joined_alpha, joined_proj, mm0_c, env)
        good_res[name] = res
        a_sz, a_thms, a_ms = res["alpha"][2], res["alpha"][3], res["alpha"][4]
        p_sz, p_thms, p_ms = res["proj"][2], res["proj"][3], res["proj"][4]
        print(
            f"  GOOD PASS  {name:14s}  "
            f"alpha: {a_sz:6d} B ({a_thms} thms, {a_ms:5.1f} ms)  |  "
            f"proj: {p_sz:6d} B ({p_thms} thms, {p_ms:5.1f} ms)"
        )

    # 3. Non-trivial δ/ι literal equality via Nat.rec-defined Nat.add (Condition 3)
    print("\n=== 3. Literal equality via δ/ι on Nat.rec-defined Nat.add ===")
    add_ok = work / "nat_add_2_3_eq_5.ndjson"
    add_ok.write_text(build_nat_add_ndjson(lines103, "2", "3", "5"), encoding="utf-8")
    add_res = verify_accept_both("nat_add_2_3", add_ok, work, alpha_base, proj_base,
                                 joined_alpha, joined_proj, mm0_c, env)
    print(
        f"  DELTA/IOTA PASS  Nat.add 2 3 = 5  "
        f"alpha: {add_res['alpha'][2]} B ({add_res['alpha'][4]:.1f} ms)  |  "
        f"proj: {add_res['proj'][2]} B ({add_res['proj'][4]:.1f} ms)"
    )
    add_bad = work / "nat_add_2_3_eq_6.ndjson"
    add_bad.write_text(build_nat_add_ndjson(lines103, "2", "3", "6"), encoding="utf-8")
    for mode, base in (("alpha", alpha_base), ("proj", proj_base)):
        run(ARENA_BIN, "--verify-mmb", base, add_bad, work / f"add_bad_{mode}",
            cwd=LEAN, expect_code=2, expect_text="DECLINE:", env=env)
    print("  DELTA/IOTA NEG   Nat.add 2 3 = 6  cleanly DECLINES (exit 2) under alpha & proj")

    # 4. Mandatory Controls C1–C4
    print("\n=== 4. Mandatory Controls (C1–C4) ===")

    # C1a: natVal without Nat (empty env)
    c1a = work / "c1a_no_nat.ndjson"
    c1a.write_text("\n".join([
        meta_line,
        '{"in":1,"str":{"pre":0,"str":"d"}}',
        '{"ie":0,"sort":0}',
        '{"ie":1,"natVal":"0"}',
        '{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}',
    ]) + "\n", encoding="utf-8")
    assert_all_4_outcome(c1a, work, "c1a", alpha_base, proj_base, 2,
                         "Nat literal requires admitted Nat inductive", env)
    print("  C1a PASS  natVal '0' with no Nat in env DECLINES (exit 2) across alpha & proj")

    # C1b: natVal with fake `axiom Nat : Type` (no Nat.zero / Nat.succ constructors!)
    c1b = work / "c1b_fake_axiom_nat.ndjson"
    c1b.write_text("\n".join([
        meta_line,
        '{"in":1,"str":{"pre":0,"str":"Nat"}}',
        '{"il":1,"succ":0}',
        '{"ie":0,"sort":1}',
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}',
        '{"in":2,"str":{"pre":0,"str":"d"}}',
        '{"ie":1,"const":{"name":1,"us":[]}}',
        '{"ie":2,"natVal":"3"}',
        '{"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":1,"value":2}}',
    ]) + "\n", encoding="utf-8")
    assert_all_4_outcome(c1b, work, "c1b", alpha_base, proj_base, 2,
                         "Nat literal requires admitted Nat inductive", env)
    print("  C1b PASS  natVal '3' with fake `axiom Nat : Type` DECLINES (exit 2) across alpha & proj")

    # C1c: natVal declared BEFORE inductive Nat (even though genuine `inductive Nat` appears right after!)
    c1c = work / "c1c_before_nat.ndjson"
    c1c.write_text("\n".join(lines102[:-4] + lines102[-3:] + [lines102[-4]]) + "\n", encoding="utf-8")
    assert_all_4_outcome(c1c, work, "c1c", alpha_base, proj_base, 2,
                         "Nat literal requires admitted Nat inductive", env)
    print("  C1c PASS  natVal one line BEFORE genuine `inductive Nat` DECLINES (exit 2) across alpha & proj")

    # C2: Cap B = 64 boundary
    c2_at_b = work / "c2_at_64.ndjson"
    c2_at_b.write_text(build_nat_def_ndjson(lines102, str(BOUND_B)), encoding="utf-8")
    res64 = verify_accept_both("at_64", c2_at_b, work, alpha_base, proj_base,
                               joined_alpha, joined_proj, mm0_c, env)
    print(
        f"  C2a PASS  natVal '{BOUND_B}' (== B) ACCEPTS  "
        f"alpha: {res64['alpha'][2]} B ({res64['alpha'][4]:.1f} ms)  |  "
        f"proj: {res64['proj'][2]} B ({res64['proj'][4]:.1f} ms)"
    )

    expected_cap_msg = f"Nat literal too large for unary translation (n > {BOUND_B})"
    c2_over = work / "c2_over_65.ndjson"
    c2_over.write_text(build_nat_def_ndjson(lines102, str(BOUND_B + 1)), encoding="utf-8")
    assert_all_4_outcome(c2_over, work, "c2_over", alpha_base, proj_base, 2, expected_cap_msg, env)
    print(f"  C2b PASS  natVal '{BOUND_B + 1}' (> B) DECLINES (exit 2): {expected_cap_msg}")

    c2_huge = work / "c2_huge.ndjson"
    c2_huge.write_text(build_nat_def_ndjson(lines102, "18446744073709551616"), encoding="utf-8")
    assert_all_4_outcome(c2_huge, work, "c2_huge", alpha_base, proj_base, 2, expected_cap_msg, env)
    print(f"  C2c PASS  natVal '2^64' DECLINES (exit 2): {expected_cap_msg}")

    c2_bad = work / "c2_malformed.ndjson"
    c2_bad.write_text(build_nat_def_ndjson(lines102, "-1"), encoding="utf-8")
    assert_all_4_outcome(c2_bad, work, "c2_bad", alpha_base, proj_base, 1, "invalid natVal literal", env)
    print("  C2d PASS  malformed natVal '-1' REJECTS (exit 1) across alpha & proj")

    # C3: Forged statement with wrong literal value refused by independent mm0-c, --check-license, --replay-claims
    forged_102 = work / "forged_102_val1.ndjson"
    forged_102.write_text(build_nat_def_ndjson(lines102, "1"), encoding="utf-8")
    forged_102_res = verify_accept_both("forged_102", forged_102, work, alpha_base, proj_base,
                                        joined_alpha, joined_proj, mm0_c, env)
    for mode, joined in (("alpha", joined_alpha), ("proj", joined_proj)):
        forged_mmb = forged_102_res[mode][0]
        clean_ind_mm0 = good_res["102_aNatLit"][mode][1]
        # Stock mm0-c refuses forged MMB against genuine 102_aNatLit independent spec
        run(mm0_c, forged_mmb, stdin=join_spec(clean_ind_mm0.read_text(encoding="utf-8"), joined),
            expect_code="nonzero", env=env)
        # --check-license and --replay-claims refuse forged MMB against genuine 102_aNatLit.ndjson
        run(ARENA_BIN, "--check-license", forged_mmb, p102, cwd=LEAN, expect_code=1, env=env)
        run(ARENA_BIN, "--replay-claims", forged_mmb, p102, cwd=LEAN, expect_code=1, env=env)
    print("  C3a PASS  Forged 102_aNatLit (val=1 vs 0): accepted on forged spec, REFUSED by independent mm0-c, --check-license (1), --replay-claims (1)")

    # C3b: Forged 103_natLitEq proving `Eq Nat 2 (succ (succ zero))` checked against genuine `103_natLitEq.ndjson` (val=3)
    forged_103_lines = []
    for ln in lines103:
        if ln == '{"ie":75,"natVal":"3"}':
            forged_103_lines.append('{"ie":75,"natVal":"2"}')
        elif ln == '{"app":{"arg":78,"fn":49},"ie":79}':
            continue  # drop third Nat.succ
        elif ln == '{"app":{"arg":79,"fn":76},"ie":80}':
            forged_103_lines.append('{"app":{"arg":78,"fn":76},"ie":80}')
        else:
            forged_103_lines.append(ln)
    forged_103 = work / "forged_103_val2.ndjson"
    forged_103.write_text("\n".join(forged_103_lines) + "\n", encoding="utf-8")
    forged_103_res = verify_accept_both("forged_103", forged_103, work, alpha_base, proj_base,
                                        joined_alpha, joined_proj, mm0_c, env)
    for mode, joined in (("alpha", joined_alpha), ("proj", joined_proj)):
        forged_mmb = forged_103_res[mode][0]
        clean_ind_mm0 = good_res["103_natLitEq"][mode][1]
        run(mm0_c, forged_mmb, stdin=join_spec(clean_ind_mm0.read_text(encoding="utf-8"), joined),
            expect_code="nonzero", env=env)
        run(ARENA_BIN, "--check-license", forged_mmb, p103, cwd=LEAN, expect_code=1, env=env)
        run(ARENA_BIN, "--replay-claims", forged_mmb, p103, cwd=LEAN, expect_code=1, env=env)
    print("  C3b PASS  Forged 103_natLitEq (val=2 vs 3): accepted on forged spec, REFUSED by independent mm0-c, --check-license (1), --replay-claims (1)")

    # C4: strVal DECLINES (unsupported)
    c4 = work / "c4_strval.ndjson"
    c4.write_text("\n".join([
        meta_line,
        '{"in":1,"str":{"pre":0,"str":"s"}}',
        '{"ie":0,"sort":0}',
        '{"ie":1,"strVal":"hello"}',
        '{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}',
    ]) + "\n", encoding="utf-8")
    assert_all_4_outcome(c4, work, "c4", alpha_base, proj_base, 2,
                         "unsupported expression constructor 'strVal'", env)
    print("  C4  PASS  strVal 'hello' DECLINES (exit 2: unsupported expression constructor 'strVal') across alpha & proj")

    # 5. Formal `#print axioms` audit
    print("\n=== 5. Formal `#print axioms` audit ===")
    theorems = [
        "Mettapedia.Tools.Formats.Lean.ArenaNDJSON.zeta_natLitArenaExpr",
        "Mettapedia.Tools.Formats.Lean.ArenaNDJSON.natLitVExpr_injective",
        "Mettapedia.Tools.Formats.Lean.ArenaNDJSON.parseNatValDecimal_le",
        "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.natLitSpecExpr_injective",
        "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.resolveProjExprWithNat_noLit",
        "Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON.specZeta_noLetLit",
        "Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness.ofV_natLitVExpr",
        "Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness.natLitSpecExpr_defEq_lit",
        "Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness.natLitVExpr_hasType",
        "Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness.isNatInductBlock_spec",
        "Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness.exprApart_natLitVExpr_injective",
        "Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness.projExprApart_natLitSpecExpr_injective",
    ]
    audit_src = (
        "import Mettapedia.Languages.MM0.LeanLogic.NatLitSoundness\n"
        + "\n".join(f"#print axioms {t}" for t in theorems)
        + "\n"
    )
    r_ax = run(*lake_env_cmd(), "lean", "--stdin", cwd=LEAN, stdin=audit_src, expect_code=0, env=env)
    combined = r_ax.stdout + r_ax.stderr
    for t in theorems:
        m_none = re.search(rf"'{re.escape(t)}' does not depend on any axioms", combined)
        m_list = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", combined)
        assert m_none or m_list, f"Missing #print axioms output for {t}:\n{combined}"
        axs = set() if m_none else {a.strip() for a in m_list.group(1).split(",") if a.strip()}
        assert axs <= STD_AXIOMS, f"Forbidden axioms for {t}: {axs}"
        print(f"  AXIOMS OK  {t.split('.')[-1]:40s} {sorted(axs)}")

    print("\nALL ITEM 8 (`natVal`) GATE CHECKS PASSED!")


if __name__ == "__main__":
    main()
