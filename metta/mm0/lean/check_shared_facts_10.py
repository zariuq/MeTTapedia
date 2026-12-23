#!/usr/bin/env python3
"""Shared-facts local MM0 theorem (`CMD_STMT_LOCAL_THM = 0x0E`) verification gate.

Verifies:
  1. Pinned SHA-256 hashes of untouched `core.mm0`, `alpha.mm0`, `proj.mm0`,
     `LeanLogic.module`, and `013_thmProof.ndjson`.
  2. Positive end-to-end `0x0E` emission, size savings vs `--no-shared-facts`,
     telemetry (`agreed`, `extra_deriv_vars`, lemma counts, citation counts),
     deterministic byte parity, independent `scripts/arena_statements.lean`,
     stock `mm0-c`, `--proj --check-license`, and `--proj --replay-claims` on:
       - `080_nRecReduction`, `081_listRecReduction`, `082_RBTree.id_spec`,
         `086_PSigma.snd`, and `good/bugs/nat-log2-not-native.ndjson`.
     Also checks `bad/bugs/proj-of-subst-prop.ndjson` reaches its invalid
     projection and is refused there: the structure `PR14806Subst.Owner : ∀ h : P, gate h`
     reaches its sort only through the definition `gate`, so the literal reader of structure
     records gives it none and the projection declines (`projection on non-structure ...`).
  3. All 8 mandatory negative controls (N1-N8) tested across stock `mm0-c`,
     formalized `FastVerify.verifyExportFast`, `--proj --check-license`,
     and `--proj --replay-claims`:
       - N1: local theorem (`0x0E`) citing a public theorem (`0x06`)
       - N2: public theorem (`0x06`) citing an earlier public theorem (`0x06`)
       - N3: local non-theorem (`local def` `0x0D`; forged local `axiom` `0x0A`
             and local `sort` `0x0C`)
       - N4: forged unlicensed world fact (both with forged public hyp and
             against licensed-only public hyps)
       - N5: DV violation on abstract scope `G` in an open `0x0E` local lemma
       - N6: `0x0E` lemma statement altered after its proof
       - N7: `0x0E` lemma cited before it is proved
       - N8: `0x0E` lemma citation with one hypothesis missing
  4. Formal `#print axioms` audit on `Derives.replaceTheoremsWithDummies`,
     `ProofEncoding.readExport_derives_with_sorts`,
     `FastVerify.verifyExportFast_eq_verifyExport`,
     `LeanAlphaConservativity.shipped_mmb_replay_decl_trust_theorem`, and
     `ProjLetSoundness.shipped_mmb_replay_proj_let_trust_theorem`.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --work       Parent of the temporary work directory (removed afterwards); default: the
               system temporary directory.
Tools: stock `mm0-c` and `mm0-rs` (MM0 repository) on PATH.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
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

STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROJ_BASE_THMS = 109

POSITIVE_TARGETS = [
    ("080_nRecReduction", "good/tutorial/080_nRecReduction.ndjson", True),
    ("081_listRecReduction", "good/tutorial/081_listRecReduction.ndjson", True),
    ("082_RBTree.id_spec", "good/tutorial/082_RBTree.id_spec.ndjson", True),
    ("086_PSigma.snd", "good/tutorial/086_PSigma.snd.ndjson", True),
    ("nat-log2-not-native", "good/bugs/nat-log2-not-native.ndjson", False),
]


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def find_stock_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    raise SystemExit(f"Could not find {name} on PATH (stock mm0-c and mm0-rs from the MM0 repository)")


def find_suite_tarball(override: str | None) -> Path:
    if override:
        p = Path(override)
        if p.exists():
            return p
        raise SystemExit(f"Arena suite tarball not found: {p}")
    raise SystemExit("No Arena suite given; pass --suite PATH")


def lake_env_cmd() -> list[str]:
    """`GATE_LEAN_PATH`, when set, runs `lean` with that `LEAN_PATH` instead of `lake env`."""
    override = os.environ.get("GATE_LEAN_PATH")
    if override:
        return ["env", f"LEAN_PATH={override}"]
    pkgs = LEAN / "tcalc-packages.json"
    if pkgs.exists():
        return ["lake", "env", f"--packages={pkgs}"]
    return ["lake", "env"]


def run(*cmd, cwd=HERE, stdin=None, expect_code=0, expect_text=None, env=None, timeout=180):
    proc = subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd),
        input=stdin,
        text=True,
        capture_output=True,
        env=env,
        timeout=timeout,
    )
    assert_arena_verdict(cmd, proc)
    combined = proc.stdout + "\n" + proc.stderr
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


def read_mmb_cmd(buf: bytes | bytearray, pos: int) -> tuple[int, int, int]:
    b = buf[pos]
    cmd = b & 0x3F
    sz = (b >> 6) & 3
    if sz == 0:
        return cmd, 0, pos + 1
    if sz == 1:
        return cmd, buf[pos + 1], pos + 2
    if sz == 2:
        return cmd, struct.unpack_from("<H", buf, pos + 1)[0], pos + 3
    return cmd, struct.unpack_from("<I", buf, pos + 1)[0], pos + 5


def encode_mmb_cmd(cmd: int, val: int) -> bytes:
    if val == 0:
        return bytes([cmd])
    if val < 256:
        return bytes([cmd | 0x40, val])
    if val < 65536:
        return struct.pack("<BH", cmd | 0x80, val)
    return struct.pack("<BI", cmd | 0xC0, val)


def parse_mmb_header(buf: bytes | bytearray) -> dict:
    magic, ver, num_sorts, _, num_terms, num_thms, p_terms, p_thms, p_proof = struct.unpack_from(
        "<4sBBHIIIII", buf, 0
    )
    assert magic == b"MM0B", f"Bad MMB magic: {magic!r}"
    return {
        "ver": ver,
        "num_sorts": num_sorts,
        "num_terms": num_terms,
        "num_thms": num_thms,
        "p_terms": p_terms,
        "p_thms": p_thms,
        "p_proof": p_proof,
    }


def walk_mmb_stmts(buf: bytes | bytearray) -> list[dict]:
    hdr = parse_mmb_header(buf)
    pos = hdr["p_proof"]
    stmts = []
    thm_idx = 0
    while pos < len(buf):
        cmd, val, next_pos = read_mmb_cmd(buf, pos)
        if cmd == 0:
            break
        end_pos = pos + val
        info = {
            "cmd": cmd,
            "pos": pos,
            "next_pos": next_pos,
            "end_pos": end_pos,
            "len": val,
            "thm_idx": None,
        }
        if cmd in (0x02, 0x06, 0x0E):
            info["thm_idx"] = thm_idx
            thm_idx += 1
        stmts.append(info)
        pos = end_pos
    return stmts


def count_local_thms(mmb_path: Path) -> tuple[int, int]:
    data = mmb_path.read_bytes()
    stmts = walk_mmb_stmts(data)
    n_local = sum(1 for s in stmts if s["cmd"] == 0x0E)
    n_pub = sum(1 for s in stmts if s["cmd"] == 0x06)
    return n_local, n_pub


def extract_files(suite: Path, rels: list[str], dest: Path) -> dict[str, Path]:
    """The named files of the suite, from its archive or from a directory it was extracted to."""
    dest.mkdir(parents=True, exist_ok=True)
    wanted = set(rels)
    found = {}
    if suite.is_dir():
        for r in rels:
            for path in suite.rglob(Path(r).name):
                if path.as_posix().endswith("/" + r):
                    found[r] = path
                    wanted.discard(r)
        if wanted:
            raise RuntimeError(f"Missing files in Arena suite: {sorted(wanted)}")
        return found
    with tarfile.open(suite) as tf:
        for m in tf.getmembers():
            for r in list(wanted):
                if m.name == r or m.name.endswith("/" + r):
                    out = dest / r
                    out.parent.mkdir(parents=True, exist_ok=True)
                    out.write_bytes(tf.extractfile(m).read())
                    found[r] = out
                    wanted.discard(r)
                    break
    if wanted:
        raise RuntimeError(f"Missing files in Arena tarball: {sorted(wanted)}")
    return found


def write_two_def_fixture(dst: Path):
    """Minimal 2-definition NDJSON fixture (`f1`, `f2` both `fun p : Prop => p`) for N1-N4."""
    lines = [
        json.dumps({
            "meta": {
                "format": {"version": "3.1.0"},
                "exporter": {"name": "lean4export", "version": "3.1.0"},
                "lean": {"version": "4.36.0", "githash": "0" * 40},
            }
        }),
        json.dumps({"in": 1, "str": {"pre": 0, "str": "p"}}),
        json.dumps({"in": 2, "str": {"pre": 0, "str": "f1"}}),
        json.dumps({"in": 3, "str": {"pre": 0, "str": "f2"}}),
        json.dumps({"ie": 0, "sort": 0}),
        json.dumps({"ie": 1, "bvar": 0}),
        json.dumps({"ie": 2, "forallE": {"name": 1, "type": 0, "body": 0, "binderInfo": "default"}}),
        json.dumps({"ie": 3, "lam": {"name": 1, "type": 0, "body": 1, "binderInfo": "default"}}),
        json.dumps({"def": {"name": 2, "all": [2], "levelParams": [], "type": 2, "value": 3, "hints": "abbrev", "safety": "safe"}}),
        json.dumps({"def": {"name": 3, "all": [3], "levelParams": [], "type": 2, "value": 3, "hints": "abbrev", "safety": "safe"}}),
    ]
    dst.write_text("\n".join(lines) + "\n")


def write_one_hyp_fixture(dst: Path):
    """Minimal axiom+def fixture (`axiom A : Prop`, `def f1 : Prop := A`, `def f2 : Prop := A`) for N8."""
    lines = [
        json.dumps({
            "meta": {
                "format": {"version": "3.1.0"},
                "exporter": {"name": "lean4export", "version": "3.1.0"},
                "lean": {"version": "4.36.0", "githash": "0" * 40},
            }
        }),
        json.dumps({"in": 1, "str": {"pre": 0, "str": "A"}}),
        json.dumps({"in": 2, "str": {"pre": 0, "str": "f1"}}),
        json.dumps({"in": 3, "str": {"pre": 0, "str": "f2"}}),
        json.dumps({"ie": 0, "sort": 0}),
        json.dumps({"ie": 1, "const": {"name": 1, "us": []}}),
        json.dumps({"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}}),
        json.dumps({"def": {"name": 2, "all": [2], "levelParams": [], "type": 0, "value": 1, "hints": "abbrev", "safety": "safe"}}),
        json.dumps({"def": {"name": 3, "all": [3], "levelParams": [], "type": 0, "value": 1, "hints": "abbrev", "safety": "safe"}}),
    ]
    dst.write_text("\n".join(lines) + "\n")


def enc_bits(n: int) -> str:
    s = "endBits"
    bits = []
    while n > 0:
        bits.append(n & 1)
        n >>= 1
    for b in reversed(bits):
        s = f"({'bitOne' if b else 'bitZero'} {s})"
    return s


def enc_name_str(part: str) -> str:
    val = 1
    for b in part.encode("utf-8"):
        val = (val << 8) | b
    return f"(strName anon {enc_bits(val)})"


def join_spec(spec_text: str, joined_base: str) -> str:
    lines = spec_text.splitlines(keepends=True)
    idx = next((i for i, ln in enumerate(lines) if ln.startswith("import ")), None)
    assert idx is not None, f"Missing import line in spec header: {lines[:4]}"
    return joined_base + "\n" + "".join(lines[idx + 1:])


def compile_mm1_with_proj(mm0_rs: str, work_sub: Path, mm1_body: str, out_mmb: Path, env: dict):
    work_sub.mkdir(parents=True, exist_ok=True)
    for fn in ("core.mm0", "alpha.mm0", "proj.mm0"):
        shutil.copy2(HERE / fn, work_sub / fn)
    mm1_path = work_sub / "case.mm1"
    mm1_path.write_text(mm1_body)
    run(mm0_rs, "compile", str(mm1_path), str(out_mmb), cwd=work_sub, expect_code=0, env=env)


def run_fastverify_batch(cases: list[tuple[str, Path, Path, bool]], work: Path, env: dict) -> dict[str, bool]:
    """Run formalized `FastVerify.verifyExportFast` in one Lean invocation across all controls.
    Each case is `(label, mmb_path, ndjson_path, expect_ok)`.
    """
    case_lines = []
    for label, mmb_p, nd_p, _ in cases:
        case_lines.append(
            f'  checkCase {json.dumps(label)} {json.dumps(str(mmb_p))} {json.dumps(str(nd_p))}'
        )
    lean_src = f"""import Mettapedia.Languages.MM0.Formats.MMB.FastVerify
import Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
import Mettapedia.Languages.MM0.LeanLogic.ProjStatement
import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
import Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON

open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON

def checkCase (label mmbPath ndPath : String) : IO Unit := do
  let mmbBytes ← IO.FS.readBinFile mmbPath
  let ndBytes ← IO.FS.readBinFile ndPath
  let ok : Bool := Id.run do
    let some (tables, stmts) := Decode.file mmbBytes | return false
    let .ok pexp := decodeProjBytes ndBytes | return false
    let .ok blocks := admitProjInductBlocks pexp.decls | return false
    let vOf := blockMapOfList blocks
    let .ok declStmts := buildProjDeclStatementsWithBlocks vOf pexp.decls | return false
    -- Extract axiom formation levels for any axiom declarations from public theorems
    let mut rulesArr : Array Mettapedia.Languages.MM0.Kernel.TheoremDecl := #[]
    for e in tables.thms do
      match Statements.theoremDecl tables.terms e with
      | some td => rulesArr := rulesArr.push td
      | none => return false
    let mut pubDecls : Array Mettapedia.Languages.MM0.Kernel.TheoremDecl := #[]
    let mut r := 0
    for st in stmts do
      if st.isLocal then
        if st.statement.kind == .theoremDecl then r := r + 1
      else
        match st.statement.kind with
        | .axiomDecl => r := r + 1
        | .theoremDecl =>
            if let some td := rulesArr[r]? then pubDecls := pubDecls.push td
            r := r + 1
        | _ => pure ()
    -- Build expected public declarations matching `replayProjClaims`
    let mut expected : Array Mettapedia.Languages.MM0.Kernel.TheoremDecl := #[]
    let mut pIdx := 0
    for ds in declStmts do
      match ds.claim with
      | .inductBlock _ _ | .quotBlock _ => pure ()
      | .value concl =>
          for lc in ds.letClaims do
            expected := expected.push ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩
            pIdx := pIdx + 1
          if let some fc := ds.formation? then
            expected := expected.push ⟨pubCtx fc.bound, fc.facts, fc.conclusion⟩
            pIdx := pIdx + 1
          expected := expected.push ⟨pubCtx ds.bound, ds.facts, concl⟩
          pIdx := pIdx + 1
      | .axiomSort a =>
          for lc in ds.letClaims do
            expected := expected.push ⟨pubCtx lc.bound, lc.facts, lc.conclusion⟩
            pIdx := pIdx + 1
          let some td := pubDecls[pIdx]? | return false
          let some lvl := matchProjAxiomFormation? a td.conclusion | return false
          let some concl := projAxiomFormation? a lvl | return false
          expected := expected.push ⟨pubCtx ds.bound, ds.facts, concl⟩
          pIdx := pIdx + 1
    FastVerify.verifyExportFast leanProjTheory projRuleNames.size tables stmts expected.toList
  IO.println s!"FV\\t{{label}}\\t{{ok}}"

#eval show IO Unit from do
{chr(10).join(case_lines)}
"""
    script = work / "fastverify_batch.lean"
    script.write_text(lean_src)
    proc = run(*lake_env_cmd(), "lean", str(script), cwd=LEAN, expect_code=0, env=env)
    results = {}
    for ln in proc.stdout.splitlines():
        if ln.startswith("FV\t"):
            _, lbl, val = ln.split("\t")
            results[lbl] = (val.strip() == "true")
    for label, _, _, _ in cases:
        assert label in results, f"Missing FastVerify result for {label}:\n{proc.stdout}\n{proc.stderr}"
    return results


def mutate_n5_dv_on_g(src_mmb: Path, dst_mmb: Path):
    """Clear dependency mask of abstract scope `G` in the first open `0x0E` local theorem."""
    data = bytearray(src_mmb.read_bytes())
    hdr = parse_mmb_header(data)
    stmts = walk_mmb_stmts(data)
    for s in stmts:
        if s["cmd"] != 0x0E:
            continue
        tidx = s["thm_idx"]
        nargs, _, p_u = struct.unpack_from("<HHI", data, hdr["p_thms"] + tidx * 8)
        for j in range(nargs):
            off = p_u + j * 8
            val = struct.unpack_from("<Q", data, off)[0]
            deps = val & ((1 << 55) - 1)
            is_bound = (val >> 63) & 1
            if is_bound == 0 and deps != 0:
                # Clear all dependency bits on `G` (scope free variable)
                new_val = val & ~((1 << 55) - 1)
                struct.pack_into("<Q", data, off, new_val)
                dst_mmb.write_bytes(bytes(data))
                return tidx, j, bin(deps).count("1")
    raise RuntimeError("No open 0x0E local theorem with non-zero G dependency mask found")


def mutate_n6_alter_lemma_stmt(src_mmb: Path, dst_mmb: Path):
    """Flip one `bitZero` (3) <-> `bitOne` (4) `UTerm` in the first `0x0E` local theorem's unify stream."""
    data = bytearray(src_mmb.read_bytes())
    hdr = parse_mmb_header(data)
    stmts = walk_mmb_stmts(data)
    for s in stmts:
        if s["cmd"] != 0x0E:
            continue
        tidx = s["thm_idx"]
        nargs, _, p_u = struct.unpack_from("<HHI", data, hdr["p_thms"] + tidx * 8)
        p = p_u + nargs * 8
        while p < len(data):
            c, v, p2 = read_mmb_cmd(data, p)
            if c == 0:
                break
            # CMD_UNIFY_TERM = 0x30, CMD_UNIFY_TERM_SAVE = 0x31; term 3 = bitZero, term 4 = bitOne
            if c in (0x30, 0x31) and v in (3, 4):
                new_v = 4 if v == 3 else 3
                repl = encode_mmb_cmd(c, new_v)
                assert len(repl) == p2 - p
                data[p:p2] = repl
                dst_mmb.write_bytes(bytes(data))
                return tidx, v, new_v
            p = p2
    raise RuntimeError("Could not locate bitZero/bitOne UTerm in any 0x0E local theorem")


def mutate_n7_cite_before_proved(src_mmb: Path, dst_mmb: Path):
    """Rewrite a `Thm`/`ThmSave` opcode in the first `0x0E` local theorem (slot k) to cite slot k+1."""
    data = bytearray(src_mmb.read_bytes())
    stmts = walk_mmb_stmts(data)
    locals_ = [s for s in stmts if s["cmd"] == 0x0E]
    assert len(locals_) >= 2, "Need at least 2 local theorems for N7"
    target = locals_[0]
    later_idx = locals_[1]["thm_idx"]
    p = target["next_pos"]
    while p < target["end_pos"]:
        c, v, p2 = read_mmb_cmd(data, p)
        if c == 0:
            break
        if c in (0x14, 0x15):  # ProofCmd.thm / ProofCmd.thmSave
            old_len = p2 - p
            repl = encode_mmb_cmd(c, later_idx)
            if len(repl) == old_len:
                data[p:p2] = repl
                dst_mmb.write_bytes(bytes(data))
                return target["thm_idx"], v, later_idx
            else:
                # Rebuild packet with adjusted length
                body = bytes(data[target["next_pos"]:p]) + repl + bytes(data[p2:target["end_pos"]])
                # Determine new statement header size (keep fixed 4-byte len with 0xC0)
                new_pkt = struct.pack("<BI", target["cmd"] | 0xC0, 5 + len(body)) + body
                new_data = bytes(data[:target["pos"]]) + new_pkt + bytes(data[target["end_pos"]:])
                dst_mmb.write_bytes(new_data)
                return target["thm_idx"], v, later_idx
        p = p2
    raise RuntimeError("Could not find Thm opcode inside first 0x0E local theorem")


def mutate_n8_missing_hyp(src_mmb: Path, dst_mmb: Path, target_local_idx: int):
    """Drop the hypothesis `Ref` immediately before citing `target_local_idx` in a public theorem."""
    data = src_mmb.read_bytes()
    stmts = walk_mmb_stmts(data)
    for s in stmts:
        if s["cmd"] != 0x06:
            continue
        p = s["next_pos"]
        cmds = []
        while p < s["end_pos"]:
            c, v, p2 = read_mmb_cmd(data, p)
            cmds.append((c, v, p, p2))
            p = p2
            if c == 0:
                break
        for idx, (c, v, p1, p2) in enumerate(cmds):
            if c in (0x14, 0x15) and v == target_local_idx:
                # Drop the earliest Ref command before this Thm (the hypothesis proof on the stack)
                drop_pos = None
                for j in range(idx - 1, -1, -1):
                    if cmds[j][0] == 0x12:  # ProofCmd.ref
                        drop_pos = j
                        break
                assert drop_pos is not None, "Could not find Ref before local theorem citation"
                _, _, dp1, dp2 = cmds[drop_pos]
                body = data[s["next_pos"]:dp1] + data[dp2:s["end_pos"]]
                new_pkt = struct.pack("<BI", s["cmd"] | 0xC0, 5 + len(body)) + body
                new_data = data[:s["pos"]] + new_pkt + data[s["end_pos"]:]
                dst_mmb.write_bytes(new_data)
                return s["thm_idx"], target_local_idx
    raise RuntimeError(f"Could not find public theorem citing local theorem {target_local_idx}")


def mutate_n3_forged_local_kind(src_mmb: Path, dst_mmb: Path, new_cmd: int):
    """Patch the first `0x0E` packet opcode byte to a forbidden local kind (`0x0A` axiom / `0x0C` sort)."""
    data = bytearray(src_mmb.read_bytes())
    stmts = walk_mmb_stmts(data)
    first_loc = next(s for s in stmts if s["cmd"] == 0x0E)
    size_bits = data[first_loc["pos"]] & 0xC0
    data[first_loc["pos"]] = size_bits | new_cmd
    dst_mmb.write_bytes(bytes(data))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--suite", required=True, help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to")
    ap.add_argument("--work", type=Path, default=None,
                    help="parent of the gate's temporary work directory (default: the system temporary directory)")
    args = ap.parse_args()

    mm0_rs = find_stock_tool("mm0-rs")
    mm0_c = find_stock_tool("mm0-c")
    suite = find_suite_tarball(args.suite)
    env = dict(os.environ)
    tool_dir = str(Path(mm0_c).parent)
    env["PATH"] = tool_dir + ":" + env.get("PATH", "")

    assert ARENA_BIN.exists(), f"Missing compiled arenaMM0 binary: {ARENA_BIN}"

    print("=== 1. Pinned SHA-256 verification ===")
    for label, (path, expected_sha) in PINNED_SHAS.items():
        actual = sha256_bytes(path.read_bytes())
        assert actual == expected_sha, f"SHA mismatch for {label}: got {actual}, expected {expected_sha}"
        print(f"  PASS {label:18s} {actual}")

    if args.work is not None:
        args.work.mkdir(parents=True, exist_ok=True)
        td_ctx = tempfile.TemporaryDirectory(prefix="shared_facts_gate_", dir=str(args.work))
    else:
        td_ctx = tempfile.TemporaryDirectory(prefix="shared_facts_gate_")
    with td_ctx as td:
        work = Path(td)
        needed = [rel for _, rel, _ in POSITIVE_TARGETS] + [
            "good/tutorial/013_thmProof.ndjson",
            "bad/bugs/proj-of-subst-prop.ndjson",
        ]
        files = extract_files(suite, needed, work / "suite")
        sha_013 = sha256_bytes(files["good/tutorial/013_thmProof.ndjson"].read_bytes())
        assert sha_013 == PINNED_013_SHA, f"013_thmProof SHA mismatch: {sha_013}"
        print(f"  PASS {'013_thmProof':18s} {sha_013}")

        # Compile untouched proj_base.mmb + joined proj.mm0
        base_dir = work / "base"
        base_dir.mkdir()
        for fn in ("core.mm0", "alpha.mm0", "proj.mm0"):
            shutil.copy2(HERE / fn, base_dir / fn)
        proj_mmb = base_dir / "proj_base.mmb"
        joined_proj = base_dir / "proj_joined.mm0"
        run(mm0_rs, "compile", str(base_dir / "proj.mm0"), str(proj_mmb), cwd=base_dir, env=env)
        p_join = run(mm0_rs, "join", str(base_dir / "proj.mm0"), cwd=base_dir, env=env)
        joined_proj.write_text(p_join.stdout)

        print("\n=== 2. End-to-end 0x0E positive targets, savings, determinism & cross-verification ===")
        mmb_080: Path | None = None
        spec_080: Path | None = None
        for name, rel, force_proj in POSITIVE_TARGETS:
            nd = files[rel]
            p_flags = ["--proj"] if force_proj else []
            # Shared run
            wd_sh = work / f"pos_{name}_sh"
            t0 = time.monotonic()
            r_sh = run(
                ARENA_BIN, *p_flags, "--verify-mmb", proj_mmb, nd, wd_sh,
                cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env, timeout=180,
            )
            dt_sh = time.monotonic() - t0
            out_mmb = wd_sh / "out.mmb"
            sh_bytes = out_mmb.stat().st_size
            n_loc, n_pub = count_local_thms(out_mmb)
            assert n_loc > 0, f"Expected >0 local (0x0E) theorems in {name}, got 0"
            m_sf = re.search(
                r"SHARED_FACTS\tcanonical=(\d+)\tlemmas=(\d+)\tskipped=(\d+)\tlocal_cmds=(\d+)\t"
                r"local_apps=(\d+)\ttotal_cites=(\d+)\tcited_lemmas=(\d+)\tmax_cites=(\d+)\t"
                r"agreed=(\d+)\textra_deriv_vars=(\d+)",
                r_sh.stdout,
            )
            assert m_sf, f"Missing SHARED_FACTS telemetry line on {name}:\n{r_sh.stdout}"
            lemmas, total_cites, cited_lemmas, max_cites, agreed, extra_dv = (
                int(m_sf.group(2)), int(m_sf.group(6)), int(m_sf.group(7)),
                int(m_sf.group(8)), int(m_sf.group(9)), int(m_sf.group(10)),
            )
            assert lemmas == n_loc, f"Telemetry lemmas={lemmas} != MMB 0x0E count={n_loc}"
            assert agreed > 0, f"Expected agreed > 0 on {name}"

            # Independent statement generator + stock mm0-c + --check-license + --replay-claims
            raw_spec = work / f"raw_indep_{name}.mm0"
            run(
                *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
                "--proj", "--mmb", str(out_mmb), str(nd), str(raw_spec),
                cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env,
            )
            indep_spec = work / f"indep_{name}.mm0"
            indep_spec.write_text(join_spec(raw_spec.read_text(), joined_proj.read_text()))
            run(mm0_c, str(out_mmb), stdin=indep_spec.read_text(), expect_code=0, env=env)
            run(ARENA_BIN, "--proj", "--check-license", out_mmb, nd, cwd=LEAN, expect_code=0, env=env)
            run(ARENA_BIN, "--proj", "--replay-claims", out_mmb, nd, cwd=LEAN, expect_code=0, env=env)

            # Determinism check on 080 and 086
            if name in ("080_nRecReduction", "086_PSigma.snd"):
                det_mmb = work / f"det_{name}.mmb"
                run(
                    ARENA_BIN, *p_flags, "--prove-mmb", proj_mmb, nd, det_mmb,
                    cwd=LEAN, expect_code=0, expect_text="EMITTED:", env=env,
                )
                assert det_mmb.read_bytes() == out_mmb.read_bytes(), f"Non-deterministic MMB bytes on {name}"

            # Baseline comparison (--no-shared-facts) for 080, 081, 086
            base_note = ""
            if name in ("080_nRecReduction", "081_listRecReduction", "086_PSigma.snd"):
                wd_no = work / f"pos_{name}_no"
                t1 = time.monotonic()
                run(
                    ARENA_BIN, *p_flags, "--verify-mmb", "--no-shared-facts", proj_mmb, nd, wd_no,
                    cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env, timeout=180,
                )
                dt_no = time.monotonic() - t1
                no_bytes = (wd_no / "out.mmb").stat().st_size
                no_loc, _ = count_local_thms(wd_no / "out.mmb")
                assert no_loc == 0, f"--no-shared-facts emitted {no_loc} local theorems on {name}"
                if name in ("080_nRecReduction", "081_listRecReduction"):
                    assert sh_bytes < no_bytes, f"Expected {name} shared ({sh_bytes}) < baseline ({no_bytes})"
                base_note = f" vs base={no_bytes:,} B ({dt_no:.2f}s)"

            if name == "080_nRecReduction":
                mmb_080 = out_mmb
                spec_080 = indep_spec

            print(
                f"  PASS {name:22s} {sh_bytes:>10,} B ({dt_sh:5.2f}s){base_note} | "
                f"0x0E={n_loc} pub={n_pub} cites={total_cites} (cited={cited_lemmas}, max={max_cites}) "
                f"agreed={agreed} extra_dv={extra_dv}"
            )

        # Projection bug control: proj-of-subst-prop must reach its projection and be refused there.
        # `Owner`'s declared type ends in `gate h`, a definition unfolding to a sort: no literal
        # structure record is read from it, so its projection declines.
        t0 = time.monotonic()
        run(
            ARENA_BIN, "--verify-mmb", proj_mmb, files["bad/bugs/proj-of-subst-prop.ndjson"],
            work / "posp_out", cwd=LEAN, expect_code=2,
            expect_text="projection on non-structure or undeclared inductive 'PR14806Subst.Owner'",
            env=env, timeout=60,
        )
        print(f"  PASS {'proj-of-subst-prop':22s} DECLINE (2) at the projection of a def-headed former ({time.monotonic() - t0:.2f}s)")

        print("\n=== 3. All 8 mandatory negative controls (N1-N8) ===")
        assert mmb_080 is not None and spec_080 is not None
        fix2_nd = work / "fix2.ndjson"
        write_two_def_fixture(fix2_nd)
        fix2_raw_mm0 = work / "fix2_raw.mm0"
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
            "--proj", str(fix2_nd), str(fix2_raw_mm0),
            cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env,
        )
        fix2_spec_text = join_spec(fix2_raw_mm0.read_text(), joined_proj.read_text())

        fix1h_nd = work / "fix1h.ndjson"
        write_one_hyp_fixture(fix1h_nd)
        # Independently check the positive 2-def fixture works via mm0-rs first
        lam_stmt = "$ eq E zero empty (lam x0 (univ base) x0) (lam x0 (univ base) x0) (pi x0 (univ base) (univ base)) $"
        lam_proof = "'(lamEq (sortEq (levelZero)) (var (here)))"

        # N1: local theorem (0x0E) citing a public theorem (0x06)
        n1_mmb = work / "n1_local_cites_pub.mmb"
        compile_mm1_with_proj(
            mm0_rs, work / "build_n1",
            'import "proj.mm0";\n'
            f'pub theorem f1 (E: world) {{x0: expr}}: {lam_stmt} = {lam_proof};\n'
            f'theorem loc_bad (E: world) {{x0: expr}}: {lam_stmt} = \'(f1);\n'
            f'pub theorem f2 (E: world) {{x0: expr}}: {lam_stmt} = \'(loc_bad);\n',
            n1_mmb, env,
        )
        assert count_local_thms(n1_mmb) == (1, 2), f"N1 packet counts mismatch: {count_local_thms(n1_mmb)}"
        run(mm0_c, str(n1_mmb), stdin=fix2_spec_text, expect_code=0, env=env)
        run(ARENA_BIN, "--proj", "--check-license", n1_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n1_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # N2: public theorem (0x06) citing an earlier public theorem (0x06)
        n2_mmb = work / "n2_pub_cites_pub.mmb"
        compile_mm1_with_proj(
            mm0_rs, work / "build_n2",
            'import "proj.mm0";\n'
            f'pub theorem f1 (E: world) {{x0: expr}}: {lam_stmt} = {lam_proof};\n'
            f'pub theorem f2 (E: world) {{x0: expr}}: {lam_stmt} = \'(f1);\n',
            n2_mmb, env,
        )
        assert count_local_thms(n2_mmb) == (0, 2), f"N2 packet counts mismatch: {count_local_thms(n2_mmb)}"
        run(mm0_c, str(n2_mmb), stdin=fix2_spec_text, expect_code=0, env=env)
        run(ARENA_BIN, "--proj", "--check-license", n2_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n2_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # N3a: local def (0x0D) compiled by stock mm0-rs; N3b/N3c: forged local axiom (0x0A) / local sort (0x0C)
        n3a_mmb = work / "n3a_local_def.mmb"
        compile_mm1_with_proj(
            mm0_rs, work / "build_n3a",
            'import "proj.mm0";\n'
            'local def badLocalDef : expr = $ univ base $;\n'
            f'pub theorem f1 (E: world) {{x0: expr}}: {lam_stmt} = {lam_proof};\n'
            f'pub theorem f2 (E: world) {{x0: expr}}: {lam_stmt} = {lam_proof};\n',
            n3a_mmb, env,
        )
        assert any(s["cmd"] == 0x0D for s in walk_mmb_stmts(n3a_mmb.read_bytes())), "N3a missing 0x0D local def"
        run(mm0_c, str(n3a_mmb), stdin=fix2_spec_text, expect_code=0, env=env)
        run(ARENA_BIN, "--proj", "--check-license", n3a_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n3a_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        n3b_mmb = work / "n3b_local_axiom.mmb"
        mutate_n3_forged_local_kind(mmb_080, n3b_mmb, 0x0A)
        run(mm0_c, str(n3b_mmb), stdin=spec_080.read_text(), expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", n3b_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n3b_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        n3c_mmb = work / "n3c_local_sort.mmb"
        mutate_n3_forged_local_kind(mmb_080, n3c_mmb, 0x0C)
        run(mm0_c, str(n3c_mmb), stdin=spec_080.read_text(), expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", n3c_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n3c_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # N4: forged unlicensed world fact in local theorem + public theorem
        fake_has = f"$ has E {enc_name_str('FakeUnlicensed')} zero (univ base) $"
        n4a_mmb = work / "n4a_forged_world_fact.mmb"
        compile_mm1_with_proj(
            mm0_rs, work / "build_n4a",
            'import "proj.mm0";\n'
            f'theorem loc_forged (E: world) {{x0: expr}} (hf: {fake_has}): {lam_stmt} = {lam_proof};\n'
            f'pub theorem f1 (E: world) {{x0: expr}} (hf: {fake_has}): {lam_stmt} = \'(loc_forged hf);\n'
            f'pub theorem f2 (E: world) {{x0: expr}}: {lam_stmt} = {lam_proof};\n',
            n4a_mmb, env,
        )
        assert count_local_thms(n4a_mmb) == (1, 2), f"N4a packet counts mismatch: {count_local_thms(n4a_mmb)}"
        forged_spec = (
            joined_proj.read_text() + "\n"
            f"theorem f1 (E: world) {{x0: expr}}:\n  {fake_has} >\n  {lam_stmt};\n"
            f"theorem f2 (E: world) {{x0: expr}}:\n  {lam_stmt};\n"
        )
        # Stock mm0-c accepts ONLY against forged spec, REFUSES against independent spec
        run(mm0_c, str(n4a_mmb), stdin=forged_spec, expect_code=0, env=env)
        run(mm0_c, str(n4a_mmb), stdin=fix2_spec_text, expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", n4a_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n4a_mmb, fix2_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # N5: DV violation on abstract scope G in an open 0x0E local lemma of 080_nRecReduction
        n5_mmb = work / "n5_dv_on_g.mmb"
        n5_tidx, n5_arg, n5_deps = mutate_n5_dv_on_g(mmb_080, n5_mmb)
        run(mm0_c, str(n5_mmb), stdin=spec_080.read_text(), expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", n5_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n5_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # N6: 0x0E lemma statement altered after its proof
        n6_mmb = work / "n6_altered_lemma_stmt.mmb"
        n6_tidx, n6_old, n6_new = mutate_n6_alter_lemma_stmt(mmb_080, n6_mmb)
        run(mm0_c, str(n6_mmb), stdin=spec_080.read_text(), expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", n6_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n6_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # N7: 0x0E lemma cited before it is proved
        n7_mmb = work / "n7_cite_before_proved.mmb"
        n7_tidx, n7_old, n7_later = mutate_n7_cite_before_proved(mmb_080, n7_mmb)
        run(mm0_c, str(n7_mmb), stdin=spec_080.read_text(), expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", n7_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n7_mmb, files["good/tutorial/080_nRecReduction.ndjson"], cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # N8: 0x0E lemma citation with one hypothesis missing
        a_name = enc_name_str("A")
        a_has = f"$ has E {a_name} zero (univ base) $"
        a_eq = f"$ eq E zero empty (constant {a_name} nil) (constant {a_name} nil) (univ base) $"
        a_form = "$ eq E zero empty (univ base) (univ base) (univ (succ base)) $"
        n8_ok_mmb = work / "n8_ok.mmb"
        compile_mm1_with_proj(
            mm0_rs, work / "build_n8",
            'import "proj.mm0";\n'
            f'theorem loc_A (E: world) (hA: {a_has}): {a_eq} = \'(constEq hA (levelsNil) (instSort (instBase)));\n'
            f'pub theorem A (E: world): {a_form} = \'(sortEq (levelZero));\n'
            f'pub theorem f1 (E: world) (hA: {a_has}): {a_eq} = \'(loc_A hA);\n'
            f'pub theorem f2 (E: world) (hA: {a_has}): {a_eq} = \'(loc_A hA);\n',
            n8_ok_mmb, env,
        )
        assert count_local_thms(n8_ok_mmb) == (1, 3), f"N8 base packet counts mismatch: {count_local_thms(n8_ok_mmb)}"
        # Positive sanity check on N8 base binary before mutation
        n8_raw_mm0 = work / "n8_raw.mm0"
        run(
            *lake_env_cmd(), "lean", "--run", "scripts/arena_statements.lean",
            "--proj", "--mmb", str(n8_ok_mmb), str(fix1h_nd), str(n8_raw_mm0),
            cwd=LEAN, expect_code=0, expect_text="ACCEPT:", env=env,
        )
        fix1h_spec_text = join_spec(n8_raw_mm0.read_text(), joined_proj.read_text())
        run(mm0_c, str(n8_ok_mmb), stdin=fix1h_spec_text, expect_code=0, env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n8_ok_mmb, fix1h_nd, cwd=LEAN, expect_code=0, env=env)

        n8_bad_mmb = work / "n8_missing_hyp.mmb"
        n8_pub, n8_loc = mutate_n8_missing_hyp(n8_ok_mmb, n8_bad_mmb, PROJ_BASE_THMS)
        run(mm0_c, str(n8_bad_mmb), stdin=fix1h_spec_text, expect_code="nonzero", env=env)
        run(ARENA_BIN, "--proj", "--check-license", n8_bad_mmb, fix1h_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)
        run(ARENA_BIN, "--proj", "--replay-claims", n8_bad_mmb, fix1h_nd, cwd=LEAN, expect_code=1, expect_text="REJECT:", env=env)

        # Formalized `FastVerify.verifyExportFast` check across ALL positive + N1-N8 binaries in one Lean run
        fv_cases = [
            ("POS_080", mmb_080, files["good/tutorial/080_nRecReduction.ndjson"], True),
            ("POS_N8_OK", n8_ok_mmb, fix1h_nd, True),
            ("N1_local_cites_pub", n1_mmb, fix2_nd, False),
            ("N2_pub_cites_pub", n2_mmb, fix2_nd, False),
            ("N3a_local_def", n3a_mmb, fix2_nd, False),
            ("N3b_local_axiom", n3b_mmb, files["good/tutorial/080_nRecReduction.ndjson"], False),
            ("N3c_local_sort", n3c_mmb, files["good/tutorial/080_nRecReduction.ndjson"], False),
            ("N4a_forged_world", n4a_mmb, fix2_nd, False),
            ("N5_dv_on_G", n5_mmb, files["good/tutorial/080_nRecReduction.ndjson"], False),
            ("N6_altered_stmt", n6_mmb, files["good/tutorial/080_nRecReduction.ndjson"], False),
            ("N7_cite_before_proved", n7_mmb, files["good/tutorial/080_nRecReduction.ndjson"], False),
            ("N8_missing_hyp", n8_bad_mmb, fix1h_nd, False),
        ]
        fv_res = run_fastverify_batch(fv_cases, work, env)
        for lbl, _, _, want in fv_cases:
            got = fv_res[lbl]
            assert got == want, f"FastVerify mismatch on {lbl}: got {got}, expected {want}"

        print("  PASS N1  local citing public:           mm0-c=0, FastVerify=false, check-license=1, replay-claims=1")
        print("  PASS N2  public citing earlier public:  mm0-c=0, FastVerify=false, check-license=1, replay-claims=1")
        print("  PASS N3a local def (0x0D):              mm0-c=0, FastVerify=false, check-license=1, replay-claims=1")
        print("  PASS N3b/c local axiom/sort (0x0A/0C):  mm0-c!=0, FastVerify=false, check-license=1, replay-claims=1")
        print("  PASS N4  forged unlicensed world fact:  mm0-c(indep)!=0, FastVerify=false, check-license=1, replay-claims=1")
        print(f"  PASS N5  DV violation on G (thm #{n5_tidx}, arg {n5_arg}, cleared {n5_deps} deps): all 4 refused")
        print(f"  PASS N6  lemma stmt altered (thm #{n6_tidx}, term {n6_old}->{n6_new}): all 4 refused")
        print(f"  PASS N7  cited before proved (thm #{n7_tidx}, {n7_old}->{n7_later}): all 4 refused")
        print(f"  PASS N8  missing hyp on cite (pub #{n8_pub} -> local #{n8_loc}): all 4 refused")

        print("\n=== 4. Formal #print axioms audit ===")
        audit_code = "\n".join([
            "import Mettapedia.Languages.MM0.Kernel.DerivedTheoremExtension",
            "import Mettapedia.Languages.MM0.Formats.MMB.ProofEncodingCorrectness",
            "import Mettapedia.Languages.MM0.Formats.MMB.FastVerify",
            "import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity",
            "import Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness",
            "#print axioms Mettapedia.Languages.MM0.Kernel.Derives.replaceTheoremsWithDummies",
            "#print axioms Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding.readExport_derives_with_sorts",
            "#print axioms Mettapedia.Languages.MM0.Formats.MMB.FastVerify.verifyExportFast_eq_verifyExport",
            "#print axioms Mettapedia.Languages.MM0.LeanLogic.LeanAlphaConservativity.shipped_mmb_replay_decl_trust_theorem",
            "#print axioms Mettapedia.Languages.MM0.LeanLogic.ProjLetSoundness.shipped_mmb_replay_proj_let_trust_theorem",
        ])
        audit_file = work / "audit_shared_facts_axioms.lean"
        audit_file.write_text(audit_code + "\n")
        p_ax = run(*lake_env_cmd(), "lean", str(audit_file), cwd=LEAN, expect_code=0, env=env)
        found = 0
        for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", p_ax.stdout, re.DOTALL):
            found += 1
            thm, raw = m.group(1), m.group(2)
            axs = {a.strip() for a in raw.split(",") if a.strip()}
            bad = axs - STD_AXIOMS
            assert not bad, f"Unexpected axioms on {thm}: {bad}"
            print(f"  PASS {thm}: {sorted(axs)}")
        assert found == 5, f"Expected 5 axiom lines, got {found}:\n{p_ax.stdout}\n{p_ax.stderr}"

    print("\nALL SHARED-FACTS (0x0E) GATE CHECKS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
