#!/usr/bin/env python3
"""Reusable end-to-end verification gate for HOLLightTierZeroBridge.ml.

Classification: calibration fixture / verification driver.

Builds all intermediate artifacts inside --output (never inside the repo tree)
and exercises four independent gates:
  1. Native compile & link against full live HOL Light (`hol_lib.cmxa`) with
     in-process LCF continuation (`DISCH`, `CONJ`, `GEN`, `SPEC`, `MP`, `prove`)
     plus all 10 primitive rules and negative controls.
  2. Live interactive `ocaml-hol` (`#use "HOLLightTierZeroBridge.ml"`) loading
     inside `hol.ml`, importing a shared `.holr` proof and continuing with `DISCH`.
  3. Bare-kernel native compile directly after unmodified `lib.ml` + `fusion.ml`
     (zero `hol.ml` dependency).
  4. Shared-artifact parity on CeTTa (`--lang hol-light --profile sealed`) over
     the identical `.holr` binary fixtures.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys


PINNED_FUSION_SHA256 = "29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a"
PINNED_LIB_SHA256 = "5697bfdf1968877738e3253fca254ef0b2ff799fa7c925084d2d7d8bf4ae06cf"

OPS = dict(
    NAME=0x01, TYVAR=0x02, TYAPP=0x03, VAR=0x04, CONST=0x05, COMB=0x06, ABS=0x07,
    REFL=0x10, TRANS=0x11, MK_COMB=0x12, ABS_RULE=0x13, BETA=0x14, ASSUME=0x15,
    EQ_MP=0x16, DEDUCT=0x17, INST_TYPE=0x18, INST=0x19, NEW_TYPE=0x20,
    NEW_CONSTANT=0x21, NEW_AXIOM=0x22, NEW_DEFINITION=0x23, NEW_TYPEDEF=0x24,
    POLICY=0x25, EXPECT=0x30, LABEL=0x31, EMIT=0x32, EXPECT_REFUSED=0x33,
    EXPECT_AXIOMS=0x34, EXPECT_ALPHA=0x35, DROP_TYPE=0x40, DROP_TERM=0x41,
    DROP_THM=0x42, END=0x7f,
)


def uv(n: int) -> bytes:
    if n < 0:
        raise ValueError("negative integer")
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def fnv1a(data: bytes, h: int = 0xCBF29CE484222325) -> int:
    for b in data:
        h ^= b
        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


class HolrBuilder:
    """Minimal self-contained HOLR v1 encoder matching docs/hol_light_stream.txt."""

    def __init__(self, *, probe: bool = False, policy: int = 0,
                 fusion_sha_hex: str = PINNED_FUSION_SHA256):
        self.buf = bytearray(b"HOLRPLY1" + bytes.fromhex(fusion_sha_hex))
        self.buf += uv(1) + uv(0) + uv(policy) + uv(1 if probe else 0)
        self.records = 0
        self.n = dict(N=0, Y=0, T=0, H=0)
        self.names = {}

    def _rec(self, op: str, *fields, space=None, count: int = 1):
        self.buf.append(OPS[op])
        for f in fields:
            self.buf += f if isinstance(f, (bytes, bytearray)) else uv(f)
        self.records += 1
        if space:
            first = self.n[space]
            self.n[space] += count
            return first if count == 1 else tuple(range(first, first + count))
        return None

    def name(self, s: str) -> int:
        b = s.encode("utf-8")
        if b not in self.names:
            self.names[b] = self._rec("NAME", uv(len(b)) + b, space="N")
        return self.names[b]

    def tyvar(self, n): return self._rec("TYVAR", self.name(n), space="Y")
    def tyapp(self, n, *args): return self._rec("TYAPP", self.name(n), len(args), *args, space="Y")
    def fun(self, a, b): return self.tyapp("fun", a, b)
    def bool(self): return self.tyapp("bool")
    def var(self, n, ty): return self._rec("VAR", self.name(n), ty, space="T")
    def const(self, n, ty): return self._rec("CONST", self.name(n), ty, space="T")
    def comb(self, f, x): return self._rec("COMB", f, x, space="T")
    def abs(self, v, b): return self._rec("ABS", v, b, space="T")

    def eq(self, l, r, ty):
        e = self.const("=", self.fun(ty, self.fun(ty, self.bool())))
        return self.comb(self.comb(e, l), r)

    def refl(self, t): return self._rec("REFL", t, space="H")
    def trans(self, a, b): return self._rec("TRANS", a, b, space="H")
    def mk_comb(self, a, b): return self._rec("MK_COMB", a, b, space="H")
    def abs_rule(self, v, th): return self._rec("ABS_RULE", v, th, space="H")
    def beta(self, t): return self._rec("BETA", t, space="H")
    def assume(self, t): return self._rec("ASSUME", t, space="H")
    def eq_mp(self, a, b): return self._rec("EQ_MP", a, b, space="H")
    def deduct(self, a, b): return self._rec("DEDUCT", a, b, space="H")

    def inst_type(self, pairs, th):
        flat = [x for pair in pairs for x in pair]
        return self._rec("INST_TYPE", len(pairs), *flat, th, space="H")

    def inst(self, pairs, th):
        flat = [x for pair in pairs for x in pair]
        return self._rec("INST", len(pairs), *flat, th, space="H")

    def new_type(self, n, arity): return self._rec("NEW_TYPE", self.name(n), arity)
    def new_constant(self, n, ty): return self._rec("NEW_CONSTANT", self.name(n), ty)
    def new_axiom(self, t): return self._rec("NEW_AXIOM", t, space="H")
    def new_definition(self, t): return self._rec("NEW_DEFINITION", t, space="H")

    def expect(self, th, hyps, concl): return self._rec("EXPECT", th, len(hyps), *hyps, concl)
    def expect_alpha(self, th, hyps, concl): return self._rec("EXPECT_ALPHA", th, len(hyps), *hyps, concl)
    def expect_axioms(self, th, axs): return self._rec("EXPECT_AXIOMS", th, len(axs), *axs)
    def label(self, th, n): return self._rec("LABEL", th, self.name(n))
    def emit(self, th): return self._rec("EMIT", th)
    def drop_thm(self, h): return self._rec("DROP_THM", h)

    def finish(self, corrupt_checksum: bool = False) -> bytes:
        body = bytes(self.buf)
        chk = fnv1a(body) ^ (1 if corrupt_checksum else 0)
        return body + bytes([OPS["END"]]) + uv(self.records) + struct.pack("<Q", chk)

    def write(self, path: Path, corrupt_checksum: bool = False) -> Path:
        path.write_bytes(self.finish(corrupt_checksum=corrupt_checksum))
        return path


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generate_fixtures(fx_dir: Path) -> dict:
    fx_dir.mkdir(parents=True, exist_ok=True)
    files = {}

    # 1. Positive: shared ASSUME p + REFL p + EQ_MP (p = p) p -> [p] |- p
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.assume(p)
    h1 = s.refl(p)
    h2 = s.eq_mp(h1, h0)
    s.expect(h2, [p], p)
    s.expect_axioms(h2, [])
    s.label(h2, "assume_refl_eqmp")
    s.emit(h2)
    files["pos_assume_refl_eqmp"] = s.write(fx_dir / "pos_assume_refl_eqmp.holr")

    # 2. Positive: diamond sharing of REFL p across two EQ_MP nodes
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.assume(p)
    h1 = s.refl(p)
    h2 = s.eq_mp(h1, h0)
    h3 = s.eq_mp(h1, h2)
    s.expect(h3, [p], p)
    s.expect_axioms(h3, [])
    s.emit(h3)
    files["pos_shared_diamond_eqmp"] = s.write(fx_dir / "pos_shared_diamond_eqmp.holr")

    # 3. Positive: sealed header policy=2 (zero axioms, accepted by live bridge & CeTTa sealed)
    s = HolrBuilder(policy=2)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.assume(p)
    h1 = s.refl(p)
    h2 = s.eq_mp(h1, h0)
    s.expect_alpha(h2, [p], p)
    s.expect_axioms(h2, [])
    s.label(h2, "sealed_assume_refl_eqmp")
    s.emit(h2)
    files["pos_policy2_sealed"] = s.write(fx_dir / "pos_policy2_sealed.holr")

    # 4. Positive: all ten primitive fusion.ml rules in one shared HOLR DAG
    s = HolrBuilder(policy=0)
    a = s.tyvar("A")
    b = s.bool()
    aa = s.fun(a, a)
    x = s.var("x", a)
    y = s.var("y", a)
    f = s.var("f", aa)
    p = s.var("p", b)
    id_x = s.comb(s.abs(x, x), x)
    h_refl_x = s.refl(x)
    h_trans = s.trans(h_refl_x, h_refl_x)
    h_refl_f = s.refl(f)
    h_mkcomb = s.mk_comb(h_refl_f, h_trans)
    h_abs = s.abs_rule(y, h_mkcomb)
    h_beta = s.beta(id_x)
    h_assume = s.assume(p)
    h_deduct = s.deduct(h_assume, h_assume)
    h_eqmp = s.eq_mp(h_deduct, h_assume)
    h_inst = s.inst([(y, x)], h_trans)
    h_inst_ty = s.inst_type([(b, a)], h_refl_x)
    s.expect(h_eqmp, [p], p)
    s.expect_axioms(h_eqmp, [])
    s.expect_axioms(h_abs, [])
    s.expect_axioms(h_beta, [])
    s.emit(h_eqmp)
    s.emit(h_inst)
    s.emit(h_inst_ty)
    files["pos_all_ten_primitives"] = s.write(fx_dir / "pos_all_ten_primitives.holr")

    # 5. Negative: mismatched EQ_MP LHS (REFL q vs ASSUME p)
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    q = s.var("q", b)
    h0 = s.assume(p)
    h1 = s.refl(q)
    h2 = s.eq_mp(h1, h0)
    s.emit(h2)
    files["neg_eqmp_mismatch_lhs"] = s.write(fx_dir / "neg_eqmp_mismatch_lhs.holr")

    # 6. Negative: non-equality first premise to EQ_MP
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.assume(p)
    h1 = s.eq_mp(h0, h0)
    s.emit(h1)
    files["neg_eqmp_non_eq"] = s.write(fx_dir / "neg_eqmp_non_eq.holr")

    # 7. Negative: forged EXPECT dropping hypothesis [p]
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.assume(p)
    h1 = s.refl(p)
    h2 = s.eq_mp(h1, h0)
    s.expect(h2, [], p)
    s.emit(h2)
    files["neg_forged_hyp_drop"] = s.write(fx_dir / "neg_forged_hyp_drop.holr")

    # 8. Negative: disallowed NEW_AXIOM
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.new_axiom(p)
    s.emit(h0)
    files["neg_new_axiom"] = s.write(fx_dir / "neg_new_axiom.holr")

    # 9. Negative: disallowed NEW_CONSTANT
    s = HolrBuilder(policy=0)
    b = s.bool()
    s.new_constant("tier0_forbidden_const", b)
    files["neg_new_constant"] = s.write(fx_dir / "neg_new_constant.holr")

    # 10. Negative: disallowed NEW_TYPE
    s = HolrBuilder(policy=0)
    s.new_type("tier0_forbidden_type", 0)
    files["neg_new_type"] = s.write(fx_dir / "neg_new_type.holr")

    # 11. Negative: disallowed NEW_DEFINITION
    s = HolrBuilder(policy=0)
    b = s.bool()
    v = s.var("tier0_forbidden_def", b)
    eq_tm = s.eq(v, s.eq(s.var("t0_z", b), s.var("t0_z", b), b), b)
    s.new_definition(eq_tm)
    files["neg_new_definition"] = s.write(fx_dir / "neg_new_definition.holr")

    # 12. Negative: probe mode flags=1
    s = HolrBuilder(probe=True, policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.assume(p)
    s.emit(h0)
    files["neg_probe_flag"] = s.write(fx_dir / "neg_probe_flag.holr")

    # 13. Negative: bad checksum
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    s.emit(s.refl(p))
    files["neg_bad_checksum"] = s.write(fx_dir / "neg_bad_checksum.holr", corrupt_checksum=True)

    # 14. Negative: wrong fusion.ml SHA-256
    s = HolrBuilder(policy=0, fusion_sha_hex="00" * 32)
    b = s.bool()
    p = s.var("p", b)
    s.emit(s.refl(p))
    files["neg_bad_fusion_sha"] = s.write(fx_dir / "neg_bad_fusion_sha.holr")

    # 15. Negative: non-empty EXPECT_AXIOMS on axiom-free theorem
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.refl(p)
    s.expect_axioms(h0, [h0])
    s.emit(h0)
    files["neg_expect_axioms_nonempty"] = s.write(fx_dir / "neg_expect_axioms_nonempty.holr")

    # 16. Negative: dropped theorem reference
    s = HolrBuilder(policy=0)
    b = s.bool()
    p = s.var("p", b)
    h0 = s.refl(p)
    s.drop_thm(h0)
    s.emit(h0)
    files["neg_dropped_ref"] = s.write(fx_dir / "neg_dropped_ref.holr")

    return files


def run(cmd, *, cwd=None, env=None, stdin_text=None, timeout=180):
    return subprocess.run(
        [str(c) for c in cmd],
        cwd=str(cwd) if cwd else None,
        env=env,
        input=stdin_text,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def main():
    here = Path(__file__).resolve().parent
    workspace = here.parents[3]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hol-light", type=Path, default=workspace / "repos/hol-light")
    parser.add_argument("--cetta", type=Path, default=workspace / "hyperon/CeTTa/cetta")
    parser.add_argument("--output", type=Path,
                        default=workspace / "scratch/hol-tier0-bridge-test")
    parser.add_argument("--skip-repl", action="store_true",
                        help="skip interactive ocaml-hol #use smoke gate")
    parser.add_argument("--lean-project", type=Path,
                        help="also export and replay the proved DAG, flat and frame specimen from this Lean package")
    args = parser.parse_args()

    hol_dir = args.hol_light.resolve()
    cetta = args.cetta.resolve()
    out_dir = args.output.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    fx_dir = out_dir / "fixtures"
    build_dir = out_dir / "build"
    build_dir.mkdir(parents=True, exist_ok=True)

    # Pin checks on stock HOL Light kernel files
    fusion_sha = sha256_file(hol_dir / "fusion.ml")
    lib_sha = sha256_file(hol_dir / "lib.ml")
    if fusion_sha != PINNED_FUSION_SHA256 or lib_sha != PINNED_LIB_SHA256:
        raise RuntimeError(f"HOL Light source pin mismatch: fusion.ml {fusion_sha}, lib.ml {lib_sha}")
    print(f"[pin] fusion.ml sha256 OK: {fusion_sha}")
    print(f"[pin] lib.ml    sha256 OK: {lib_sha}")

    bridge_src = here / "HOLLightTierZeroBridge.ml"
    test_src = here / "HOLLightTierZeroBridgeTest.ml"
    bridge_copy = build_dir / "HOLLightTierZeroBridge.ml"
    test_copy = build_dir / "HOLLightTierZeroBridgeTest.ml"
    shutil.copy2(bridge_src, bridge_copy)
    shutil.copy2(test_src, test_copy)

    files = generate_fixtures(fx_dir)
    print(f"[fixtures] generated {len(files)} shared HOLR v1 fixtures in {fx_dir}")

    env = dict(os.environ)
    opam_bin = Path.home() / ".opam/default/bin"
    if opam_bin.is_dir():
        env["PATH"] = f"{opam_bin}:{env.get('PATH', '')}"

    exported = []
    if args.lean_project:
        lean_dir = args.lean_project.resolve()
        r = run(["lake", "build", "Mettapedia.Logic.TierZero.Adequacy.HOLLightTransportControls"],
                cwd=lean_dir, env=env, timeout=3600)
        if r.returncode:
            raise RuntimeError(f"Tier-0 build failed:\n{r.stdout}\n{r.stderr}")
        for kind in ("dag", "flat", "frames"):
            path = fx_dir / f"tier0_{kind}.holr"
            r = run(["lake", "env", "lean", "--run", here / "TierZeroHOLLightExport.lean", kind, path],
                    cwd=lean_dir, env=env)
            if r.returncode:
                raise RuntimeError(f"{kind} export failed:\n{r.stdout}\n{r.stderr}")
            exported.append(path)
        if exported[0].read_bytes() != exported[1].read_bytes():
            raise RuntimeError("linked flat and DAG exports disagreed on the receipt journal")

    # ------------------------------------------------------------------
    # Gate 1: Full live HOL Light native compile & link (`hol_lib.cmxa`)
    # ------------------------------------------------------------------
    print("\n=== Gate 1: Live HOL Light native compile & LCF continuation suite (hol_lib.cmxa) ===")
    pp_cmd = f'camlp5r pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I "{hol_dir}" pa_j.cmo'
    for src, extra_opens in (
        (bridge_copy, ["-open", "Hol_lib"]),
        (test_copy, ["-open", "Hol_lib", "-open", "HOLLightTierZeroBridge"]),
    ):
        r = run([
            "ocamlfind", "ocamlopt", "-package", "zarith,unix",
            "-I", hol_dir, "-I", build_dir,
            *extra_opens,
            "-pp", pp_cmd,
            "-w", "@a-4-40-42-44-48-70",
            "-c", src,
        ], cwd=build_dir, env=env)
        if r.returncode != 0:
            raise RuntimeError(f"compile failed for {src.name}:\n{r.stdout}\n{r.stderr}")

    test_bin = build_dir / "hol-tier0-bridge-test"
    r = run([
        "ocamlfind", "ocamlopt", "-package", "zarith,unix", "-linkpkg",
        "-I", hol_dir, "-I", build_dir,
        hol_dir / "hol_lib.cmxa",
        build_dir / "HOLLightTierZeroBridge.cmx",
        build_dir / "HOLLightTierZeroBridgeTest.cmx",
        "-o", test_bin,
    ], cwd=build_dir, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"link failed:\n{r.stdout}\n{r.stderr}")

    r = run([test_bin, fx_dir, *(["--tier0-exports"] if exported else [])], cwd=build_dir, env=env)
    print(r.stdout.strip())
    if r.returncode != 0 or "HOLLightTierZeroBridgeTest PASS" not in r.stdout:
        raise RuntimeError(f"Gate 1 failed ({r.returncode}):\n{r.stdout}\n{r.stderr}")

    # ------------------------------------------------------------------
    # Gate 2: Live interactive `ocaml-hol` (`#use` inside `hol.ml`)
    # ------------------------------------------------------------------
    if not args.skip_repl:
        print("\n=== Gate 2: Live interactive ocaml-hol (#use inside hol.ml + DISCH continuation) ===")
        pcre2_dir = run(["ocamlfind", "query", "pcre2"], env=env).stdout.strip()
        streams_dir = run(["ocamlfind", "query", "camlp-streams"], env=env).stdout.strip()
        camlp5_dir = run(["camlp5", "-where"], env=env).stdout.strip()
        repl_input = exported[0] if exported else files["pos_assume_refl_eqmp"]
        repl_script = f'''#use {json.dumps(str(bridge_src), ensure_ascii=False)};;
let imported_th = Tierzero_bridge.replay_holr_file_exn {json.dumps(str(repl_input), ensure_ascii=False)};;
let continued_th = DISCH `p:bool` imported_th;;
let ok_pos = (hyp continued_th = []) && aconv (concl continued_th) `p ==> p`;;
let ok_neg =
  match Tierzero_bridge.replay_holr_file {json.dumps(str(files["neg_eqmp_mismatch_lhs"]), ensure_ascii=False)} with
    Error (Tierzero_bridge.Kernel_refused ("EQ_MP", "EQ_MP")) -> true
  | _ -> false;;
if ok_pos && ok_neg then print_endline "LIVE_HOL_REPL_CONTINUATION_OK"
else failwith "LIVE_HOL_REPL_CONTINUATION_FAIL";;
#quit;;
'''
        repl_env = dict(env, HOLLIGHT_DIR=str(hol_dir))
        r = run([
            hol_dir / "ocaml-hol",
            "-I", pcre2_dir, "pcre2.cma",
            "-I", streams_dir, "camlp_streams.cma",
            "-I", camlp5_dir, "camlp5o.cma",
            "-init", "hol.ml", "-safe-string", "-I", ".",
        ], cwd=hol_dir, env=repl_env, stdin_text=repl_script, timeout=180)
        if r.returncode != 0 or "LIVE_HOL_REPL_CONTINUATION_OK" not in r.stdout:
            raise RuntimeError(f"Gate 2 failed ({r.returncode}):\n{r.stdout[-1500:]}\n{r.stderr[-1500:]}")
        print("LIVE_HOL_REPL_CONTINUATION_OK (#use in hol.ml -> imported [p] |- p -> DISCH -> |- p ==> p)")

    # ------------------------------------------------------------------
    # Gate 3: Minimal bare `lib.ml` + `fusion.ml` build (zero `hol.ml`)
    # ------------------------------------------------------------------
    print("\n=== Gate 3: Minimal bare fusion.ml build (zero hol.ml dependency) ===")
    bare_dir = out_dir / "bare"
    bare_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(hol_dir / "pa_j.cmo", bare_dir / "pa_j.cmo")
    shutil.copy2(hol_dir / "bignum_zarith.ml", bare_dir / "bignum.ml")
    r = run(["ocamlfind", "ocamlopt", "-package", "zarith", "-c", "bignum.ml"], cwd=bare_dir, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"bare bignum compile failed:\n{r.stderr}")
    bare_driver = f'''
let () =
  let th = Tierzero_bridge.replay_holr_file_exn {json.dumps(str(files["pos_assume_refl_eqmp"]), ensure_ascii=False)} in
  let p = mk_var ("p", bool_ty) in
  let th_eq = DEDUCT_ANTISYM_RULE th th in
  assert (hyp th_eq = []);
  assert (aconv (concl th_eq) (concl (REFL p)));
  (match Tierzero_bridge.replay_holr_file {json.dumps(str(files["neg_eqmp_mismatch_lhs"]), ensure_ascii=False)} with
     Error (Tierzero_bridge.Kernel_refused ("EQ_MP", "EQ_MP")) -> ()
   | _ -> failwith "bare neg mismatch failed");
  (match Tierzero_bridge.replay_holr_file {json.dumps(str(files["neg_new_axiom"]), ensure_ascii=False)} with
     Error (Tierzero_bridge.Disallowed_opcode (0x22, "NEW_AXIOM")) -> ()
   | _ -> failwith "bare neg axiom failed");
  print_endline "BARE_FUSION_CONTINUATION_OK";;
'''
    bare_ml = bare_dir / "bare_bridge_check.ml"
    bare_ml.write_text(
        "include Bignum;;\nlet needs (_:string) = ();;\n"
        + (hol_dir / "lib.ml").read_text()
        + (hol_dir / "fusion.ml").read_text()
        + bridge_src.read_text()
        + bare_driver
    )
    bare_bin = bare_dir / "bare-bridge-check"
    r = run([
        "ocamlfind", "ocamlopt", "-package", "zarith,camlp-streams", "-linkpkg",
        "-pp", 'camlp5r pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I . pa_j.cmo',
        "-w", "-a", "bignum.cmx", bare_ml.name, "-o", bare_bin.name,
    ], cwd=bare_dir, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"bare compile failed:\n{r.stdout}\n{r.stderr}")
    r = run([bare_bin], cwd=bare_dir, env=env)
    print(r.stdout.strip())
    if r.returncode != 0 or "BARE_FUSION_CONTINUATION_OK" not in r.stdout:
        raise RuntimeError(f"Gate 3 failed:\n{r.stdout}\n{r.stderr}")

    # ------------------------------------------------------------------
    # Gate 4: CeTTa `--lang hol-light --profile sealed` parity
    # ------------------------------------------------------------------
    print("\n=== Gate 4: CeTTa --lang hol-light --profile sealed shared-artifact parity ===")
    expected_p = '(thm ((v "p" (T "bool"))) (v "p" (T "bool")))'
    pos_expectations = {
        "pos_assume_refl_eqmp": [expected_p, "(hol:accepted 12 1)"],
        "pos_shared_diamond_eqmp": [expected_p, "(hol:accepted 11 1)"],
        "pos_policy2_sealed": [expected_p, "(hol:accepted 12 1)"],
        "pos_all_ten_primitives": [
            expected_p,
            '(thm () (A (A (c "=" (T "fun" (V "A") (T "fun" (V "A") (T "bool")))) (v "y" (V "A"))) (v "y" (V "A"))))',
            '(thm () (A (A (c "=" (T "fun" (T "bool") (T "fun" (T "bool") (T "bool")))) (v "x" (T "bool"))) (v "x" (T "bool"))))',
            "(hol:accepted 34 3)",
        ],
    }
    for name, exp_lines in pos_expectations.items():
        r = run([cetta, "--lang", "hol-light", "--profile", "sealed", files[name]], env=env)
        if r.returncode != 0 or r.stdout.splitlines() != exp_lines:
            raise RuntimeError(
                f"CeTTa positive mismatch on {name} (rc={r.returncode}):\n"
                f"  expected: {exp_lines}\n  got:      {r.stdout.splitlines()}\n  stderr:   {r.stderr}"
            )
        print(f"  [CeTTa sealed POS OK] {name} ({files[name].stat().st_size}B, sha256={sha256_file(files[name])[:12]})")

    # Note: CeTTa allows NEW_CONSTANT / NEW_TYPE in sealed mode (only forbids axioms),
    # whereas the primitive-only live OCaml bridge additionally forbids declarations.
    cetta_refused = [
        "neg_eqmp_mismatch_lhs",
        "neg_eqmp_non_eq",
        "neg_forged_hyp_drop",
        "neg_new_axiom",
        "neg_bad_checksum",
        "neg_bad_fusion_sha",
        "neg_expect_axioms_nonempty",
        "neg_dropped_ref",
    ]
    for name in cetta_refused:
        r = run([cetta, "--lang", "hol-light", "--profile", "sealed", files[name]], env=env)
        if r.returncode == 0:
            raise RuntimeError(f"CeTTa unexpectedly accepted {name}!\nstdout: {r.stdout}")
        print(f"  [CeTTa sealed NEG OK] {name} refused (exit={r.returncode})")

    for path in exported:
        # Keep the replayed root as a handle and use it in another native inference.
        probe = out_dir / (path.stem + ".metta")
        probe.write_text(
            '!(import! &self holkernel)\n'
            '!(let* (($k (hol:kernel sealed)) ($_ (hol:replay $k ' + json.dumps(str(path)) + ')) '
            '($th (hol:theorem $k "tier0.assumption"))) '
            '(hol:same-payload (hol:deduct-antisym $th $th) (hol:refl $k (v "p" (T "bool")))))\n'
        )
        r = run([cetta, "--lang", "petta", probe])
        if r.returncode or r.stdout.splitlines()[-1:] != ["true"]:
            raise RuntimeError(f"native continuation failed for {path.name}: {r.stdout} {r.stderr}")
    if exported:
        print("Tier-0 DAG, flat and frame exports continued in OCaml HOL Light and CeTTa.")
    if args.skip_repl:
        print("Three gates passed. Live ocaml-hol REPL gate skipped.")
    else:
        print("All four gates passed, including live ocaml-hol REPL continuation.")


if __name__ == "__main__":
    main()
