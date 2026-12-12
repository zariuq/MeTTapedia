#!/usr/bin/env python3
"""Replay the actual x86 binder theorem and its two-binder specialization on four kernels.

HOLLightWrapLamsTwo.parameters.holr is the resulting axiom-free conditional
proof for a fresh sealed receiver. This gate additionally reconstructs its
machine-theory premises in stock HOL Light, discharges them there and checks
the packaged full x86 certificate against that original stock sequent.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from hol_sequent_identity import matches_source
from check_holr_tier0 import check_programs


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
PIN = "29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a"


def run(*args, **kwargs):
    try:
        return subprocess.run([str(x) for x in args], check=True, **kwargs)
    except subprocess.CalledProcessError as err:
        output = (err.stderr or err.stdout or "").strip()
        if output:
            detail = output.splitlines()[-1]
            raise RuntimeError(f"{Path(args[0]).name} exited {err.returncode}: {detail[:300]}") from err
        raise


def checked_entry(ref, obj, out):
    """Expose the internal entry for the C control, checking the precise HOL slice."""
    source = (ref / "x86/proofs/tcalc_x86_ho_miller.ml").read_text()
    clean = re.sub(r"\(\*.*?\*\)", "", source, flags=re.S)
    loc = re.search(r'assert_elf_slice\s+"tcalc_x86_ho_wrap_lams_mc"\s+'
                    r'tcalc_x86_core_object\s+(0x[\da-fA-F]+)\s*\[([^\]]+)\]', clean)
    if not loc:
        raise ValueError("cannot locate the byte assertion for wrap_lams")
    offset = int(loc[1], 0)
    expected = bytes(int(x.strip(), 0) for x in loc[2].split(";") if x.strip())
    labeled = out / "ho-entry.o"
    run("objcopy", "--add-symbol", f"wrap_lams_entry=.text:{offset:#x},global,function", obj, labeled)
    texts = []
    for path in [obj, labeled]:
        raw = out / (path.stem + ".text")
        run("objcopy", "-O", "binary", "--only-section=.text", path, raw)
        texts.append(raw.read_bytes())
    if texts[0] != texts[1] or texts[0][offset:offset+len(expected)] != expected:
        raise ValueError("private entry does not match the asserted HOL machine bytes")
    run(os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
        "-I", ref / "x86", HERE / "wrap_lams_open_body.c", labeled, "-o", out / "open-body")
    run(out / "open-body")


def build_specialization(lean, log):
    run("lake","build","Mettapedia.Logic.TierZero.Adequacy.HOLLightMetagraph",
        "Mettapedia.Logic.TierZero.ScopedSpecialization","Mettapedia.Languages.HOLLight.ProofDataEncoding",
        "Mettapedia.Languages.HOLLight.ExportCodec",cwd=lean,stdout=log)


def specialization_driver(machine_theorem):
    if machine_theorem not in ("TCALC_X86_HO_WRAP_LAMS_CORRECT","TCALC_X86_HO_V2_WRAP_LAMS_CORRECT"):
        raise ValueError("unknown WRAP theorem")
    codec = (HERE / "HOLLightProofClosure.ml").read_text()
    printers = codec[codec.index("let hol_json_string"):codec.index("let hol_proof_json")]
    return (printers + (HERE / "HOLLightTierZeroBridge.ml").read_text() +
            (HERE / "HOLLightWrapLams.ml").read_text() +
            f'\nwrap_lams_four_way {machine_theorem} (Sys.getenv "TCALC_WRAP_DIR");;\n')


def check_receivers(tcalc, cetta, out, *, published_example=True):
    common = None
    expected = json.loads((out / "root.json").read_text())["theorem"]
    streams = [(kind, out / (kind + ".parameters.holr")) for kind in ["dag", "flat", "frames", "search"]]
    if published_example:
        streams.append(("published example", HERE / "HOLLightWrapLamsTwo.parameters.holr"))
    for kind, path in streams:
        rt = run(tcalc / "hol_tcalc", "--policy", "sealed", "--print-emits", path,
                 cwd=tcalc, capture_output=True, text=True)
        if "standard_axioms=0 user_axioms=0" not in rt.stdout or not re.search(r"\bemits=1\b", rt.stdout):
            raise RuntimeError(f"tcalc did not publish the axiom-free conditional proof for {kind}")
        line = next(s for s in rt.stdout.splitlines() if s.startswith("wrap_lams.two\t"))
        sequent = line.split("\t", 1)[1]
        if not matches_source(sequent, expected):
            raise RuntimeError(f"{kind} emitted a different sequent from stock HOL Light")
        rc = run(cetta, "--lang", "hol-light", "--profile", "sealed", path,
                 capture_output=True, text=True)
        lines = rc.stdout.splitlines()
        if len(lines) != 2 or lines[0] != sequent or not re.fullmatch(r"\(hol:accepted \d+ 1\)", lines[1]):
            raise RuntimeError(f"CeTTa disagrees with the tcalc guest for {kind}")
        if common is not None and common != sequent:
            raise RuntimeError("presentations emitted different sequents")
        common = sequent
        print(f"{kind}: tcalc and CeTTa emitted the same conditional sequent")


def check_full_root(tcalc, cetta, proof, stock, max_depth=32768, *, theorem="TCALC_X86_HO_WRAP_LAMS_CORRECT"):
    """Compare independently emitted full roots, including their hypotheses."""
    readouts = {}
    for engine, args in [
        ("tcalc", [tcalc / "hol_tcalc", "--policy", "standard", "--print-emits"]),
        ("CeTTa", [cetta, "--lang", "hol-light", "--profile", "standard",
                   "--hol-max-depth", str(max_depth)]),
    ]:
        result = run(*args, proof, cwd=tcalc, capture_output=True, text=True)
        lines = result.stdout.splitlines()
        if engine == "tcalc":
            prefix = theorem + "\t"
            roots = [s[len(prefix):] for s in lines if s.startswith(prefix)]
            published = any(re.search(r"\bemits=1\b", s) and re.search(r"\buser_axioms=0\b", s) for s in lines)
        else:
            roots = [s for s in lines if s.startswith("(thm ")]
            published = any(re.fullmatch(r"\(hol:accepted \d+ 1\)", s) for s in lines)
        if not published or len(roots) != 1 or not matches_source(roots[0], stock):
            raise RuntimeError(f"{engine} did not emit the original HOL Light machine theorem")
        readouts[engine] = roots[0]
        print(f"{engine}: complete stream verified; emitted root matches stock HOL Light")
    return readouts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="parent directory for a fresh run")
    parser.add_argument("--tcalc", type=Path, default=WORKSPACE / "tcalc")
    parser.add_argument("--cetta", type=Path, required=True, help="CeTTa binary to cross-check")
    parser.add_argument("--hol-light", type=Path, default=WORKSPACE / "repos/hol-light")
    parser.add_argument("--s2n", type=Path, default=WORKSPACE / "repos/s2n-bignum")
    parser.add_argument("--cetta-source", type=Path, default=WORKSPACE / "hyperon/cetta-megalodon-source-20261104",
                        help="source for the primitive kernel linked to each Lean occurrence evaluator")
    parser.add_argument("--full-proof", type=Path, help="override the packaged full machine HOLR (raw or zstd)")
    parser.add_argument("--hol-max-depth", type=int, default=32768,
                        help="CeTTa term height budget for the full proof (deepest recorded term is 12264)")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="wrap-lams-", dir=args.output.resolve()))
    tcalc, hol = args.tcalc.resolve(), args.hol_light.resolve()
    ref = tcalc / "reference"
    lean = HERE.parents[2] / "lean/mettapedia"
    if hashlib.sha256((hol / "fusion.ml").read_bytes()).hexdigest() != PIN:
        raise ValueError("unexpected HOL Light fusion.ml")
    print(f"Run directory: {out}", flush=True)
    with (out / "build.log").open("w") as log:
        build_specialization(lean,log)
    run("lake", "build", "TCalcSpec.CompiledBinding", cwd=ref / "lean", stdout=subprocess.DEVNULL)
    run("make", "hol_tcalc", cwd=tcalc)
    run("make", "build/tcalc_x86_ho.o", cwd=ref)
    obj = ref / "build/tcalc_x86_ho.o"
    checked_entry(ref, obj, out)
    driver = out / "wrap_source.ml"
    driver.write_text(specialization_driver("TCALC_X86_HO_WRAP_LAMS_CORRECT"))
    env = dict(os.environ, TCALC_HOL_OBJECT=str(obj), TCALC_WRAP_DIR=str(out),
               TCALC_WRAP_LEAN=str(HERE / "WrapLamsTransport.lean"), HOLDIR=str(hol),
               TCALC_METAGRAPH_SPACE=str(HERE / "hol_metagraph_space.py"),
               TCALC_METAGRAPH_CETTA=str(args.cetta.resolve()),
               S2N=str(args.s2n.resolve()))
    proofs = ["tcalc_x86_common.ml", "tcalc_x86_ho_link.ml", "tcalc_x86_ho_intern.ml",
              "tcalc_x86_ho_bvar.ml", "tcalc_x86_ho_deref_same.ml", "tcalc_x86_ho_miller.ml"]
    with (out / "native.log").open("w") as log:
        run(ref / "x86/proofs/run_proof.sh", *proofs, driver, cwd=lean, env=env,
            stdout=log, stderr=subprocess.STDOUT)
    receipt = (out / "native.log").read_text()
    for marker in ["WRAP_LAMS_SOURCE", "live CeTTa metagraph", "all nine presentation pairs agree",
                   *(f"WRAP_LAMS_DISCHARGED {b} " for b in ["dag", "flat", "frames", "search"]),
                   "[HOL-LIGHT VERIFIED]"]:
        if marker not in receipt:
            raise RuntimeError(f"missing proof result {marker}")
    statement = hashlib.sha256((out / "source-theorem.json").read_bytes()).hexdigest()
    print(f"Stock HOL Light source sequent SHA-256: {statement}")
    check_receivers(tcalc, args.cetta.resolve(), out)
    print("All four presentations agreed; the original live HOL kernel discharged every returned root.")
    proof = (args.full_proof or (ref / "x86/proofs/certificates/ho_wrap_lams_correct.holr.zst")).resolve()
    stock = json.loads((out / "source-theorem.json").read_text())
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        if proof.suffix == ".zst":
            raw = Path(tmp) / "full.holr"
            with raw.open("wb") as stream:
                run("zstd", "-dcq", proof, stdout=stream)
            proof = raw
        check_full_root(tcalc, args.cetta.resolve(), proof, stock, args.hol_max_depth)
        controls = out / "full-programs"
        controls.mkdir()
        check_programs(controls, proof, args.cetta_source.resolve(), stock, args.hol_max_depth, tcalc)


if __name__ == "__main__":
    main()
