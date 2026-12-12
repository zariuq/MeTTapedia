#!/usr/bin/env python3
"""Replay an authenticated stock SetMM import on the three Tier-0 presentations."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]


def run(*cmd, cwd=None, accepted=True):
    p = subprocess.run([str(x) for x in cmd], cwd=cwd, capture_output=True, text=True)
    if p.returncode != (0 if accepted else 1):
        err = [s for s in (p.stderr + p.stdout).splitlines() if s.startswith("error:")]
        raise RuntimeError(f"{cmd[0]} returned {p.returncode}: {err[:2]} {p.stderr[-512:]}")
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--tcalc", type=Path, default=WORKSPACE / "tcalc")
    parser.add_argument("--cetta-source", type=Path, default=WORKSPACE / "hyperon/cetta-megalodon-source-20261104")
    parser.add_argument("--megalodon", type=Path, default=WORKSPACE / "Mettapedia/megalodon")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    w = Path(tempfile.mkdtemp(prefix="setmm-", dir=args.output.resolve()))
    tcalc, cetta, mg = map(Path.resolve, (args.tcalc, args.cetta_source, args.megalodon))
    stock = mg / "bin/megalodon"
    run("make", "-C", tcalc, "mg_tcalc")
    run(sys.executable, tcalc / "mg-controls/generate_setmm_primitives.py", "--check", mg / "src/syntax.ml")

    # Read the complete independent stock profile and the actual -sexprinfo
    # rows. The normalized wire below selects the direct KNOWN proof case.
    parse = runpy.run_path(str(cetta / "tests/megalodon/compare_gslt_reader.py"))["parse_sexprs"]
    profiles = runpy.run_path(str(cetta / "tools/megalodon_profiles_from_upstream.py"))["extract"]
    types = [parse(tp)[0] for i,_,levels,tp in profiles((mg / "src/syntax.ml").read_text())["SetMM"]]
    lib, proof = w / "grants.mg", w / "proof.mg"
    lib.write_text("Parameter wn : prop -> prop.\nParameter wtru : prop.\nAxiom given : wtru.\n")
    proof.write_text("Theorem replay : wtru.\nexact given.\nQed.\n")
    full = w / "combined.mg"
    full.write_text(lib.read_text() + proof.read_text())
    run(cetta / "runtime/megalodon/mg-check", "-setmm", "-I", lib, proof)
    corpus = run(stock, "-setmm", "-sexprinfo", full)
    grantsexpr = run(stock, "-setmm", "-sexprinfo", lib)
    if not corpus.startswith(grantsexpr):
        raise ValueError("stock document differs from the independently exported grant prefix")
    grant = w / "grant.sexpr"
    grant.write_text(grantsexpr)
    submit = w / "proof.sexpr"
    submit.write_text(corpus[len(grantsexpr):])
    ids = runpy.run_path(str(tcalc / "mg_manifest.py"))["THEORIES"]
    manifest = w / "starting.json"
    manifest.write_text(json.dumps({"profile":"setmm","theory_id":ids["setmm"],"version":1,
        "imports":[{"path":grant.name,"sha256":hashlib.sha256(grant.read_bytes()).hexdigest()}]}))
    run(sys.executable, tcalc / "mg_manifest.py", "--profile", "setmm", "--manifest", manifest,
        "--manifest-sha256", hashlib.sha256(manifest.read_bytes()).hexdigest(), submit)
    grants = parse(grantsexpr)
    rows = [r for r in parse(submit.read_text()) if r[0] not in ("USESKNOWN","DELTA")]
    if [r[0] for r in grants] != ["PRIM","PRIM","AXIOM"] or [r[0] for r in rows] != ["THM","PROOF","QED"]:
        raise ValueError("unexpected source history")
    ax = grants[-1]
    if ax[4][0] != "TMH" or rows[0][5][0] != "TMH" or rows[1][2][0] != "KNOWN":
        raise ValueError("expected named proposition and KNOWN proof")
    wire = {"types":types,"aliases":[[json.loads(r[3]),int(r[1]),r[4]] for r in grants[:-1]],
            "granted":[json.loads(ax[2]),json.loads(ax[4][1])],
            "goal":json.loads(rows[0][5][1]), "known":json.loads(rows[1][2][1])}
    packet = w / "readout.json"
    lean = HERE.parents[2] / "lean/mettapedia"
    run("lake","build","Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest",cwd=lean)
    cmd = ["lake","env","lean","--run",HERE / "TierZeroMegalodon.lean",packet]
    packet.write_text(json.dumps(wire))
    print(run(*cmd,cwd=lean).strip())
    packet.write_text(json.dumps({**wire,"known":"foreign"}))
    run(*cmd,cwd=lean,accepted=False)
    print("Stock Megalodon, CeTTa, authenticated tcalc and the Tier-0 claim agree")
    print(run(sys.executable, HERE / "check_shared_proof.py", "--out", w, "--megalodon", mg,
              "--cetta-source", cetta, "--tcalc", tcalc).strip())


if __name__ == "__main__":
    main()
