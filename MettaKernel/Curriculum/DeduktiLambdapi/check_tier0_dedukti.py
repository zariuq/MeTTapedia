#!/usr/bin/env python3
"""Check both directions of the scoped dependent-conversion specimen with stock dk."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def run(cmd, cwd, accepted=True, refused=(1,), output=None):
    p = subprocess.run([str(x) for x in cmd], cwd=cwd, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE, text=True)
    if p.returncode not in ((0,) if accepted else refused):
        raise RuntimeError(f"{cmd[0]} returned {p.returncode} for {cmd[-1]}: {p.stderr[-800:]} {p.stdout[-800:]}")
    if output:
        output.write_text(p.stdout)
    return p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--dk", default="dk")
    parser.add_argument("--tcalc", type=Path, default=HERE.parents[3] / "tcalc")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="dedukti-", dir=args.output.resolve()))
    lean = HERE.parents[2] / "lean/mettapedia"
    run(["lake", "build", "Mettapedia.Logic.TierZero.Adequacy.Dedukti", "Mettapedia.GSLT.Dedukti.Render"], lean)
    tcalc = args.tcalc.resolve()
    run(["make", "dk_tcalc"], tcalc)
    exporter = HERE / "TierZeroDedukti.lean"
    command = ["lake", "env", "lean", "--run", exporter]
    run([*command, out], lean)
    adapter = out / "tier0_dk_source.ml"
    shutil.copyfile(HERE / adapter.name, adapter)
    native = out / "dk-source"
    run(["ocamlfind", "ocamlopt", "-package", "dedukti.parsers,yojson", "-linkpkg", adapter, "-o", native], out)
    # Change binder spelling and formatting while keeping the same checked native term.
    text = (out / "licensed.dk").read_text()
    (out / "renamed.dk").write_text(text.replace("x0", "index").replace("x1", "witness"))
    for name in ["licensed", "renamed", "omitted", "wrong_body", "bad_rule"]:
        accepted = name in ("licensed", "renamed")
        source = out / (name + ".dk")
        run([args.dk, "check", source], out, accepted, (255,))
        run([tcalc / "dk_tcalc", source], out, accepted)
        data = out / (name + ".json")
        run([native, source], out, output=data)
        run([*command, "read", data], lean, accepted)
        print(f"{name}: stock dk, tcalc and Tier-0 {'accepted' if accepted else 'refused'}")


if __name__ == "__main__":
    main()
