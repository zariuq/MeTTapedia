"""Measure only the proof the learner supplies. Check that the compact and explicit proofs coincide."""

from pathlib import Path
from tempfile import TemporaryDirectory
from chapter_inputs import ROOT, inputs
from dk_finish import files
from lesson import display, source_forms
from lf_source import Module


def compare(work):
    variants = {f[1]: f[2] for f in source_forms(ROOT / "long-spellings.tcalc")}
    results = []
    for profile in ("lf", "micro"):
        m = Module("lf")
        chapters = [inputs(n, {"lf-proof", "lf-def"}) for n in files(profile)]
        theory = [
            ("signature", *f[1:]) if f[0] == "operation" else f
            for ts, _ in chapters
            for f in ts
        ]
        m.setup(theory)
        for _, fs in chapters:
            for f in fs:
                tag, name, ty, how = f
                normal = m.prove(f, work)
                if name not in variants:
                    continue
                other = variants[name]
                expanded = m.checker.run("expanded-" + name, ty, other, work)
                if normal != expanded:
                    raise ValueError(f"{name}: returned terms or types differ")
                results.append((name, len(display(how)), len(display(other))))
    if {r[0] for r in results} != variants.keys():
        raise ValueError("unused spelling")
    return results


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        print("Proof\tlearner characters\texplicit characters")
        for name, short, long in compare(Path(d)):
            print(name, short, long, sep="\t")
