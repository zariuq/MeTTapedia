"""Freeze the problem lists of the E survey and the definitions used to count it.

  python3 -I -B freeze.py OUT.json --tptp TPTP --clocked DIRECTORY

The TPTP list is the selection of ../recognizable_saturation/horn_survey/survey.py, recomputed here: the
satisfiable CNF problems with real function symbols (SPC CNF_SAT_RFO), no clause with two positive literals,
and at least one clause that is not a unit. The clocked controls are the 24 files compare-, machine- and parity-XYZ of DIRECTORY; other files there
(later variants) are listed as excluded. Each entry
records the digest of the problem file and of every file it includes. The two lists are kept apart: the
clocked controls are not part of the 158.
"""
import argparse, hashlib, json, re, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from e_runs import includes

DEFINITIONS = {
    "finished": "E prints SZS status Satisfiable and its final clause set within the declared budget",
    "explicit model": "the model that the positive units of the final set generate (closed terms modulo the "
                      "unit equations, atoms equal in it to instances of the unit facts), presented by a "
                      "convergent rewrite system with a stated order and the facts",
    "checked against every original clause": "every clause of the problem file and its includes holds in the "
                      "explicit model for every assignment of closed terms, shown by a finished covering of "
                      "the solutions of its conditions; a clause with an unfinished covering is open, not checked",
    "negative selection": "SelectSmallestNegLit or SelectLargestNegLit, which select a negative literal in "
                          "every clause that has one",
}


def tptp_problems(tptp):
    for p in sorted((tptp / "Problems").glob("*/*.p")):
        head = p.open(errors="replace").read(9000)
        spc = re.search(r"^% SPC\s*:\s*(\S+)", head, re.M)
        counts = re.search(r"Number of clauses\s*:\s*(\d+)\s*\(\s*(\d+)\s*unt;\s*(\d+)\s*nHn;", head)
        if spc and counts and spc[1].startswith("CNF_SAT_RFO"):
            n, unit, non_horn = map(int, counts.groups())
            if non_horn == 0 and unit < n:
                yield p


def entry(p, root):
    return {"name": p.stem, "file": str(p.relative_to(root)), "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
            "includes": {n: hashlib.sha256((root / n).read_bytes()).hexdigest() for n in includes(p, root)}}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--clocked", type=Path, required=True)
    a = ap.parse_args()
    tptp = [entry(p, a.tptp) for p in tptp_problems(a.tptp)]
    files = sorted(a.clocked.glob("*.p"))
    chosen = [p for p in files if re.fullmatch(r"(compare|machine|parity)-[01]{3}", p.stem)]
    clocked = [{"name": p.stem, "file": p.name, "sha256": hashlib.sha256(p.read_bytes()).hexdigest()} for p in chosen]
    excluded = sorted(p.name for p in files if p not in chosen)
    doc = {"schema": "e-survey-frozen/1", "tptp version": a.tptp.name, "definitions": DEFINITIONS,
           "development cases": ["CAT001-2", "CAT002-2", "NLP245-1", "CAT020-1", "GRP395-1", "CAT020-2", "SWV973-1"],
           "tptp": tptp, "clocked": clocked, "excluded from the controls": excluded}
    a.out.write_text(json.dumps(doc, indent=1) + "\n")
    print(f"{len(tptp)} TPTP problems, {len(clocked)} clocked controls, excluded {excluded}")


if __name__ == "__main__":
    main()
