"""List teaching-source declarations and distinguish exact replay from lesson references."""
import argparse
import csv
import re
import sys
from collections import Counter

from sources import COURSE, HERE
from judgment_lessons import LESSONS
from ordered_chapters import INDEX as ORDERED

# The exact gates rebuild both MM0 bodies and compare against the original
# MMB. The Rocq gates take statement types directly from the source files.
PREVIOUS = {
    **ORDERED,
    "Lean/01_basics.lean": ("03", {"negb_negb","double_two"}),
    "Lean/02_induction.lean": ("02", {"zero_add","succ_add","add_comm","add_assoc"}),
    "Lean/03_propositions.lean": ("04", {"imp_self","imp_trans","and_comm","or_comm","not_not_intro",
                                          "false_elim","exists_zero","exists_elim"}),
    "Lean/05_inductive_types.lean": ("08", {"myAdd_zero","myLength_cons"}),
    "Lean/06_sigma_dependent.lean": ("07", {"sigmaPair_fst","witnessThree_val","head_v123"}),
    "Lean/04_equality.lean": ("01", {"eq_compute", "eq_symm", "eq_trans", "congr_succ", "subst_pred"}),
    "MM0/EqualitySharing.mmu": ("35", {"twice", "compose"}),
    "ProgramVerification/CoqPLF/PV01_imp.v": ("38", {"prog_eval", "if_eval"}),
    **{("Coq/" if source.startswith("ICL") else "ProgramVerification/CoqPLF/") + source:
       (n, set(originals.values())) for n, (_, _, source, originals) in LESSONS.items() if originals},
}

from remaining_chapters import FILES as REMAINING
EXACT = dict(PREVIOUS)
for path,(rung,names,_,_) in REMAINING.items():
    first,previous=EXACT.get(path,(rung,set()))
    EXACT[path]=(first,previous|names)

# Each teaching language also uses definitions as proof terms. Include them
# explicitly and give anonymous examples locations instead of invented names.
PATTERNS = {
    ".v": r"(?P<kind>Lemma|Theorem|Corollary|Proposition|Example|Definition|Fixpoint)\s+(?P<name>[\w']+)",
    ".lean": r"(?:@\[[^\n]*?\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?P<kind>theorem|lemma|example|def|instance|abbrev)\b(?:\s+(?P<name>[\w'.]+))?",
    ".sml": r"(?P<kind>Theorem|Definition|Triviality)\s+(?P<name>[\w']+)",
    ".mg": r"(?P<kind>Theorem|Lemma|Definition)\s+(?P<name>[\w']+)",
    ".dk": r"(?P<kind>def)\s+(?P<name>[\w']+)",
    ".mmu": r"\((?P<kind>theorem|term|axiom)\s+(?P<name>[\w']+)",
}

TEACHING = ("Coq/*.v", "Lean/[0-9]*.lean", "HOL/HOL*Script.sml", "Megalodon/[0-9]*.mg",
            "DeduktiLambdapi/[0-9]*.dk", "MM0/*.mmu", "Micromath/*.dk",
            "ProgramVerification/CoqPLF/*.v", "ProgramVerification/Lean/[0-9]*.lean",
            "ProgramVerification/HOL4CakeML/*Script.sml", "CrossSmoke/smoke.*")


def declarations():
    with (HERE / "coverage.tsv").open() as f:
        lessons = list(csv.DictReader(f, delimiter="\t"))
    for glob in TEACHING:
        for path in sorted(COURSE.glob(glob)):
            if path.suffix not in PATTERNS:
                continue
            name = path.relative_to(COURSE).as_posix()
            exact_rung, exact_names = EXACT.get(name, ("", set()))
            anchors = [(r["rung"], r["source anchors and interpretation"]) for r in lessons]
            seen = set()
            anonymous = Counter()
            for line, text in enumerate(path.read_text().splitlines(), 1):
                m = re.match(PATTERNS[path.suffix], text.strip())
                if not m:
                    continue
                kind = m["kind"]
                decl = None if kind == "example" else m["name"]
                if kind in ("example","instance") and decl is None:
                    anonymous[kind] += 1
                    decl = f"{kind}#{anonymous[kind]}"
                references = []
                if decl:
                    seen.add(decl)
                    for n, anchor in anchors:
                        if any(name in part and re.search(r"(?<![\w'])" + re.escape(decl) + r"(?![\w'])", part)
                               for part in anchor.split(";")):
                            references.append(n)
                status = "source declaration"
                if decl in exact_names:
                    references = [exact_rung]
                    status = "exact replay gate"
                elif references:
                    status = "lesson reference"
                yield name, line, kind, decl or "(anonymous)", ",".join(references), status
            if name in ORDERED and seen != exact_names:
                raise ValueError(f"{name}: scheduled chapter declarations changed: {seen ^ exact_names}")
            if exact_names - seen:
                raise ValueError(f"{name}: source declarations disappeared: {sorted(exact_names - seen)}")

    # The Agda teaching chapter is a literate source. Prose and exercise
    # prompts must not be counted as declared proofs.
    from plfa_chapter import signatures
    path = "PLFA/plfa.part1.Induction"
    seen=set()
    for line, name, _ in signatures():
        key = "(anonymous)" if name=="_" else name
        seen.add(key)
        yield path,line,"Agda signature",key,EXACT[path][0],"exact replay gate"
    if seen != EXACT[path][1]:
        raise ValueError("the PLFA signature list no longer matches the coverage gate")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--claims", action="store_true", help="print one record per declaration")
    parser.add_argument("filter", nargs="?", default="", help="substring of the source file path")
    args = parser.parse_args()
    items = [r for r in declarations() if args.filter in r[0]]
    if args.claims:
        w = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        w.writerow(("source", "line", "kind", "name", "rung", "evidence"))
        w.writerows(items)
    else:
        for path in dict.fromkeys(r[0] for r in items):
            counts = Counter(r[-1] for r in items if r[0] == path)
            print(f"{path}\t{sum(counts.values())} indexed\t{counts['exact replay gate']} exact\t{counts['lesson reference']} referenced")
        print(f"{len(items)} indexed declarations in {len(set(r[0] for r in items))} teaching files.")
        print(f"{sum(r[-1] == 'exact replay gate' for r in items)} of {len(items)} indexed declarations have an exact replay gate.")
        print("Exact counts include only the explicitly bound, statement-by-statement gates in this index.")


if __name__ == "__main__":
    main()
