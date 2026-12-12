"""Measure a named chapter's actual authored proof or program. Do not treat titles as proofs."""

from common import CURRICULUM
from lesson import source_forms, display
from functools import lru_cache
from pathlib import Path

CH = CURRICULUM / "chapters"
LATE = CH / "remaining"


@lru_cache(maxsize=None)
def forms(path):
    return source_forms(path) if path.is_file() else ()


def baseline(path, name):
    n = Path(path).name
    files = []
    aliases = {name, name.replace("_", "-")}
    if path.startswith("Lean/"):
        idx = n[:2]
        files.append(LATE / ("lean" + idx + ".tcalc"))
        if idx in ("01", "02", "03", "04", "05", "06"):
            key = {
                "01": "basics",
                "02": "induction",
                "03": "propositions",
                "04": "equality",
                "05": "inductive-types",
                "06": "dependent-pairs",
            }[idx]
            files.append(CH / ("lean-" + key + ".tcalc"))
        if idx == "07" and name in ("myId", "myId_eq"):
            files.append(LATE / "levels.tcalc")
            aliases.add("identity" if name == "myId" else "identity-eq")
        if idx == "16":
            files.append(CURRICULUM.parent / "binders/lessons/lean16-binders.tcalc")
    elif path.startswith("Coq/"):
        idx = "FEAT" if n.startswith("FEAT") else n[3:5]
        files += [dir / ("icl" + idx + ".tcalc") for dir in (LATE, CH)]
        files.append(CH / "structural-definitions.tcalc")
        if idx == "FEAT" and name in ("idp", "use_large"):
            aliases.add("identity" if name == "idp" else "at-large")
            files.append(LATE / "levels.tcalc")
        if idx == "10" and name == "nd_mono":
            aliases.add("nd-mono")
    elif path.startswith("Megalodon/") or n == "smoke.mg":
        files += [
            CH / ("mega" + n[:2] + ".tcalc"),
            CH / "mega-definitions.tcalc",
            LATE / "cross-mega.tcalc",
        ]
    elif path.startswith("HOL/"):
        files.extend(
            (CH / ("hol" + n[3:5] + ".tcalc"), CH / "structural-definitions.tcalc")
        )
    elif path.startswith("ProgramVerification/CoqPLF/"):
        from pv_finish import lesson_files

        if n.startswith("PV03"):
            files.append(CURRICULUM / "judgments/values-safety.tcalc")
        if n.startswith("PV04"):
            files.append(CURRICULUM / "judgments/stlc-progress.tcalc")

        files.extend(LATE / (f + ".tcalc") for f in lesson_files(n[2:4]))
        if n.startswith("PV01"):
            files += list(CURRICULUM.glob("38-*.tcalc"))
            if name == "prog_eval":
                aliases.add("evaluation")
    elif path.startswith("ProgramVerification/Lean/"):
        files.append(LATE / "pvlean.tcalc")
    elif path.startswith("ProgramVerification/HOL"):
        files.append(LATE / "pvhol.tcalc")
        if name == "dbl_def":
            aliases.add("dbl")
    elif path.startswith("CrossSmoke/"):
        files.append(LATE / "cross-logic.tcalc")
    elif path.startswith("PLFA/"):
        files.append(CH / "plfa-induction.tcalc")
        if name == "(anonymous)":
            aliases.add("closed-example")
    elif path.startswith("Dedukti"):
        files += [
            LATE / "dk-shared.tcalc",
            LATE / ("dk-" + ("lf" if "_lf_" in n else "cc") + ".tcalc"),
        ]
    elif path.startswith("Micromath"):
        files.append(LATE / "micromath.tcalc")
    elif path.startswith("MM0/"):
        files += list(CURRICULUM.glob("35-*.tcalc"))
    from judgment_lessons import LESSONS, LIB

    for rung, (signatures, lessons, pinned, names) in LESSONS.items():
        if pinned == n and name in names.values():
            aliases.update(k for k, v in names.items() if v == name)
            files.extend(LIB / (k + ".tcalc") for k in lessons)
            files.extend(CURRICULUM.glob(rung + "-*.tcalc"))
    if name == "in_app'" and "ICL08" in n:
        p = CH / "icl08.tcalc"
        arms = [
            f[-1]
            for f in forms(p)
            if f[0] == "theorem" and f[1].startswith("in-append-")
        ]
        return sum(len(display(t)) for t in arms), str(p.relative_to(CURRICULUM.parent))
    if name == "in_map'" and "ICL08" in n:
        aliases.add("map-member")
    for path in files:
        for f in forms(path):
            if f[0] == "exercise":
                f = f[-1]
            if len(f) < 3 or not isinstance(f[1], str) or f[1] not in aliases:
                continue
            tag = f[0]
            if tag in (
                "prove",
                "theorem",
                "logic",
                "nd",
                "seq",
                "primitive",
                "show",
                "transport",
                "pointwise",
                "package",
                "dependent-data",
                "view-decision",
                "record-projection",
                "define",
                "alias",
                "claim",
                "recursor",
                "even",
                "decider",
                "decision",
                "validity",
                "incompatible",
                "finite",
            ):
                text = f[-1]
            elif tag == "replay":
                sources = {
                    "sound": ("14", "sound"),
                    "complete": ("15", "complete"),
                    "decision": ("16", "correct"),
                    "correct": ("16", "correct"),
                }
                if f[-1] not in sources:
                    continue
                rung, id = sources[f[-1]]
                (p,) = CURRICULUM.glob(rung + "-*.tcalc")
                proof = next(q[-1] for q in forms(p) if q[0] == "prove" and q[1] == id)
                return len(display(proof)), str(p.relative_to(CURRICULUM.parent))
            elif tag == "project":
                text = tuple(f[2:-1])
            elif tag == "decision-combine":
                text = tuple(f[2:])
            elif tag == "fold":
                text = ("fold", *f[4:])
            elif tag == "program":
                # The program form names its signature; count its defining clauses, not the symbol name.
                from definition_chapter import PROGRAMS

                if f[1] not in PROGRAMS:
                    continue
                _, head, *_ = f
                lib = forms(CH / "elementary-equations.tcalc")
                if f[2] == "tsize":
                    from hol_chapter import EXTRA

                    cls = [a[2:] for a in EXTRA if a[0] == "def" and a[2][0] == "tsize"]
                    return len(display(tuple(cls))), "curriculum/hol_chapter.py"
                clauses = [
                    a
                    for a in lib
                    if a[0] == "def" and isinstance(a[2], tuple) and a[2][0] == f[2]
                ]
                if not clauses:
                    continue
                text = tuple(a[2:] for a in clauses)
            elif tag == "macro-equality":
                text = "expand"
            elif tag == "literal-equality":
                text = "refl"
            elif tag == "beta":
                text = "beta"
            elif tag == "choice":
                text = "choice"
            else:
                continue
            if name == "kalmar":
                signed = next(a for a in forms(path) if a[0] == "signed")
                size = len(display(text)) + len(display(signed))
            else:
                size = len(display(text))
            return size, str(path.relative_to(CURRICULUM.parent))
    return "", ""
