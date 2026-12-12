"""Run a curriculum rung, its changed proof or goal, and source readback."""

import argparse
import csv
from pathlib import Path
import tempfile
from lesson import HERE, equality
import structural_check
import logic_source
import data_check
import finite_check
import tree_check
import meta_check
import classical_check
import feature_check
import further_check
import set_check
import commutation
import omega_check
import program_check
import verification_check
import judgment_lessons
import lean_elementary
import lean_propositions
import lean_data


def early_lean(path, work):
    rung = path.name[:2]
    if rung in {"02","03"}:
        names = lean_elementary.check("02" if rung == "02" else "01", work)
    elif rung == "04":
        names = lean_propositions.check(work)
    else:
        names = lean_data.check("05" if rung == "08" else "06", work)
    return ["Original Lean statements rechecked: " + ", ".join(names)]


def run_chapters(prefix):
    from inventory import EXACT, PREVIOUS
    import remaining_chapters
    import ordered_chapters
    from lean_equality import check as equality_chapter
    ordered = [*(file for file in EXACT if file not in remaining_chapters.FILES), *remaining_chapters.FILES]
    selected = [file for file in ordered if prefix=="all" or file.startswith(prefix)]
    if not selected:
        raise ValueError(f"no registered exact replay for {prefix}; inventory.py --claims lists available statements")
    for file in selected:
        print(file, flush=True)
        number, expected = EXACT[file]
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            if file in remaining_chapters.FILES:
                got=remaining_chapters.check(file,work)
                wanted=remaining_chapters.FILES[file][1]
                if set(got)!=wanted or len(got)!=len(wanted):
                    raise ValueError(f"{file}: returned declarations differ: {sorted(set(got)^wanted)}")
            if file not in PREVIOUS:
                pass
            elif file in ordered_chapters.INDEX:
                ordered_chapters.check(file,work)
            elif file.startswith("Lean/"):
                chapter = file.split("/")[1][:2]
                if chapter in ("01","02"):
                    actual = lean_elementary.check(chapter, work)
                elif chapter == "03":
                    actual = lean_propositions.check(work)
                elif chapter == "04":
                    actual = equality_chapter(work)
                else:
                    actual = lean_data.check(chapter, work)
                if set(actual) != PREVIOUS[file][1]:
                    raise ValueError("the inventory disagrees with the source chapter")
            elif number == "38":
                program_check.check(next(HERE.glob("38-*.tcalc")), work)
            elif number == "35":
                further_check.check(next(HERE.glob("35-*.tcalc")), work)
            else:
                path = None if number in ("14","15") else next(HERE.glob(number + "-*.tcalc"))
                judgment_lessons.exercise(number, path, work)
            print("  " + ", ".join(sorted(expected)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rung", nargs="*", help="lesson numbers (default: all)")
    parser.add_argument(
        "--try",
        dest="exercise",
        type=Path,
        help="try an edited author file against one lesson's rules",
    )
    parser.add_argument("--first-version", action="store_true", help="compare the original 39–42 experiments")
    parser.add_argument("--chapter", help="run exact statement gates in source-file order for this path prefix")
    parser.add_argument("--controls", action="store_true", help="run chapter typing, admission and refusal controls")
    ns = parser.parse_args()
    if ns.controls:
        if ns.chapter or ns.rung or ns.exercise or ns.first_version:
            parser.error("--controls runs independently of lesson selection")
        import chapter_controls, remaining_controls
        with tempfile.TemporaryDirectory() as tmp:
            work=Path(tmp)
            chapter_controls.check(work)
            checks=remaining_controls.check(work)
            print("Chapter controls passed, including " + ", ".join(checks) + ".")
        return
    if ns.chapter is not None:
        if ns.rung or ns.exercise or ns.first_version:
            parser.error("--chapter selects source files independently of lesson numbers")
        run_chapters(ns.chapter)
        return
    if ns.first_version:
        if ns.exercise or not ns.rung or any(int(n) not in (39, 40, 41, 42) for n in ns.rung):
            parser.error("--first-version accepts lesson numbers 39, 40, 41 or 42")
        for number in ns.rung:
            path, = judgment_lessons.LIB.glob(f"first-{int(number):02}-*.tcalc")
            with tempfile.TemporaryDirectory() as work:
                print(*verification_check.check(path, Path(work)), sep="\n")
        return
    if ns.exercise:
        from practice import practice

        if len(ns.rung) != 1:
            parser.error("--try needs exactly one lesson number")
        with tempfile.TemporaryDirectory() as work:
            raise SystemExit(0 if practice(ns.exercise, f"{int(ns.rung[0]):02}", Path(work)) else 1)
    lessons = sorted(HERE.glob("[0-9][0-9]-*.tcalc"))
    with (HERE / "coverage.tsv").open() as index:
        entries = list(csv.DictReader(index, delimiter="\t"))
        indexed = [r["rung"] for r in entries]
        if any(r["rule form"] not in {"general rules only", "rules written for this theorem"} for r in entries):
            raise ValueError("each lesson needs a rule-form audit")
    if indexed != [p.name[:2] for p in lessons]:
        raise ValueError("the lesson files and source coverage index disagree")
    selected = {str(int(n)).zfill(2) for n in ns.rung}
    if selected - set(p.name[:2] for p in lessons):
        raise ValueError(f"unknown lesson: {ns.rung}")
    groups = {
        early_lean: {"02", "03", "04", "07", "08"},
        structural_check.check: {"02", "03", "05", "09", "32", "37"},
        logic_source.check: {"04", "06", "11", "20"},
        data_check.check: {"07", "08"},
        tree_check.check: {"10"},
        finite_check.check: {"12", "16"},
        finite_check.gentzen: {"13"},
        meta_check.check: {"14"},
        classical_check.check: {"15", "16"},
        omega_check.check: {"02"},
        commutation.check: {"02"},
        feature_check.check: {"17", "18", "19", "21", "22", "23", "24", "25", "26"},
        set_check.check: {"27", "28", "29", "30", "31"},
        further_check.check: {"33", "34", "35", "36"},
        program_check.check: {"38"},
        judgment_lessons.check: {"39", "40", "41", "42"},
    }
    for path in lessons:
        n = path.name[:2]
        if selected and n not in selected:
            continue
        print(f"\n{path.stem}", flush=True)
        handlers = [equality] if n == "01" else [f for f, ids in groups.items() if n in ids]
        if not handlers:
            raise ValueError(f"unhandled lesson {n}")
        for f in handlers:
            with tempfile.TemporaryDirectory() as tmp:
                result = f(Path(tmp)) if f == equality else f(path, Path(tmp))
                for line in result or []:
                    print("  " + line, flush=True)


if __name__ == "__main__":
    main()
