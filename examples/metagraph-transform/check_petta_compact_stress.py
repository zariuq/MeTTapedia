"""Verify an original compiled source word through many retained retries."""
import argparse
import os
from pathlib import Path
import tempfile

from build_petta_compiled_checked import ROUTE
from check_petta_compiled_checked import report
from check_petta_compiled_origin_observer import Evidence, bound_source, selected, value_of
from check_petta_open_origin_observer import OPEN, cases, matching_atoms, require, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("control", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--copies", type=int, default=96)
    a = parser.parse_args()
    control, checked = a.control.resolve(strict=True), a.checked.resolve(strict=True)
    if not 2 <= a.copies <= 128:
        parser.error("keep this control within the witness budget")
    base = {k: v for k, v in os.environ.items()
            if not k.startswith("CETTA_CHECK") and not k.endswith("_TRACE") and
            k not in ("CETTA_OPEN_EQUATIONS_REFERENCE", "CETTA_OEM_COLLECT_STRESS")}
    base["CETTA_OEM_COLLECT_STRESS"] = "1"
    compared = skipped_cells = 0
    with tempfile.TemporaryDirectory(prefix="petta-compiled-compact-stress-", dir=a.work_dir) as work:
        work = Path(work)
        for profile in ("default", "extended"):
            guest, inventory, reached, _ = cases(work, 1, False, 4)
            clause = "(= (open-resume $fn $payload right) ($fn $payload))\n"
            for path in (guest, inventory, reached):
                source = path.read_text()
                require(source.count(clause) == 2, "wrong fixture shape")
                path.write_text(source.replace(clause + clause, clause * a.copies))
            before, init_error = run(control, profile, inventory, base)
            after, after_error = run(control, profile, reached, base)
            require(not init_error and not after_error, ("stock inventory failed", init_error, after_error))
            result_path = work / f"{profile}-check.sexp"
            out, diagnostic = run(checked, profile, guest, dict(base,
                CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(result_path),
                CETTA_PETTA_COMPILED_ORIGIN_TRACE="1"))
            require(len(out) == 3 and out == after[:3] and out[1:] == OPEN[1:] and
                    out[0].count("(matched right settled done)") == a.copies,
                    ("native stress changed a guest response", profile, out))
            ev = Evidence().parse(diagnostic)
            picks = selected(ev)
            require([value_of(*pair) for pair in picks] ==
                    [("left", "edited")] + [("matched", "right", "settled", "done")] * a.copies + ["replacement"],
                    ("not the expected compiled branch sequence", profile, picks))
            original = matching_atoms(before, "(open-resume late-bound (box caller) $side)")
            dynamic = matching_atoms(after[3:], "(late-bound (box settled))")
            require(len(original) == a.copies + 1 and len(dynamic) == 1, "weak inventory controls")
            for (loan, _), coordinate in zip(picks[:-1], original, strict=True):
                path = ev.path(loan.cursor, loan.branch)
                root = bound_source(ev, path[0], before)
                require(root.head == "open-resume" and root.position == coordinate,
                        ("a retained alternative used the wrong original position", path, root, coordinate))
                if coordinate == original[0]:
                    require(len(path) == 1, ("the editor was a different branch", path))
                else:
                    require(len(path) == 2, ("lost answer ancestry", path))
                    nested = bound_source(ev, path[1], after[3:])
                    require(nested.head == "late-bound" and nested.position == dynamic[0] and
                            nested.revision > root.revision, ("wrong live nested declaration", nested, root))
                    if path[0].cell[2] == path[1].cell[2]:
                        require(path[0].cell == path[1].cell, ("caller cell changed in one generation", path))
                        compared += 1
                    else:
                        skipped_cells += 1
            counts = report(result_path, "checked")
            require(not any(counts[p, "disagree"] for p in ("sources", "activation", "loan")) and
                    counts["loan", "agree"] == len(ev.accepts), ("not a healthy native trace", counts))
            print(profile, a.copies, "distinct retained compiled branches", counts["loan", "agree"], "loans")
    print("same-generation caller cells checked:", compared, "; cross-generation cell addresses not compared:", skipped_cells)


if __name__ == "__main__":
    main()
