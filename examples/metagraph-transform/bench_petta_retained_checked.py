"""Cost of checking old sources. Measured phases use the same visible word."""
import argparse
from pathlib import Path
import os
import statistics
import subprocess
import tempfile

from check_petta_open_origin_observer import cases, require


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ordinary", type=Path)
    p.add_argument("retained", type=Path)
    p.add_argument("--work-dir", type=Path, required=True)
    p.add_argument("--compiled", action="store_true", help="compare two compiled diagnostic builds")
    a = p.parse_args()
    binaries = (a.ordinary.resolve(strict=True), a.retained.resolve(strict=True))
    env = {k: v for k, v in os.environ.items()
           if not k.startswith("CETTA_CHECK") and not k.startswith("CETTA_PETTA_ORDINARY_CHECK") and
           k not in ("CETTA_PETTA_RETAINED_CHECK_EVENTS", "CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE")}
    env.update(CETTA_PLACEMENT_KEY="1")
    if a.compiled:
        env.pop("CETTA_OPEN_EQUATIONS_REFERENCE", None)
        env.update(CETTA_PETTA_COMPILED_ORIGIN_TRACE="0",
                   CETTA_CHECK="evaluator.petta-compiled-origin=checked")
    else:
        env.update(CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off",
                   CETTA_CHECK="evaluator.petta-ordinary-opening=checked")
    print("case\tcopies\tpair\tbaseline\tcandidate")
    with tempfile.TemporaryDirectory(prefix="petta-retained-cost-", dir=a.work_dir) as work:
        work = Path(work)
        for copies in (2, 32, 96, 132):
            for cut in (True, False):
                guest, _, _, _ = cases(work, 1, cut, 4)
                program = guest.read_text()
                atom = "(= (open-resume $fn $payload right) ($fn $payload))\n"
                require(program.count(atom) == 2, "wrong origin word")
                guest.write_text(program.replace(atom * 2, atom * copies))
                layout = "cut-before-retry" if cut else "all-retries"
                results = [[], []]
                for pair in range(5):
                    output = [None, None]
                    instr = [0, 0]
                    for lane in (range(2) if pair % 2 == 0 else reversed(range(2))):
                        counter = work / f"hardware-{lane}.csv"
                        run = subprocess.run(
                            ["perf", "stat", "-x", ",", "-e", "instructions:u", "-o", counter, "--",
                             binaries[lane], "--lang", "petta", "--profile", "extended", guest],
                            env=env, capture_output=True, timeout=30)
                        require(not run.returncode and not run.stderr,
                                ("measurement failed", layout, copies, lane, run.returncode, run.stderr))
                        fields = [line.split(",") for line in counter.read_text().splitlines() if "instructions:u" in line]
                        require(len(fields) == 1, ("missing instruction count", counter.read_text()))
                        instr[lane] = int(fields[0][0])
                        results[lane].append(instr[lane])
                        output[lane] = run.stdout
                    require(output[0] == output[1], ("checked paths changed the ends of the run", layout, copies))
                    print(layout, copies, pair + 1, *instr, sep="\t")
                print(layout, copies, "median", *(int(statistics.median(r)) for r in results), sep="\t")


if __name__ == "__main__":
    main()
