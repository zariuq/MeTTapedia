"""Removing an unselected atom moves raw ranks, not the selected occurrences."""
import argparse
from pathlib import Path
import re
import tempfile

from build_checked_equation_application import manifest, match
from check_he_checked_visit import environment, run
from check_he_equation_check_pair import require
from check_he_prepared_source import checked

FIXTURE = Path(__file__).with_name("he-prepared-rank-edit.metta")
ORIGIN = re.compile(r"\[pure-trail\]\tcompile\t(\d+)\t(\d+)\t(\d+)\t(\d+)\t(\d+)\trank-witness")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    a = p.parse_args()
    build = a.build.resolve(strict=True)
    pins = manifest(build)
    reference, observed = (build/f"image/{role}/cetta" for role in ("reference", "candidate"))
    match(reference, pins["stock-control"])
    match(observed, pins["checked"])
    with tempfile.TemporaryDirectory(prefix="rank-edit-", dir=build) as temp:
        for profile in ("he", "extended"):
            flags = ["--lang", "he", "--profile", profile, FIXTURE]
            plain = run([reference, *flags], environment())
            actual, checks = checked(observed, flags, Path(temp)/profile, prefix="rank-witness")
            output = actual.stdout.splitlines()
            require(not plain.stderr and plain.stdout == actual.stdout and len(output) == 3 and
                    output[0] == output[2] == "[((seen sample) (seen sample))]", (profile, output))
            found = [tuple(map(int, row.groups())) for line in actual.stderr.splitlines()
                     if (row := ORIGIN.fullmatch(line))]
            require(len(found) == 4 and len({row[0] for row in found}) == 4,
                    ("must see both duplicate occurrences in each fresh preparation", found))
            early, late = found[:2], found[2:]
            require(len({row[1] for row in found}) == 1 and len({row[4] for row in found}) == 1 and
                    early[0][2] == early[1][2] < late[0][2] == late[1][2] and
                    early[1][3] == early[0][3]+1 and
                    [row[3]-1 for row in early] == [row[3] for row in late], found)
            require(checks == {("source-word", "agree"): 2, ("selected-source", "agree"): 4},
                    (profile, checks))
            print(f"{profile}: the same member's raw ranks "
                  f"{[row[3] for row in early]} moved to {[row[3] for row in late]}; "
                  "the ordered duplicate answers stayed intact.")


if __name__ == "__main__":
    main()
