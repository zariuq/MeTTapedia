"""Negative control: current PeTTa traces do not certify original clause slots.

Move a fixed number of inert facts without changing the equation order. Compare guest
results and complete emitted diagnostic traces, and independently inspect the
initial public occurrence order via get-atoms. No Lean executable is involved.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

from check_petta_retained_live_demand import OPEN


CHOICE_FLAGS = (
    "CETTA_PETTA_CHOICE_KIND_TRACE",
    "CETTA_PETTA_CHOICE_TRACE",
    "CETTA_PETTA_MATCH_DECISION_TRACE",
)
MACHINE_FLAG = "CETTA_PETTA_MACHINE_TRACE"
REFERENCE = "CETTA_OPEN_EQUATIONS_REFERENCE"
RIGHT = re.compile(r"^\(= \(open-resume \$\S+ \$\S+ right\) ")
REPLACEMENT = re.compile(r"^\(= \(open-resume \$\S+ \$\S+ new\) \(quote replacement\)\)$")


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def digest(binary):
    with binary.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def run(binary, profile, file, env):
    flags = [] if profile == "default" else ["--profile", profile]
    result = subprocess.run(
        [binary, "--lang", "petta", *flags, file],
        capture_output=True, text=True, timeout=30, check=False, env=env,
    )
    require(result.returncode == 0, (profile, file.name, result.returncode, result.stderr))
    return result.stdout.splitlines(), result.stderr.splitlines()


def check_inventory(value, pad, moved):
    require(len(value) == 4 + len(pad), ("wrong inventory size", value))
    require(value[:moved] == pad[:moved] and value[moved + 4:] == pad[moved:],
            ("facts were not moved as requested", value))
    positions = tuple(i for i, atom in enumerate(value) if RIGHT.match(atom))
    require(positions == (2 + moved, 3 + moved), ("wrong declaration slots", positions))
    return value[moved:moved + 4]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", required=True, type=Path)
    parser.add_argument("--work-dir", required=True, type=Path)
    parser.add_argument("--pads", type=int, default=1)
    args = parser.parse_args()
    require(args.pads >= 1, "at least one movable fact is needed")
    binary = args.cetta.resolve(strict=True)
    before = digest(binary)
    fixture = Path(__file__).with_name("petta-open-retained-equation.metta").read_text()
    marker = "\n!(observed "
    require(fixture.count(marker) == 1, "cannot locate the actual first guest call")
    prefix, suffix = fixture.split(marker, 1)
    pad = [f"(origin-pad p{i})" for i in range(args.pads)]
    defaults = os.environ.copy()
    for flag in (*CHOICE_FLAGS, MACHINE_FLAG, REFERENCE, "CETTA_PETTA_MATCH_DECISION"):
        defaults.pop(flag, None)

    comparisons = 0
    with tempfile.TemporaryDirectory(prefix="petta-origin-control-", dir=args.work_dir) as directory:
        root = Path(directory)
        cases = []
        for moved in range(args.pads + 1):
            setup = "\n".join([*pad[:moved], prefix, *pad[moved:]]) + "\n"
            input_file = root / f"at-{moved}.metta"
            inventory = root / f"at-{moved}-inventory.metta"
            reached = root / f"at-{moved}-reached.metta"
            input_file.write_text(setup + marker + suffix)
            inventory.write_text(setup + "!(get-atoms &self)\n")
            reached.write_text(setup + marker + suffix.rstrip() + "\n!(get-atoms &self)\n")
            cases.append((input_file, inventory, reached))
        for profile in ("default", "extended"):
            orders = []
            for moved, (_, inv, _) in enumerate(cases):
                inventory, stderr = run(binary, profile, inv, defaults)
                require(not stderr, ("inventory diagnostic", stderr))
                orders.append(check_inventory(inventory, pad, moved))
            require(all(order == orders[0] for order in orders), ("equation order changed", orders))
            for reference in (False, True):
                base = defaults.copy()
                if reference:
                    base[REFERENCE] = "1"
                for file, _, post in cases:
                    require(run(binary, profile, file, base) == (OPEN, []),
                            ("unobserved control differs", profile, reference, file.name))
                    answers, stderr = run(binary, profile, post, base)
                    reached = answers[len(OPEN):]
                    require(
                        answers[:len(OPEN)] == OPEN and not stderr and len(reached) == 4 + args.pads,
                        ("reached inventory", post.name, answers, stderr),
                    )
                    require(
                        not any(RIGHT.match(atom) for atom in reached) and REPLACEMENT.match(reached[2 + args.pads]),
                        ("old slot was not reused by the replacement", post.name, reached),
                    )
                for machine in (False, True):
                    env = base | {flag: "1" for flag in CHOICE_FLAGS}
                    if machine:
                        env[MACHINE_FLAG] = "1"
                    results = [run(binary, profile, file, env) for file, _, _ in cases]
                    x = results[0]
                    require(all(y[0] == OPEN for y in results), ("guest answers differ", results))
                    require(
                        bool(x[1]) and all(y[1] == x[1] for y in results),
                        ("missing trace or trace found the shift", profile, reference, machine, results),
                    )
                    require(any(line.startswith("[petta-choice-kind]") for line in x[1]),
                            ("trace did not observe a choice", profile, reference, machine))
                    if machine:
                        require(any("backtrack choice=" in line for line in x[1]),
                                ("trace did not observe a retry", profile, reference))
                    comparisons += 1
    require(digest(binary) == before, "the native binary changed during comparison")
    print(f"{comparisons} identical trace groups of {args.pads + 1} origins on {before[:12]}.")
    print(f"Original right slots range from (2,3) to ({2 + args.pads},{3 + args.pads});")
    print(f"all reached inventories hold the replacement at slot {2 + args.pads}.")


if __name__ == "__main__":
    main()
