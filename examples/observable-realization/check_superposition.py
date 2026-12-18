"""Run the MeTTa producer and checker without trusting the process status alone."""

import argparse
from pathlib import Path
import subprocess


SOURCE = Path(__file__).with_name("superposition.metta")
IMPORT = "!(import! &self ./examples/atp/prime/search_modules.metta)"
TRACE = """(First (RefutedBy light equality short (ATP:Subst ((ATP:Bind x a))) (ATP:Position (1)) ATP:LeftToRight (ATP:Neg (q (g a))) (waiting 2)))
(KeepWeight (NoProofHere middle (waiting 1)))
(SwitchToAge (RefutedBy old equality long (ATP:Subst ((ATP:Bind x b))) (ATP:Position (1 1 1)) ATP:LeftToRight (ATP:Neg (q (h (h (g b))))) (waiting 1)))
(UnrelatedEdit Checked Checked)
(RemoveShort MissingParent Checked)
(ChangeShort Rejected Checked)"""


def check(binary: Path) -> None:
    program = SOURCE.read_text(encoding="utf-8")
    # Use -e for the client: importing it would hide intermediate errors.
    result = subprocess.run(
        [str(binary), "--lang", "prime", "-e", IMPORT, "-e", program],
        cwd=binary.parent, capture_output=True, text=True, timeout=30, check=True,
    )
    # Each top-level command, including an assertion, returns unit.
    count = 1 + sum(line.startswith("!(") for line in program.splitlines())
    expected = TRACE.splitlines() + ["[()]"] * count
    if result.stdout.splitlines() != expected or result.stderr:
        raise RuntimeError(f"Unexpected CeTTa output:\n{result.stdout}\n{result.stderr}")
    print(TRACE)
    print(f"{program.count('!(assertEqual')} replay and search checks passed")


# Candidate texts contain no embedded commas or strings. Compare the
# bag of exact rows, including the two different paths into "twins".
CANDIDATES = """(Candidate eq simple (bind x a) forward (1) (neg (q (g a))))
(Candidate eq deep (bind x b) forward (2 1) (neg (r a (h (g b)))))
(Candidate eq twins (bind x a) forward (1) (neg (r (g a) (f a))))
(Candidate eq twins (bind x a) forward (2) (neg (r (f a) (g a))))
(Candidate eq backwards (bind x c) reverse (1) (neg (q (f c))))"""
REPLAY = """(Replay simple (1) true)
(Replay twins (1) true)
(Replay twins (2) true)
(Replay deep (2 1) true)
(Replay backwards (1) false)"""


def check_current(binary: Path) -> None:
    def run(*args):
        p = subprocess.run([binary, *args], cwd=binary.parent, text=True,
                           capture_output=True, timeout=30, check=True)
        if p.stderr:
            raise RuntimeError(p.stderr)
        return p.stdout.strip()

    source = SOURCE.with_name("focus-superposition.metta")
    want = CANDIDATES.splitlines()
    for mode in ("petta", "he", "he --profile he-dtt", "tmetta"):
        out = run("--lang", *mode.split(), source)
        rows = out[1:-1].split(", ") if out.startswith("[") and out.endswith("]") else out.splitlines()
        if sorted(rows) != sorted(want):
            raise AssertionError((mode, want, rows))
        print(f"{mode}: {len(rows)} candidates; first = {rows[0]}")

    imports = ["resolution_replay", "kbo", "unit_superposition_replay"]
    prelude = "\n".join(f"!(import! &self ./examples/atp/prime/{name}.metta)" for name in imports)
    checker = SOURCE.with_name("focus-replay.metta").read_text(encoding="utf-8")
    # Keep the query at top level; import! discards nested return values.
    out = run("--lang", "petta", "-e", prelude, "-e", source.read_text(encoding="utf-8"),
              "-e", checker)
    expected = ["true"] * len(imports) + want + REPLAY.splitlines()
    if sorted(out.splitlines()) != sorted(expected):
        raise AssertionError((expected, out))
    print("PeTTa replay: four accepted; reverse candidate rejected.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="CeTTa executable beside its examples directory")
    parser.add_argument("--current", action="store_true",
                        help="run the four-dialect discovery and PeTTa replay instead of the Prime draft")
    args = parser.parse_args()
    test = check_current if args.current else check
    test(args.cetta.resolve(strict=True))
