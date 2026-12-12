"""Check an original PeTTa alternative and two kinds of live body demand.

Expected words are authored from the guest fixture, not produced by a prover
or inferred from agreement between engines. The SWI differences are explicit.
"""
import argparse
import os
from pathlib import Path
import subprocess


EFFECTS = [
    "(edit-installed alpha)",
    "(edit-installed gamma)",
    "(entered-saved gamma)",
    "(entered-saved gamma)",
]
PREFIX = [
    "(stopped edited)",
    "(new-after-stop (edit (replacement beta)))",
    "reset",
]
SUFFIX = [
    "(new-after-resume (edit (replacement delta)))",
    "(typed-resume (typed (kept (argument-effect epsilon))))",
    "(new-typed (kept (argument-effect zeta)))",
]
CETTA = EFFECTS + PREFIX + ["(resumed (edited (active gamma) (active gamma)))"] + SUFFIX
SWI = (
    EFFECTS
    + ["(evaluated-argument epsilon)"]
    + PREFIX
    + [
        "(resumed (edited (live-operand gamma) (live-operand gamma)))",
        SUFFIX[0],
        "(typed-resume (typed (kept epsilon)))",
        SUFFIX[2],
    ]
)
MODES = ("default", "off", "linear", "index", "conjunctive", "verify")
OPEN = [
    "(observed ((left edited) (matched right settled done) (matched right settled done)))",
    "(fresh (replacement))",
    "(right-now ())",
]
VECTOR = [
    "(cut exposed)",
    "(fresh ())",
    "armed",
    "(with-b (exposed (bound b done) (bound b done)))",
    "(fresh ())",
    "armed",
    "(with-a (exposed (bound a done) (bound a done)))",
    "(fresh ())",
]
ENTRY_EFFECTS = ["(evaluated before-grant)", "(evaluated after-revocation)"]
ENTRY_ANSWERS = [
    "(grant-result ready before-grant)",
    "(grant-result ready (operand-effect after-grant))",
    "(revoke-result ready (operand-effect before-revocation))",
    "(revoke-result ready after-revocation)",
]
ENTRY_FRESH = "(held (operand-effect fresh-inner))"
ENTRY_CETTA = ENTRY_EFFECTS + ENTRY_ANSWERS + [
    "(observed ready (held (operand-effect nested)))", ENTRY_FRESH,
]
ENTRY_SWI = ENTRY_EFFECTS + ["(evaluated nested)"] + ENTRY_ANSWERS + [
    "(observed ready (held nested))", ENTRY_FRESH,
]
FIXTURES = (
    ("petta-retained-live-demand.metta", CETTA, SWI),
    ("petta-open-retained-equation.metta", OPEN, OPEN),
    ("petta-retained-vector-binding.metta", VECTOR, VECTOR),
    ("petta-argument-demand-entry.metta", ENTRY_CETTA, ENTRY_SWI),
)


def check(label, argv, fixture, env, expected):
    run = subprocess.run(
        [*argv, fixture], capture_output=True, text=True, timeout=30, env=env, check=False
    )
    if run.returncode or run.stderr or run.stdout.splitlines() != expected:
        raise AssertionError(
            f"{label}: exit={run.returncode}, stderr={run.stderr!r}"
            f"\nexpected {expected!r}\nreceived {run.stdout.splitlines()!r}"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--swi-petta", type=Path)
    args = parser.parse_args()
    fixtures = [
        (Path(__file__).with_name(name).resolve(strict=True), cetta, swi)
        for name, cetta, swi in FIXTURES
    ]
    binary = args.cetta.resolve(strict=True)
    defaults = os.environ.copy()
    defaults.pop("CETTA_OPEN_EQUATIONS_REFERENCE", None)
    defaults.pop("CETTA_PETTA_MATCH_DECISION", None)
    comparisons = 0
    for profile in ("default", "extended"):
        flags = [] if profile == "default" else ["--profile", profile]
        for mode in MODES:
            for reference in (False, True):
                env = defaults.copy()
                if mode != "default":
                    env["CETTA_PETTA_MATCH_DECISION"] = mode
                if reference:
                    env["CETTA_OPEN_EQUATIONS_REFERENCE"] = "1"
                for fixture, cetta, _ in fixtures:
                    check(
                        f"CeTTa {profile}/{mode}/reference={reference}/{fixture.stem}",
                        [binary, "--lang", "petta", *flags],
                        fixture, env, cetta,
                    )
                comparisons += 1
    print(f"{comparisons} CeTTa configurations per fixture: retained copies, live demand and fresh open bindings.")
    if args.swi_petta:
        for fixture, _, swi in fixtures:
            check(
                f"SWI PeTTa/{fixture.stem}",
                ["bash", args.swi_petta.resolve(strict=True), "--silent"],
                fixture, defaults, swi,
            )
        print("SWI PeTTa: retained translation, latched demand, and the nested-entry difference match their expectations.")


if __name__ == "__main__":
    main()
