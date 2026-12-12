#!/usr/bin/env python3
"""Compare scalar admission, refusal, and original effect order after edits."""

import argparse
from itertools import product
from pathlib import Path

from check_equation_emission_vectors import require
from check_he_first_equation_demand import FLAG, run
from check_nested_bag_equation_application import BACKENDS, clean_environment


PREPARED = "CETTA_HE_FIRST_DEMAND_PREPARED"
AFTER = "(ran operand)\n[(observed 42 replacement 45)]\n[(observed-demand kept kept)]\n"
COMPLETE = "(ran fresh-a)\n(ran fresh-b)\n" + AFTER
FIRST = "(ran fresh-a)\n" + AFTER


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    args = cli.parse_args()
    binary = args.binary.absolute()
    count = 0
    for backend, planner, gc, shared in product(
            BACKENDS, ("default", "linear", "off"), ("default", "low"), ("default", "off")):
        env = clean_environment()
        for key in ("CETTA_GC", "CETTA_GC_BUDGET_MB", "CETTA_HE_CANONICAL_EXECUTION",
                    "CETTA_HE_SHARED_EXECUTION", "CETTA_PREPARED_PURE_REFERENCE"):
            env.pop(key, None)
        if planner != "default":
            env["CETTA_HE_MATCH_DECISION"] = planner
        if gc == "low":
            env.update(CETTA_GC="1", CETTA_GC_BUDGET_MB="1")
        if shared == "off":
            env["CETTA_HE_SHARED_EXECUTION"] = "0"
        # Check the reached order on the same backend without a cut.
        completed = run(binary, dict(env, **{FLAG: "0", PREPARED: "0"}),
                        backend, "prepared-edit")
        require(completed == (0, COMPLETE, ""),
                ("wrong completed edit observation", backend, planner, gc, shared, completed))
        for prepared in ("0", "1"):
            selected = run(binary, dict(env, **{FLAG: "1", PREPARED: prepared}),
                           backend, "prepared-edit")
            require(selected == (0, FIRST, ""),
                    ("fresh body, prefix effects or scalar result differ",
                     backend, planner, gc, shared, prepared, selected))
        count += 1
    print(f"{count} edit contexts: both first routes match the reached completion's prefix.")


if __name__ == "__main__":
    main()
