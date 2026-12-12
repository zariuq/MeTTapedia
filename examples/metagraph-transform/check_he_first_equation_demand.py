#!/usr/bin/env python3
"""Distinguish a stopped equation producer from a truncated completed bag."""

import argparse
from itertools import product
from pathlib import Path
import subprocess

from check_equation_emission_vectors import require
from check_nested_bag_equation_application import BACKENDS, clean_environment


HERE = Path(__file__).resolve().parent
FLAG = "CETTA_HE_FIRST_DEMAND_PROBE"
INCOMPLETE = "error: observation incomplete: fuel-exhausted\n"
OBSERVATIONS = (
    "(ran inner-left)\n"
    "(ran inner-right)\n"
    "(ran outer-first (left right))\n"
    "(ran open-left)\n"
    "(ran blank)\n"
    "(ran after-blank)\n"
    "[((left right))]\n"
    "[((received left reported))]\n"
    "[(recovered)]\n"
    "[()]\n"
    "[(same-answer)]\n"
    "[reached]\n"
)


def run(binary, env, backend, name, *options):
    p = subprocess.run(
        [binary, "--lang", "he", "--profile", "extended", "--space-engine", backend,
         *options, HERE / f"once-he-equation-{name}.metta"],
        env=env, capture_output=True, text=True, timeout=30,
    )
    return p.returncode, p.stdout, p.stderr


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("binary", type=Path)
    cli.add_argument("--control", type=Path, help="frozen ordinary image")
    args = cli.parse_args()
    binary = args.binary.absolute()
    control = args.control.absolute() if args.control else None
    expected = {
        "observations": ((0, OBSERVATIONS, ""), ()),
        "unpaid-fuel": ((0, "(ran winning)\n[(kept)]\n", ""), ("--fuel", "120")),
        "interrupted": ((1, "(ran provisional)\n(ran interrupted)\n", INCOMPLETE),
                        ("--fuel", "120")),
    }
    count = 0
    for backend, planner, gc in product(BACKENDS, ("default", "linear", "off"),
                                         ("default", "off", "low")):
        env = clean_environment()
        for key in ("CETTA_GC", "CETTA_GC_BUDGET_MB", "CETTA_HE_CANONICAL_EXECUTION"):
            env.pop(key, None)
        if planner != "default":
            env["CETTA_HE_MATCH_DECISION"] = planner
        if gc != "default":
            env["CETTA_GC"] = "0" if gc == "off" else "1"
        if gc == "low":
            env["CETTA_GC_BUDGET_MB"] = "1"
        for name, (want, options) in expected.items():
            label = (name, backend, planner, gc)
            got = run(binary, dict(env, **{FLAG: "1"}), backend, name, *options)
            require(got == want, ("wrong demanded observation", label, got))
            off = dict(env, **{FLAG: "0"})
            old = run(binary, off, backend, name, *options)
            if control:
                require(old == run(control, off, backend, name, *options),
                        ("disabled path changed", label, old))
            if name == "observations":
                require("(ran outer-unused)" in old[1] and old[1].endswith("[unused]\n"),
                        ("missing completed-route discriminator", label, old))
            elif name == "unpaid-fuel":
                require(old == (1, "(ran winning)\n(ran unpaid)\n", INCOMPLETE),
                        ("completed route did not pay the suffix", label, old))
            else:
                require(old == want, ("interrupted negative control changed", label, old))
            count += 1
    print(f"{count} first-demand and matching disabled controls passed.")


if __name__ == "__main__":
    main()
