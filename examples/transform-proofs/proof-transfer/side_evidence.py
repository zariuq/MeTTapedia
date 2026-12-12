"""Replay a serialized source arithmetic certificate in its named Transform theory."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from common import HERE
from lesson import CETTA, display, parse
from sources import run

THEORIES = {"omega-leaf", "interval", "micromega-leaf"}


def check(work, name, facts, expected):
    if name not in THEORIES:
        raise ValueError("unrecognized arithmetic theory")
    f = work / "side-check.tcalc"
    f.write_text(
        (HERE / "compression" / (name + ".tcalc")).read_text()
        + "\n"
        + "\n".join(map(display, facts))
        + "\n"
    )
    output = run(
        [CETTA, "--lang", "tcalc", "--profile", "step=every;observe=outcomes", f], work
    ).splitlines()
    stores = [parse(s) for s in output if s.startswith("(outcome ")]
    if (
        not output
        or "(finished true)" not in output[-1]
        or len(stores) != 1
        or expected not in stores[0]
    ):
        raise ValueError(f"{name} did not derive its requested evidence")


def record(transfer, theory, facts, goal):
    receipt = ("by", theory, goal, tuple(facts))
    transfer.side_evidence[display(receipt)] = True


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("receipt", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as d:
        groups = [parse(s) for s in args.receipt.read_text().splitlines() if s.strip()]
        if not groups:
            raise ValueError("empty evidence file")
        for tag, name, goal, facts in groups:
            if tag != "by":
                raise ValueError("malformed evidence block")
            # Evidence files supply input obligations, never a finished derivation.
            allowed = {
                "omega-leaf": {"impossible"},
                "interval": {
                    "valuation",
                    "expect",
                    "origin",
                    "intersection",
                    "combine",
                    "normalize",
                    "close",
                    "integer",
                    "divisor",
                },
                "micromega-leaf": {"ztauto", "ask-polynomial", "zify-equality"},
            }
            expected = {
                "omega-leaf": "linear-conflict",
                "interval": "contradiction",
                "micromega-leaf": "checked-reflection",
            }
            if (
                name not in allowed
                or goal[0] != expected[name]
                or any(f[0] not in allowed[name] for f in facts)
            ):
                raise ValueError("evidence block attempted to supply a derived fact")
            check(Path(d), name, facts, goal)
        print(f"{len(groups)} checked arithmetic evidence blocks")
