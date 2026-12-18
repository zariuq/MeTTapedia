"""Distinguish two deterministic selection clocks on unmodified provers.

The fixture uses no equality. It isolates the choice of a given clause
from the choice of an equality inference. Abort if the expected window
does not materialize: a different preprocessing pass can destroy it.
"""

import argparse
from pathlib import Path
import re
import subprocess


def problem():
    seeds = [f"cnf(seed{i},axiom,p(a{i}))." for i in range(8)]
    heavy = [f"cnf(old{i},axiom,h({'f(' * i}b{')' * i}))." for i in range(22, 30)]
    return "\n".join(["cnf(prod,axiom, ~p(X) | l(X)).", *seeds, *heavy, ""])


def window(program, options, marker, success):
    result = subprocess.run(
        [program, *options], input=problem(), text=True, capture_output=True, timeout=15
    )
    out = result.stdout
    if (result.returncode != success or "SZS status Satisfiable" not in out
            or "[SA] forward reduce:" in out or "[SA] backward reduce:" in out):
        raise RuntimeError(f"No clean selection window:\n{out}\n{result.stderr}")
    trace = [line for line in out.splitlines() if line.startswith(marker)]
    if len(trace) != 25 or not all("p(" in c for c in trace[:9]):
        raise ValueError(f"Unexpected initialization: {trace}")
    if {m[1] for line in trace[:9] if (m := re.search(r"p\((a[0-7])\)", line))} != {
            f"a{i}" for i in range(8)}:
        raise ValueError("Missing or repeated seed")
    if not any("~p(X" in c and "l(X" in c for c in trace[:9]):
        raise ValueError("Did not select the generating rule")
    labels = []
    depths, consequences = set(), set()
    for c in trace[9:]:
        if "h(f(" in c:
            depths.add(c.split("h(", 1)[1].count("f("))
            labels.append("A")
        elif match := re.search(r"l\(a([0-7])\)", c):
            consequences.add(int(match[1]))
            labels.append("W")
        else:
            raise ValueError(f"Unexpected job: {c}")
    if depths != set(range(22, 30)) or consequences != set(range(8)):
        raise ValueError("Expected eight initial and eight derived jobs")
    # In the next eight turns neither class runs out before a choice.
    return "".join(labels[:8])


def predictions(a, w):
    balance, lanes = 0, []
    for _ in range(17):
        age = balance < 0 or (balance == 0 and a > w)
        lanes.append("A" if age else "W")
        balance += w if age else -a
    period = "W" * w + "A" * a
    return "".join(lanes[9:]), (period * 17)[9:17]


def compare(vampire, eprover):
    # The first row is independently computed by GivenClause.lean.
    if predictions(2, 3) != ("WWAWAWWA", "AWWWAAWW"):
        raise AssertionError("Clock reference changed")
    for a, w in [(2, 3), (3, 2), (1, 1), (2, 2), (1, 5), (5, 1)]:
        v = window(vampire, [
            "--show_active", "on", "--show_reductions", "on", "--avatar", "off",
            "--unused_predicate_definition_removal", "off", "--age_weight_ratio", f"{a}:{w}",
            "--selection", "0", "--saturation_algorithm", "discount",
        ], "[SA] active:", 0)
        e = window(eprover, [
            "--tptp3-format", "-l", "1",
            f"-H({w}*Clauseweight(ConstPrio,1,1,1),{a}*FIFOWeight(ConstPrio))",
            "-WSelectNegativeLiterals",
        ], "%cnf(", 1)
        if (v, e) != predictions(a, w):
            raise AssertionError((a, w, v, e, predictions(a, w)))
        print(f"age:weight {a}:{w}  Vampire {v}  E {e}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vampire", type=Path)
    parser.add_argument("eprover", type=Path)
    args = parser.parse_args()
    compare(args.vampire.resolve(strict=True), args.eprover.resolve(strict=True))
