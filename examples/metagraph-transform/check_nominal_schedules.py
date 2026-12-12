#!/usr/bin/env python3
"""Check the hosted public outcome without assuming its allocation order."""
import argparse
from pathlib import Path
import subprocess

from check_open_ports_host import bag_agrees, read_expr


def reference():
    """Enumerate actual firings with a chronological allocator and retain all terminal histories."""
    states, terminals = set(), []
    def visit(seeds, outputs, done, history):
        states.add((seeds, done))
        if not seeds and done:
            terminals.append((history, outputs))
            return
        for job in sorted(seeds):
            fresh = f"?{3 - len(seeds)}"
            visit(seeds - {job}, outputs + (("product", job, fresh), ("receipt", job, fresh)),
                  done, history + (job,))
        if "a" not in seeds and not done:
            ((_, _, v),) = [x for x in outputs if x[:2] == ("product", "a")]
            updated = tuple(x for x in outputs if x[:2] != ("product", "a"))
            visit(seeds, updated + (("finished", "a", v),), True, history + ("consume",))
    visit(frozenset("abc"), (), False, ())
    return states, terminals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    args = parser.parse_args()
    fixture = Path(__file__).with_name("nominal-schedules.tcalc")
    proc = subprocess.run([args.cetta.resolve(strict=True), "--lang", "tcalc", fixture],
                          text=True, capture_output=True, check=True, timeout=30)
    if proc.stderr:
        raise ValueError(proc.stderr)
    forms = [read_expr(line) for line in proc.stdout.splitlines()]
    if [f[0] for f in forms] != ["interpretation", "outcome", "explored"]:
        raise ValueError(forms)
    settings = dict(forms[0][1:])
    if (settings.get("step"), settings.get("store"), settings.get("matches"), settings.get("ask"),
            settings.get("observe")) != ("one", "multiset", "symmetric", "after-tells", "outcomes"):
        raise ValueError(settings)
    states, terminals = reference()
    if len(set(path for path, _ in terminals)) != 12 or len(states) != 12:
        raise AssertionError("independent reference lost a schedule or configuration")
    atoms = forms[1][1:]
    if not all(bag_agrees(atoms, expected) for _, expected in terminals):
        raise ValueError(("wrong multiplicities, labels or shared unknowns", atoms))
    stats = dict(forms[2][1:])
    if (int(stats["states"]), stats["finished"], stats["cycle"]) != (len(states), "true", "false"):
        raise ValueError(stats)
    # Wrong but individually plausible atoms: either split the consumer's
    # name from its receipt, or identify two independent producers' names.
    expected = terminals[0][1]
    by_job = {job: v for tag, job, v in expected if tag == "receipt"}
    split = [(t, j, "?new" if t == "finished" else v) for t, j, v in expected]
    merged = [(t, j, by_job["a"] if v == by_job["b"] else v) for t, j, v in expected]
    if any(bag_agrees(bad, expected) for bad in (split, merged, expected[:-1], expected + (expected[0],))):
        raise AssertionError("an invalid public outcome passed")
    print(f"{len(terminals)} explicit histories, {len(states)} reachable configurations, one nominal outcome; "
          "four damaged outcomes rejected")


if __name__ == "__main__":
    main()

