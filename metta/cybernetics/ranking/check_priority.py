"""Differential checks for priority.tcalc and its Relay client."""

import argparse
from itertools import permutations, product
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PROGRAM = HERE / "priority.tcalc"
SOURCE = PROGRAM.read_text()
RULES = SOURCE[SOURCE.index("(transforms"):]  # includes the closing tcalc parenthesis


def run(binary, *args, source=None):
    process = subprocess.run([binary, *args], input=source, text=True,
                             capture_output=True, check=True, timeout=15)
    return process.stdout.strip()


def require(condition, report):
    if not condition:
        raise AssertionError(report)


def outcomes(binary, policy, source, expected, cycle=False):
    report = run(binary, "--lang", "tcalc", "--profile", f"step={policy}",
                 "/dev/stdin", source=source)
    require(f"(step {policy})" in report and "(finished true)" in report, report)
    require(f"(cycle {str(cycle).lower()})" in report, report)
    actual = [line for line in report.splitlines() if line.startswith("(outcome")]
    require(sorted(actual) == sorted(f"(outcome {s})" for s in expected),
            (source, expected, report))


def rows(order, scores, *extra, name="watch"):
    atoms = [f"(next {name} {i} {i + 1})" for i in range(len(order) - 1)]
    atoms += [f"(at {name} {i} {item})" for i, item in enumerate(order)]
    atoms += [f"(score {name} {k} {v})" for k, v in scores.items()]
    return [*atoms, *extra]


def state(order, scores, *extra, name="watch"):
    return " ".join(sorted(rows(order, scores, *extra, name=name)))


def program(space):
    return f"(tcalc (policy (step one) (observe outcomes)) (space multiset {space}) {RULES}"


def main(binary):
    rain, shelter, water, fire = items = ("(belief rain)", "(goal shelter)",
                                        "(goal water)", "(belief fire)")
    scores = dict(zip(items, [8, 6, 6, 2]))
    previous = "(retracted (belief fire) 10 2)"
    restored = state(items, scores, previous)
    relay = ("--quiet", "--lang", "relay", "--relay-text", "ranking", str(PROGRAM))
    result = run(binary, *relay, str(HERE / "follow.metta"))
    raised = state([water, rain, shelter, fire], {**scores, water: 9},
                   previous, "(changed (goal water) 6)")
    require(result == f"[(Settled 3 ({raised}))]", result)

    # Inject a new event into the settled space, including tied and unchanged
    # scores. The number of steps is one update plus the absolute displacement.
    client = (HERE / "follow.metta").read_text().split("!(disturb")[0]

    def revise(item, value):
        call = (f"!(disturb (document:text &ranking) (quote (revise watch {item} {value} "
                f"(old. (@ (changed {item} old))))))")
        return run(binary, *relay, "/dev/stdin", source=client + call)

    for item in items:
        for value in [-1, 2, 6, 7, 8, 9]:
            updated = {**scores, item: value}
            order = sorted(items, key=updated.get, reverse=True)
            steps = 1 + abs(order.index(item) - items.index(item))
            expected = state(order, updated, previous, f"(changed {item} {scores[item]})")
            report = revise(item, value)
            require(report == f"[(Settled {steps} ({expected}))]", report)
    unknown = revise("(goal missing)", 9)
    require(unknown.startswith("[(NoRevision "), unknown)

    for policy in ("one", "bag"):
        outcomes(binary, policy, SOURCE, [restored])
        # Every weak order of four items. Compare whole outcomes, including ties.
        cases = [*product([-1, 0, 1], repeat=4), *permutations(range(4))]
        for values in cases:
            scores = dict(zip("abcd", values))
            expected = sorted(scores, key=scores.get, reverse=True)
            outcomes(binary, policy, program(state("abcd", scores)), [state(expected, scores)])

        # Revising a before or after a swap generates different frozen ties.
        changing = state("ab", dict(a=0, b=1), "(revise watch a 1 (old. (@ (changed a old))))")
        outcomes(binary, policy, program(changing),
                 [state(order, dict(a=1, b=1), "(changed a 0)") for order in ["ab", "ba"]])

        # Two rankings share positions and item names in one space. Revising a in
        # watch must never change the independent scores or slots in desk.
        other = state("ba", dict(a=1, b=0), name="desk")
        start = state("ab", dict(a=3, b=2), "(revise watch a 1 (old. (@ (changed a old))))")
        end = rows("ba", dict(a=1, b=2), "(changed a 3)")
        other_end = rows("ab", dict(a=1, b=0), name="desk")
        merged = " ".join(sorted(end + other_end))
        outcomes(binary, policy, program(start + " " + other), [merged])

        # The middle inversion shares a slot with each outer inversion.
        scores = dict(a=0, b=1, c=2, d=3)
        query = (f'!(transform:step (document:text &ranking) "step={policy}" '
                 f'(quote ({state("abcd", scores)})))')
        report = run(binary, *relay, "-e", query)
        orders = ["bacd", "acbd", "abdc"] + (["badc"] if policy == "bag" else [])
        require(f"(stepped (successors {len(orders)}) (finished true))" in report, report)
        for order in orders:
            require(f"(successor {state(order, scores)})" in report, report)

    # An unrelated process can run indefinitely even though every maximal
    # finite run repairs the ranking. It is also allowed to stop.
    two = dict(a=0, b=1)
    clock = program(state("ab", two, "(tick)")).replace("(transforms", """(transforms
        (tick (take (tick)) (make (tock)))
        (tock (take (tock)) (make (tick)))
        (stop (take (tock)))""")
    outcomes(binary, "one", clock, [state("ba", two)], cycle=True)

    # Letting equals exchange places destroys termination.
    mutant = SOURCE.replace("(check (< ", "(check (<= ")
    outcomes(binary, "one", mutant, [], cycle=True)
    print("Passed 210 stable rankings, retraction, tie race, disjoint and conflicting "
          "repairs, two rankings, clock cycle, guard mutation, 24 Relay revisions and one unknown goal.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default="cetta")
    main(parser.parse_args().binary)
