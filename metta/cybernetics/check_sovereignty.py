#!/usr/bin/env python3
"""Compare the Relay audit with exhaustive search for a protective region."""
import argparse
from itertools import product
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def run(binary, file):
    r = subprocess.run([binary, "--quiet", "--lang", "relay", file],
                       cwd=HERE, capture_output=True, text=True, timeout=120, check=True)
    if r.stderr or "[(Error " in r.stdout:
        raise RuntimeError((r.stderr, r.stdout[-160:]))
    return r.stdout.splitlines()


def in_region(table, floor, start, public, release):
    # No elimination algorithm here. Enumerate all subsets and look for
    # one witness of the definition, checking every legal opponent reply.
    def serves(region, s, d, move):
        for other in (0, 1):
            t = table[s][2 * move + other]
            if s + t == 5 or t not in region or t % 2 != d or public[t] != release[d]:
                return False
        return True

    for mask in product([False, True], repeat=len(table)):
        region = {s for s, bit in enumerate(mask) if bit}
        if start in region and region <= floor and all(
                any(serves(region, s, d, move) for move in (0, 1))
                for s in region for d in (0, 1)):
            return True
    return False


HEADER = """!(import! &self sovereignty)
(= (probe $states $table $floor $initial $public $release)
   (let* (($arena (Arena (agent host) $states (fn p (fn s (0 1)))
                   (fn s (fn actions (let ($x $y) actions
                      (index-atom (index-atom $table s) (+ (* 2 $x) $y)))))))
          ($policy (Charter (0 1) $floor (fn s (% s 2))
                   (fn s (fn t (not (== (+ s t) 5)))) (fn s (index-atom $public s))
                   (fn d (index-atom $release d)) (fn o (fn l l)))))
     (car-atom (sovereignty:audit $arena (agent) $policy $initial))))
"""


def term(xs):
    if isinstance(xs, int):
        return str(xs)
    return "(" + " ".join(map(term, xs)) + ")"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    binary = parser.parse_args().binary.resolve()
    story = run(binary, HERE / "notebook.metta")
    good = "[(Renewable ((Free Agree) (Free Dissent)))]"
    if story != [good, "[(LostAt 2 (Dissent))]", "[(LostAt 1 (Dissent))]",
                 "[(LostAt 1 (Agree Dissent))]", good]:
        raise AssertionError(story)
    jobs = []
    short_only = 0
    for seed in range(160):
        rng = random.Random(seed)
        n = rng.choice((2, 4, 6))
        states = range(n)
        table = [[rng.randrange(n) for _ in range(4)] for _ in states]
        if seed % 4 == 0:
            table = [[0, 0, 1, 1] for _ in states]
        public = [i % 2 if seed % 3 == 0 else 0 for i in states]
        release = (0, 1) if seed % 5 == 0 else (0, 0)
        floor = {i for i in states if rng.random() < 0.9}
        start = rng.randrange(n)
        expect = in_region(table, floor, start, public, release)
        # A naive one-round test uses the same obligations but never
        # checks that its successors retain the menu.
        first = start in floor and all(
            any(all(t in floor and t % 2 == d and start + t != 5 and public[t] == release[d]
                    for t in table[start][2 * x:2 * x + 2]) for x in (0, 1))
            for d in (0, 1))
        if expect and not first:
            raise AssertionError(("bad one-step control", seed))
        short_only += first and not expect
        inputs = [states, table, sorted(floor), start, public, release]
        jobs.append(("!(probe " + " ".join(map(term, inputs)) + ")", "[Renewable]" if expect else "[LostAt]"))
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE) as f:
        f.write(HEADER + "\n".join(q for q, _ in jobs) + "\n")
        f.flush()
        for (q, want), got in zip(jobs, run(binary, f.name), strict=True):
            if want != got:
                raise AssertionError((q, want, got))
    yes = sum(want == "[Renewable]" for _, want in jobs)
    if not 0 < yes < len(jobs) or not short_only:
        raise AssertionError("no separating control")
    print(f"One-step checks miss {short_only} losses out of {yes + short_only} initial passes")
    print(f"PASS: five notebook controls and {len(jobs)} games ({yes} renewable, {len(jobs)-yes} lost)")


if __name__ == "__main__":
    main()
