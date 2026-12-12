#!/usr/bin/env python3
"""Check native one/set exploration against the reference and an independent finite oracle."""

import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import random
import re

from check_native_delta_rounds import BACKENDS, run


SUMMARY = re.compile(rb"\(explored \(states (\d+)\) \(work (\d+)\) "
                     rb"\(finished (true|false)\) \(cycle (true|false)\)\)")


@dataclass(frozen=True)
class Rule:
    take: tuple[int, ...] = ()
    read: tuple[int, ...] = ()
    absent: tuple[int, ...] = ()
    count: tuple[tuple[int, int], ...] = ()
    make: tuple[int, ...] = ()

    def successors(self, entry):
        takes = frozenset(self.take)
        if (len(takes) != len(self.take) or not takes <= entry
                or not set(self.read) <= entry - takes or set(self.absent) & entry
                or any(int(a in entry) != n for n, a in self.count)):
            return ()
        target = (entry - takes) | frozenset(self.make)
        return () if target == entry else (target,)

    def source(self, tag):
        clauses = [
            f"({word} " + " ".join(f"(a{i})" for i in atoms) + ")"
            for word, atoms in (("take", self.take), ("read", self.read))
            if atoms
        ]
        clauses += [f"(absent (a{i}))" for i in self.absent]
        clauses += [f"(count {n} (a{i}))" for n, i in self.count]
        if self.make:
            clauses.append("(make " + " ".join(f"(a{i})" for i in self.make) + ")")
        return f"(rule r{tag} " + " ".join(clauses) + ")"


@dataclass(frozen=True)
class Program:
    name: str
    initial: tuple[int, ...]
    rules: tuple[Rule, ...]
    halt: tuple[int, ...] = ()

    def source(self):
        lines = [f"(a{i})" for i in self.initial]
        lines += [f"(halt (a{i}))" for i in self.halt]
        lines += [rule.source(tag) for tag, rule in enumerate(self.rules)]
        return "\n".join(lines)

    def oracle(self, budget):
        order = [frozenset(self.initial)]
        seen = set(order)
        graph, outcomes = {}, Counter()
        for state in order:
            if len(graph) == budget:
                break
            targets = [] if state.intersection(self.halt) else [
                nxt for rule in self.rules for nxt in rule.successors(state)
            ]
            graph[state] = set(targets)
            if not targets:
                outcomes[state] += 1
            for nxt in targets:
                if nxt not in seen:
                    seen.add(nxt)
                    order.append(nxt)

        # A cycle needs a nonempty return path through already expanded vertices.
        def returns(start):
            frontier, visited = list(graph[start]), set()
            while frontier:
                nxt = frontier.pop()
                if nxt == start:
                    return True
                if nxt not in visited:
                    visited.add(nxt)
                    frontier.extend(graph.get(nxt, ()))
            return False

        return outcomes, (len(seen), len(graph), len(seen) == len(graph), any(map(returns, graph)))


def fixed():
    yield Program("empty", (), ())
    yield Program("take-remake-is-not-an-edge", (0, 0), (Rule(take=(0,), make=(0, 0)),))
    yield Program("make-cannot-fund-take", (0, 0), (Rule(take=(0, 0), make=(0, 0, 1)),))
    yield Program("read-reuses-one-presence", (0,), (Rule(read=(0, 0), make=(1, 1)),))
    yield Program("read-cannot-use-taken-presence", (0, 0), (Rule(take=(0,), read=(0,), make=(1,)),))
    yield Program("count-uses-support", (0, 0), (Rule(count=((2, 0),), make=(2,)),
                                                 Rule(count=((1, 0),), make=(1,))))
    yield Program("cycle-and-terminal", (0,), (Rule(take=(0,), make=(1,)),
                   Rule(take=(1,), make=(0,)), Rule(take=(1,), make=(2,))))
    yield Program("competing-consumers", (0,), (Rule(take=(0,), make=(1,)),
                   Rule(take=(0,), make=(2,)), Rule(read=(0,), make=(3,))))
    yield Program("a-halt-cuts-a-loop", (0,), (Rule(take=(0,), make=(1,)),
                   Rule(take=(1,), make=(0,))), halt=(1,))
    # {3,4} has a smaller material form; {2,3,4} uses the seed basis.
    # Both direct and staged removals must intern the same {3,4} state.
    yield Program("basis-crossing-diamond-and-return", (0, 1, 2, 3), (
        Rule(take=(0, 1, 2), make=(4,)),
        Rule(take=(0, 1), read=(2,), make=(4,)),
        Rule(take=(2,), read=(4,)),
        Rule(take=(4,), read=(3,), make=(0, 1, 2)),
    ))


def generated(number):
    rng = random.Random(2012192)
    for i in range(number):
        def choices(n):
            return tuple(rng.randrange(6) for _ in range(n))

        rules = tuple(
            Rule(choices(rng.randrange(3)), choices(rng.randrange(3)), choices(rng.randrange(2)),
                 tuple((rng.randrange(3), a) for a in choices(rng.randrange(2))), choices(rng.randrange(1, 4)))
            for _ in range(7)
        )
        yield Program(f"generated-{i}", choices(5), rules)


def observe(result):
    lines = result.stdout.splitlines()
    status = SUMMARY.fullmatch(lines[-1]) if len(lines) >= 2 else None
    if result.returncode or result.stderr or not status or not lines[0].startswith(b"(interpretation "):
        raise ValueError((result.args, result.returncode, result.stderr, result.stdout[:600]))
    states, work, finished, cycle = status.groups()
    return lines[1:-1], (int(states), int(work), finished == b"true", cycle == b"true")


def ground_outcomes(records):
    result = Counter()
    for line in records:
        if not re.fullmatch(rb"\(outcome( \(a\d+\))*\)", line):
            raise ValueError(("malformed ground outcome", line))
        atoms = re.findall(rb"\(a(\d+)\)", line)
        selected = frozenset(map(int, atoms))
        if len(selected) != len(atoms):
            raise ValueError(("repeated member in set outcome", line))
        result[selected] += 1
    return result


def compare(original, native, case, budgets, ask, mode):
    source = case.source()
    for budget in budgets:
        profile = f"step=one;store=set;ask={ask};budget={budget}"
        reference = run(original, profile, source, mode=mode)
        records, status = observe(reference)
        actual = ground_outcomes(records), status
        want = case.oracle(budget)
        if actual != want:
            raise ValueError((case.name, profile, actual, want, reference.stdout))
        for engine in BACKENDS:
            candidate = run(native, profile, source, engine, mode)
            observe(candidate)
            if candidate.stdout != reference.stdout:
                raise ValueError((case.name, profile, engine, reference.stdout, candidate.stdout))
    return len(budgets) * len(BACKENDS)


def compare_stuttering_axes(original, native):
    source = "(a0) (rule idle (take (a0)) (make (a0)))"
    expected = {"set": ([b"(outcome (a0))"], (1, 1, True, False)),
                "multiset": ([], (1, 1, True, True))}
    for store, want in expected.items():
        profile = f"step=one;store={store}"
        baseline = run(original, profile, source)
        if observe(baseline) != want:
            raise ValueError((store, baseline.stdout, want))
        for engine in BACKENDS:
            actual = run(native, profile, source, engine)
            if observe(actual) != want or actual.stdout != baseline.stdout:
                raise ValueError((store, engine, baseline.stdout, actual.stdout))
    return len(expected) * len(BACKENDS)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("reference", type=Path)
    ap.add_argument("candidate", type=Path)
    ap.add_argument("--generated", type=int, default=24)
    args = ap.parse_args()
    original, native = map(Path.resolve, (args.reference, args.candidate))
    count = sum(
        compare(original, native, case, (1, 2, 3, 4, 100), ask, mode)
        for ask in ("before-tells", "after-tells")
        for mode in ("fast", "checked")
        for case in fixed()
    )
    count += sum(compare(original, native, case, (1, 3, 100), "after-tells", "checked")
                 for case in generated(args.generated))
    count += compare_stuttering_axes(original, native)
    print(f"PASS: {count} one/set and bag controls across both native indexes and an independent oracle")


if __name__ == "__main__":
    main()
