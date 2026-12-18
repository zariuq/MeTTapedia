"""What can an unordered observer learn from complete finite choices?

The executable model uses root-first L/R names for readability. Lean's
BranchTrace stores the newest decision first. Each leaf returns a variable
and records a bit. The native continuation preserves the variable in a
dependent pair and publishes a new event determined by that bit.
"""

import argparse
from itertools import product


def trees(depth, root=""):
    """All full ordered binary trees of height at most depth."""
    yield (root,)
    if depth:
        for left in trees(depth - 1, root + "L"):
            for right in trees(depth - 1, root + "R"):
                yield left + right


def powerset(xs):
    return [frozenset(x for x, use in zip(xs, yes) if use)
            for yes in product([False, True], repeat=len(xs))]


def programs(depth):
    for leaves in trees(depth):
        for entries in product(tuple(product("ab", (False, True))), repeat=len(leaves)):
            yield tuple(zip(leaves, entries))


def ask(rows, removed, linked):
    """The client sees answer names and only the continuation's new events."""
    surviving = [(x, 30 if b else 40) for k, (x, b) in rows if k not in removed]
    if linked:
        return tuple(sorted(surviving))
    return (tuple(sorted(x for x, _ in surviving)),
            tuple(sorted(mark for _, mark in surviving)))


def ordered(rows):
    return tuple(value for _, value in rows)


def paired(rows):
    return ask(rows, (), True)


def collision(reports, target, reads):
    """Two complete programs in one observation class with different targets."""
    previous = {}
    for program, observations in reports:
        signature = tuple(observations[i] for i in reads)
        other = previous.setdefault(signature, program)
        if target(other) != target(program):
            return other, program
    return None


def verify():
    sources = list(programs(2))
    names = sorted({k for tree in trees(2) for k in tree})
    permissions = powerset(names)
    outcomes = [(p, [ask(p, gone, False) for gone in permissions]) for p in sources]
    joint = [(p, [ask(p, gone, True) for gone in permissions]) for p in sources]
    fail = set()
    for allow in permissions:
        reads = [i for i, gone in enumerate(permissions) if gone <= allow]
        hidden = set(names) - allow
        chain = all(a.startswith(b) or b.startswith(a) for a in hidden for b in hidden)
        for reports, target in ((outcomes, ordered), (outcomes, paired), (joint, ordered)):
            witness = collision(reports, target, reads)
            if (witness is None) != chain:
                raise AssertionError((allow, target.__name__, witness))
        if not chain:
            fail.add(allow)
    maximal = {p for p in fail if not any(p < q for q in fail)}
    expected = {p for p in permissions if len(p) == len(names) - 2 and
                any(not a.startswith(b) and not b.startswith(a)
                    for a in set(names) - p for b in set(names) - p)}
    if maximal != expected:
        raise AssertionError((maximal, expected))
    return len(sources), len(permissions), len(fail), len(maximal)


def display(hidden):
    names = sorted({k for tree in trees(2) for k in tree})
    if not hidden <= set(names):
        raise ValueError("use only the root (empty string), L, R, LL, LR, RL and RR")
    masks = powerset(sorted(set(names) - hidden))
    sources = list(programs(2))
    print("Programs:", len(sources), "experiments:", len(masks))
    print("Hidden names:", sorted(hidden))
    for linked, target in ((False, ordered), (False, paired), (True, ordered)):
        reports = ((p, [ask(p, gone, linked) for gone in masks]) for p in sources)
        witness = collision(reports, target, range(len(masks)))
        print("Linked" if linked else "Separate", "reports ->", target.__name__,
              "determined" if witness is None else "ambiguous; witness:")
        if witness:
            for p in witness:
                print("  ", p)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hide", nargs="*", default=["L", "R"])
    args = parser.parse_args()
    display(set(args.hide))
