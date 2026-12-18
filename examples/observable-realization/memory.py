"""Audit producer reports against insertions, renaming, and named selection."""
import argparse
from collections import Counter
from itertools import permutations, product
from math import lcm

from identify import bit, renewed, shared
from iteration import compress



def uniform(b):
    live = [(i, n) for i, n in enumerate(b) if n]
    return "empty" if not live else live[0] if len(live) == 1 else "mixed"



def priority(b):
    return ("first", b[0]) if b[0] else ("second", b[1])



def contrast(b):
    # All pairwise differences have the same kernel as this row.
    return tuple(n - b[-1] for n in b[:-1])



def bias(b):
    return len(b) * b[0] - sum(b)



def statistics(size):
    result = {
        "size": sum,
        "uniform": uniform,
        "contrast": contrast,
        "favor-0": bias,
        "count-bit": lambda b: bit(sum(b)),
        "full": tuple,
    }
    if size == 2:
        result["priority-0"] = priority
        result["weights-1-2"] = lambda b: b[0] + 2 * b[1]
    return result



def events(size):
    for i in range(size):
        yield "insert", f"add {i}", lambda b, i=i: b[:i] + (b[i] + 1,) + b[i + 1:]
        yield "keep", f"keep {i}", lambda b, i=i: tuple(n if j == i else 0 for j, n in enumerate(b))
    for perm in permutations(range(size)):
        yield "rename", f"permute {perm}", lambda b, perm=perm: tuple(b[j] for j in perm)



def inputs(size, limit):
    return sorted((b for b in product(range(limit + 1), repeat=size) if sum(b) <= limit),
                  key=lambda b: (sum(b), b))


def audit(size, limit, report):
    snapshots, predictions = {}, {}
    failures = {}
    bags = inputs(size, limit)
    edits = list(events(size))
    for b in bags:
        key = report(b)
        source = Counter({i: n for i, n in enumerate(b) if n})
        for operation in (shared, renewed):
            pairs = frozenset(operation(source).items())
            old = snapshots.setdefault((key, pairs), b)
            if old != b:
                failures.setdefault("recover", (old, b))
        for kind, name, apply in edits:
            after = report(apply(b))
            old, expected = predictions.setdefault((key, name), (b, after))
            if expected != after:
                failures.setdefault(kind, (old, b, name, expected, after))
            if kind == "rename" and key != after:
                failures.setdefault("invariant", (b, name, key, after))
    return failures



def companions(depth, phase):
    modulus = lcm(*range(1, depth + 3))
    n = modulus + phase % modulus
    k = n + modulus * (1 + (n*n - n) // modulus)
    return n, k


def verify():
    keep = {"keep", "invariant"}
    expected = {
        "size": {"keep"},
        "uniform": keep,
        "contrast": keep,
        "favor-0": keep,
        "full": {"invariant"},
        "count-bit": {"insert", "keep"},
        "priority-0": keep | {"rename"},
        "weights-1-2": keep | {"rename"},
    }
    for size in (2, 3, 4):
        for name, report in statistics(size).items():
            bad = audit(size, 6, report)
            want = expected[name]
            if size > 2 and name == "favor-0":
                want = want | {"rename"}
            if set(bad) != want:
                raise AssertionError((size, name, bad, want))

    # Check all critical pairs over two letters for a range of signed weights.
    for a, b in product(range(-4, 5), repeat=2):
        # Opposite signs may need a single bag of size |a| + |b|.
        # A zero weight first hides the collision between two and four.
        bad = audit(2, max(4, abs(a) + abs(b)), lambda s: a*s[0] + b*s[1])
        if ("recover" in bad) != (not a or not b):
            raise AssertionError(("zero weight", a, b))
        if a and b and ("rename" in bad) != (abs(a) != abs(b)):
            raise AssertionError(("unequal magnitudes", a, b))
    for d, r in product(range(41), range(-31, 33)):
        n, k = companions(d, r)
        if bit(k) == bit(n) or compress(n, d) != compress(k, d) or not n*n <= k < (n+1)**2:
            raise AssertionError((d, r, n, k))
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--names", type=int, choices=(2, 3, 4), default=3)
    parser.add_argument("--limit", type=int, choices=range(3, 13), default=6)
    parser.add_argument("--show", help="show a statistic's failure witnesses")
    parser.add_argument("--depth", type=int, choices=range(1, 101), default=4, metavar="1..100")
    parser.add_argument("--phase", type=int, default=1)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    stats = statistics(args.names)
    if args.show and args.show not in stats:
        parser.error(f"choose an available statistic: {', '.join(stats)}")
    n, k = companions(args.depth, args.phase)
    print(f"At {args.depth} states: {n} and {k} have key {compress(n, args.depth)},"
          f" but send {int(bit(n))} versus {int(bit(k))}.")
    print(f"All bags through {args.limit} occurrences. Pass = no counterexample in this range.")
    checks = ("recover", "insert", "rename", "invariant", "keep")
    print(f"{'statistic':15}", " ".join(f"{h:>9}" for h in checks))
    for name, report in stats.items():
        bad = audit(args.names, args.limit, report)
        print(f"{name:15}", " ".join(f"{'fails' if h in bad else 'passes':>9}" for h in checks))
        if name == args.show:
            for h, failure in bad.items():
                print(f"  {h}: {failure}")
    if args.verify:
        verify()
        print("Checked the edit matrix, signed-weight controls and 2,624 companion pairs.")


if __name__ == "__main__":
    main()
