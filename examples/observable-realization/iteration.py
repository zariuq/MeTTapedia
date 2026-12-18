"""Find the smallest finite machine separating two lengths or a zero-phase limit."""
import argparse
from itertools import product
from math import factorial, lcm


# None denotes the coherent limit that saturates every counter and
# returns to phase zero on every clock. It is not a timeout.
def period(states):
    return lcm(*range(1, states + 1))


def width(states):
    return max(0, states - 1) + period(states)


def compress(length, states):
    """Least replacement length valid for *all* machines of this size or smaller."""
    cap = max(0, states - 1)
    if length is None:
        return period(states) if cap else 0
    if length < cap:
        return length
    return cap + (length - cap) % period(states)


def separate(left, right, budget):
    for size in range(1, budget + 1):
        cap = size - 1
        a = cap if left is None else min(left, cap)
        b = cap if right is None else min(right, cap)
        if a != b:
            return "counter", size, a, b
        a = 0 if left is None else left % size
        b = 0 if right is None else right % size
        if a != b:
            return "clock", size, a, b
    return None


def execute(table, length):
    """Run from state zero. A visited-state table skips only proven cycles."""
    state = 0
    history = []
    first = {}
    while length != len(history) and state not in first:
        first[state] = len(history)
        history.append(state)
        state = table[state]
    if length == len(history):
        return state
    start = first[state]
    cycle = len(history) - start
    if length is None:
        # First point on this orbit at a multiple of the cycle length.
        return history[start + (-start % cycle)]
    return history[start + ((length - start) % cycle)]


def instrument(kind, size):
    if kind == "counter":
        return tuple(min(i + 1, size - 1) for i in range(size))
    if kind == "clock":
        return tuple((i + 1) % size for i in range(size))
    raise ValueError(f"unknown instrument: {kind}")


def verify():
    """Exhaustive in machines through size five. Lengths are a finite control."""
    lengths = [*range(129), None]
    signatures = {n: bytearray() for n in lengths}
    # Ordinary simulation, including every choice of starting state.
    # The last column uses the independent factorial power construction.
    tested = 0
    first_separation = {}
    for d in range(1, 6):
        for table in product(range(d), repeat=d):
            for seed in range(d):
                state = seed
                for n in range(129):
                    signatures[n].append(state)
                    if n == factorial(d):
                        signatures[None].append(state)
                    state = table[state]
                tested += 1
        groups = {n: bytes(sig) for n, sig in signatures.items()}
        if len(set(groups.values())) != width(d):
            raise AssertionError(("width", d))
        for n in lengths:
            k = compress(n, d)
            if groups[n] != groups[k] or any(groups[n] == groups[j] for j in range(k)):
                raise AssertionError(("not least", d, n, k))
            for other in lengths:
                test = separate(n, other, d)
                if (test is None) != (groups[n] == groups[other]):
                    raise AssertionError(("agreement", d, n, other))
                if test is None:
                    continue
                kind, cost, a, b = test
                if cost != first_separation.setdefault((n, other), d):
                    raise AssertionError(("not minimal", test))
                t = instrument(kind, cost)
                if (execute(t, n), execute(t, other)) != (a, b) or a == b:
                    raise AssertionError(("prediction", test))
    return tested


def count(value):
    n = int(value)
    if n < 0:
        raise argparse.ArgumentTypeError("expected a nonnegative integer")
    return n


def hypothesis(value):
    return None if value == "omega" else count(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=hypothesis, help="count or omega")
    parser.add_argument("right", type=hypothesis, help="count or omega")
    parser.add_argument("--states", type=count, default=5, help="maximum allowed states")
    parser.add_argument("--verify", action="store_true", help="also check all machines through five states")
    args = parser.parse_args()
    left, right, d = args.left, args.right, args.states
    print(f"At most {d} states: {width(d)} distinguishable lengths")
    print("Shortest representatives:", compress(left, d), compress(right, d))
    test = separate(left, right, d)
    if test is None:
        print("No separation within this state budget.")
    else:
        kind, cost, a, b = test
        table = instrument(kind, cost)
        actual = execute(table, left), execute(table, right)
        if actual != (a, b):
            raise AssertionError(("prediction failed", test, actual))
        print(f"Smallest separator: {kind} with {cost} states")
        print("Start at 0; next-state table:", table)
        print(f"Observed states: {a} versus {b}")
    if args.verify:
        print(f"Checked {verify()} pointed machines, lengths 0–128 and omega.")


if __name__ == "__main__":
    main()
