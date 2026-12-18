"""Identify the source of a bag of pairs. Counts are exact, not samples."""
from collections import Counter
from itertools import product
from math import isqrt
import argparse



def bit(n):
    if n < 0:
        raise ValueError("negative count")
    result = False
    while n > 1:
        n = isqrt(n)
        result = not result
    return result



def shared(source):
    return Counter({(a, a): k for a, k in source.items()})



def renewed(source):
    return Counter({(a, b): k * j for a, k in source.items() for b, j in source.items()})



def explain(pairs):
    """Return all compatible hypotheses, including *both* on a singleton."""
    if any(type(n) is not int or n <= 0 for n in pairs.values()):
        raise ValueError("expected strictly positive integer multiplicities")
    diagonal = Counter({a: k for (a, b), k in pairs.items() if a == b})
    if shared(diagonal) == pairs:
        yield "share", diagonal
    root = Counter({a: isqrt(k) for a, k in diagonal.items()})
    if renewed(root) == pairs:
        yield "renew", root



def infer(pairs, report, send=bit, limit=None):
    """Reject anomalies rather than silently dropping a crossed or extra pair."""
    solutions = [b for _, b in explain(pairs)
                 if (limit is None or sum(b.values()) <= limit) and send(sum(b.values())) == report]
    if not solutions:
        return None
    if any(s != solutions[0] for s in solutions):
        raise ValueError("insufficient report for this observation")
    return solutions[0]



def colour(transitions, m):
    """Construct two colours independently by propagation, not an orbit test."""
    adj = [[] for _ in transitions]
    for n in range(2, m + 1):
        v = transitions[n]
        adj[n].append(v)
        adj[v].append(n)
    out = [None] * len(adj)
    for seed in range(len(adj)):
        if out[seed] is not None:
            continue
        out[seed] = False
        todo = [seed]
        while todo:
            u = todo.pop()
            for v in adj[u]:
                if out[v] is None:
                    out[v] = not out[u]
                    todo.append(v)
                elif out[v] == out[u]:
                    return None
    return tuple(out)


def monitor(limit):
    """Least state count for this input bound; the colour table is offline."""
    if limit < 0:
        raise ValueError("negative bound")
    m = isqrt(limit)
    if m <= 1:
        return "constant", (0,), (False,)
    d = m + 1
    paint = colour([(n * n) % d for n in range(d)], m)
    if paint:
        return "clock", tuple(range(1, d)) + (0,), paint
    paint = colour([min(n * n, d) for n in range(d + 1)], m)
    if not paint:
        raise AssertionError("counter should always suffice")
    return "counter", tuple(range(1, d + 1)) + (d,), paint



def scan(machine, events):
    _, advance, paint = machine
    state = 0
    for _ in events:
        state = advance[state]
    return paint[state]



def has_odd_return(m):
    for start in range(2, m + 1):
        x = start
        for period in range(1, m + 2):
            x = x * x % (m + 1)
            if x == start:
                if period % 2:
                    return True
                break
    return False


def brute(m):
    """Enumerate all reachable unary machines up to relabelling and all bits."""
    for size in range(1, m + 3):
        for back in range(size):
            advance = tuple(range(1, size)) + (back,)
            states = [0]
            for _ in range(m * m):
                states.append(advance[states[-1]])
            for paint in product((False, True), repeat=size):
                if all(paint[states[n]] != paint[states[n*n]] for n in range(2, m+1)):
                    return size
    raise AssertionError("no monitor")


def verify():
    cases = 0

    def check(test, why):
        if not test:
            raise AssertionError(why)

    for limit in range(10):
        device = monitor(limit)
        send = lambda n: scan(device, range(n))
        for counts in product(range(limit + 1), repeat=3):
            n = sum(counts)
            if n > limit:
                continue
            bag = Counter({x: k for x, k in enumerate(counts) if k})
            # Enumerate actual repeated occurrences, including the empty source.
            values = list(bag.elements())
            for op, raw in [(shared, zip(values, values)), (renewed, product(values, repeat=2))]:
                pairs = Counter(raw)
                check(op(bag) == pairs, ("count", bag))
                check(infer(pairs, bit(n)) == bag, ("unbounded", bag))
                check(infer(pairs, send(n), send, limit) == bag, ("bounded", bag, limit))
                cases += 1
    for m in range(129):
        model = monitor(m * m)
        actual = len(model[1])
        expected = 1 if m <= 1 else m + 1 + has_odd_return(m)
        check(actual == expected, ("odd cycle", m))
        if m <= 9:
            check(actual == brute(m), ("enumeration", m))
        for n in range(2, m + 1):
            check(bit(n) != bit(n*n), ("bit", n))
            check(scan(model, range(n)) != scan(model, range(n*n)), ("stream", n, m))
    check(list(explain(Counter({(1, 2): 1, (2, 1): 1}))) == [], "anti-correlation")
    check(infer(Counter({(0, 0): 1}), True) is None, "wrong bit")
    check(len(list(explain(Counter({(0, 0): 1})))) == 2, "singleton")
    check(len(monitor(784)[1]) == 30, "odd cycle 7,20,23")
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("values", nargs="*", help="one name per occurrence")
    parser.add_argument("--policy", choices=("share", "renew"), default="renew")
    parser.add_argument("--limit", type=int, default=784, help="known source size bound")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.limit < len(args.values):
        parser.error("the source exceeds the declared bound")
    bag = Counter(args.values)
    pairs = (shared if args.policy == "share" else renewed)(bag)
    device = monitor(args.limit)
    print("Pair counts:", dict(pairs))
    print("Explanations before the bit:", [(p, dict(b)) for p, b in explain(pairs)])
    print("Unbounded source bit:", int(bit(len(args.values))))
    report = scan(device, args.values)
    print(f"Bound {args.limit}: {device[0]} with {len(device[1])} states, sends {int(report)}")
    recovered = infer(pairs, report, lambda n: scan(device, range(n)), args.limit)
    print("Recovered:", dict(recovered) if recovered is not None else "anomaly")
    if args.verify:
        print(f"Verified {verify()} exact producer observations, plus state and anomaly controls.")


if __name__ == "__main__":
    main()
