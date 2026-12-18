"""What a withheld reply, a missing comparison, and a zero price can reveal.

All offers here are simulated. No output is a claim about a person's motives.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb


CELLS = ((False, False), (True, False), (True, True), (False, True))
VALID = {x: "current" for x in CELLS}


def possibilities(h, k):
    """Enumerate anonymous binary replies. The k slots are selected in advance."""
    by_tally = defaultdict(set)
    for replies in product((False, True), repeat=h):
        by_tally[sum(replies)].add(replies[:k])
    return tuple(len(by_tally[t]) for t in range(h + 1))


def count(h, k, t):
    return sum(comb(k, j) for j in range(max(0, t - (h - k)), t + 1))


def gap(f):
    a, b, c, d = (f[cell] for cell in CELLS)
    return a - b + c - d


def thresholds(giving, personal, weight):
    return {(i, j): giving[i] + personal[j] + weight * (1 + (i and j))
            for i, j in CELLS}


def balance(prices, votes):
    return gap(prices) == 0 and all(votes[x] == (x[0] == x[1]) for x in CELLS)


def inquire(answer, round_number, receipts=VALID, sites=(False, True)):
    """Search only after both sites and every cell are authorized."""
    if any(i not in sites or receipts.get((i, j)) != "current" for i, j in CELLS):
        return "not permitted", []
    log = []

    def query(cell, price):
        vote = answer(cell, price)
        log.append((cell, price, vote))
        return vote

    lo, hi = {}, {}
    for x in CELLS:
        lo[x], hi[x] = Q(0), Q(2**round_number)
        for _ in range(2 * round_number):
            m = (lo[x] + hi[x]) / 2
            if query(x, m):
                lo[x] = m
            else:
                hi[x] = m

    a, b, c, d = CELLS
    prices = {a: lo[a], c: lo[c], d: hi[d],
              b: max(Q(0), lo[a] + lo[c] - hi[d])}
    votes = {x: query(x, prices[x]) for x in CELLS}
    return ("positive certificate" if balance(prices, votes) else "unresolved"), log


def verify():
    def require(test, *witness):
        if not test:
            raise AssertionError(witness)

    for h in range(11):
        for k in range(h + 1):
            actual = possibilities(h, k)
            require(actual == tuple(count(h, k, t) for t in range(h + 1)), h, k)
            require(max(actual) == actual[h // 2], h, k)

    def never(*args):
        raise AssertionError(("access before authorization", args))

    for x, case in product(CELLS, ("old", "helper-only", "imposed", None)):
        require(inquire(never, 3, {**VALID, x: case}) == ("not permitted", []), x)
    require(inquire(never, 3, sites=(False,)) == ("not permitted", []))

    for g0, g1, r0, r1, a in product(range(3), range(2), range(2), range(3), range(5)):
        alpha = Q(a, 8)
        t = thresholds((g0, g1), (r0, r1), alpha)
        require(gap(t) == alpha, t)
        for stage in range(7):
            verdict, log = inquire(lambda x, price: price <= t[x], stage)
            require(len(log) == 4 * (2 * stage + 1), stage)
            require(all(p >= 0 and v == (p <= t[x]) for x, p, v in log), log)
            if verdict == "positive certificate":
                require(alpha > 0, t, log)
            if max(t.values()) < 2**stage and alpha >= Q(4, 2**stage):
                require(verdict == "positive certificate", stage, t)

    weak = thresholds((0, 0), (0, 0), Q(1, 8))
    trial = [inquire(lambda x, p: p <= weak[x], stage) for stage in range(5)]
    require([v for v, _ in trial] == ["unresolved"] * 4 + ["positive certificate"], trial)
    require(sum(len(log) for _, log in trial) == 100)
    return True


if __name__ == "__main__":
    verify()
    for k in (1, 4, 6):
        sizes = possibilities(6, k)
        bits = (max(sizes) - 1).bit_length()
        unit = "bit" if bits == 1 else "bits"
        print(f"Six replies, {k} to reveal: {sizes} by tally, {bits} {unit} in the worst case")
    t = thresholds((0, 0), (0, 0), Q(1, 8))
    for stage in range(5):
        result, calls = inquire(lambda x, p: p <= t[x], stage)
        print(f"Stage {stage}: {result}, {len(calls)} price comparisons")
    for cell, price, accepted in calls[-4:]:
        print(cell, price, "accepted" if accepted else "declined")
