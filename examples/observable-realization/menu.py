"""Identify a mixture of Share and Fresh from exact ordered-pair counts."""

import argparse
from collections import Counter
from itertools import product
import json
from math import isqrt


def histogram(bag, shared, fresh):
    """Contract label multiplicities directly, without listing the pairs."""
    counts = Counter({(x, x): shared * n for x, n in bag.items() if shared and n})
    if fresh:
        for x, nx in bag.items():
            for y, ny in bag.items():
                counts[x, y] += fresh * nx * ny
    return counts


def infer(menu_size, counts):
    """Return (share count, fresh count, bag) or raise for unsupported data."""
    if type(menu_size) is not int or menu_size <= 0:
        raise ValueError("the menu must have a known positive integer size")
    col = Counter()
    for (x, _), n in counts.items():
        if type(n) is not int or n <= 0:
            raise ValueError("provide positive integer counts; omit zero cells")
        col[x] += n
    if len(col) < 2:
        raise ValueError("this test needs two distinct first-column labels")

    x, y = tuple(col)[:2]
    total = col.total()
    renewed, rem = divmod(counts.get((x, y), 0) * total**2, col[x] * col[y])
    shared = total - renewed
    if rem or shared < 0:
        raise ValueError("inconsistent off-diagonal count")
    disc = shared**2 + 4 * menu_size * renewed
    root = isqrt(disc)
    size, rem = divmod(shared + root, 2 * menu_size)
    if root**2 != disc or rem or size <= 0:
        raise ValueError("the inferred population size is not a positive integer")

    s = shared // size
    r = renewed // size**2
    bag = Counter({a: n * size // total for a, n in col.items()})
    if (s + r != menu_size or bag.total() != size
            or histogram(bag, s, r) != counts):
        raise ValueError("regenerated pairs do not match the data")
    return s, r, bag


def check_small_histograms():
    """Compare acceptance and rejection with the entire bounded image."""
    cells = tuple(product("AB", repeat=2))
    for size in range(1, 6):
        images = {}
        # A present label occurs at least as often in its diagonal cell
        # as in the input, so a cell bound of five also bounds both inputs.
        for s in range(size + 1):
            for a, b in product(range(1, 6), repeat=2):
                values = "A"*a + "B"*b
                ground = Counter((x, x) for _ in range(s) for x in values)
                for _ in range(size - s):
                    ground.update(product(values, repeat=2))
                key = tuple(ground[p] for p in cells)
                assert key not in images
                images[key] = (s, size - s, Counter(values))
        for raw in product(range(6), repeat=4):
            observed = Counter({p: n for p, n in zip(cells, raw) if n})
            if raw in images:
                assert infer(size, observed) == images[raw]
            else:
                reject(size, observed)


def verify():
    check_small_histograms()
    cases = 0
    for ns in product(range(5), repeat=3):
        data = Counter({x: n for x, n in enumerate(ns) if n})
        values = list(data.elements())
        for size in range(1, 6):
            for fresh in range(size + 1):
                shared = size - fresh
                rows = Counter()
                for _ in range(shared):
                    rows.update((x, x) for x in values)
                for _ in range(fresh):
                    rows.update(product(values, repeat=2))
                if rows != histogram(data, shared, fresh):
                    raise AssertionError((data, shared, fresh))
                if len(data) >= 2:
                    if infer(size, rows) != (shared, fresh, data):
                        raise AssertionError(rows)
                else:
                    reject(size, rows)
                cases += 1
    reject(3, Counter({(0, 1): 1}))
    reject(3, Counter({(0, 0): 8, (0, 1): 2, (1, 1): 5}))
    reject(3, Counter({(0, 0): -1, (1, 1): 3}))
    reject(0, Counter({(0, 0): 1, (1, 1): 1}))
    data = Counter({0: 10**12, 1: 2 * 10**12})
    if infer(3, histogram(data, 2, 1)) != (2, 1, data):
        raise AssertionError("large exact counts")
    return cases


def reject(size, rows):
    try:
        infer(size, rows)
    except ValueError:
        return
    raise AssertionError(("should have refused", size, rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--menu-size", type=int, default=3)
    parser.add_argument("--rows", default='[["red","red",8],["red","blue",2],'
                        '["blue","red",2],["blue","blue",3]]',
                        help="JSON list of [first label, second label, count] cells")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        print(f"{verify()} explicit comparisons passed")
    try:
        table = json.loads(args.rows)
        if not isinstance(table, list):
            raise ValueError("expected a list of cells")
        counts = Counter()
        for cell in table:
            if not isinstance(cell, list) or len(cell) != 3:
                raise ValueError("expected [first label, second label, count]")
            x, y, n = cell
            if not isinstance(x, str) or not isinstance(y, str):
                raise ValueError("use string labels")
            if type(n) is not int or n <= 0:
                raise ValueError("counts must be positive integers")
            counts[x, y] += n
        s, r, data = infer(args.menu_size, counts)
    except ValueError as exc:
        parser.error(str(exc))
    print("Pairs:", counts.total())
    print("Operand:", dict(data))
    print("Menu:", {"Share": s, "Fresh": r})


if __name__ == "__main__":
    main()
