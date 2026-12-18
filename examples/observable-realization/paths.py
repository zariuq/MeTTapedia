"""What can two observers recover from a batch of open requests?"""

import argparse
from collections import Counter
from itertools import product
from math import comb, prod


def masks(bits):
    """Enumerate all subsets of an arbitrary finite bit mask."""
    s = bits
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & bits


def members(bits):
    return [i for i in range(bits.bit_length()) if bits & (1 << i)]


def allowed(batch, resolved):
    # All pending paths must be resolved. Repetitions are unobservable.
    return batch & ~resolved == 0


class View:
    """One resolution grouping with named withdrawals. Keys are mixed radix."""

    def __init__(self, names, cancellable):
        blocks = {}
        for i, group in enumerate(names):
            blocks[group] = blocks.get(group, 0) | (1 << i)
        self.domain = (1 << len(names)) - 1
        self.check(cancellable)
        self.cancel = cancellable
        self.groups = tuple(blocks.values())
        self.cells = []
        for group in self.groups:
            fixed = group & ~cancellable
            movable = members(group & cancellable)
            radix = (1 << len(movable)) + bool(fixed)
            self.cells.append((fixed, movable, radix))
        self.states = prod(radix for _, _, radix in self.cells)

    def check(self, mask):
        if not 0 <= mask <= self.domain:
            raise ValueError("name outside the board")

    def record(self, batch):
        self.check(batch)
        key = 0
        for fixed, movable, radix in self.cells:
            if batch & fixed:
                digit = radix - 1
            else:
                digit = sum(((batch >> i) & 1) << j for j, i in enumerate(movable))
            key = radix * key + digit
        return key

    def representative(self, key):
        """One equivalent batch, not a reconstruction of the submitted one."""
        if not 0 <= key < self.states:
            raise ValueError("key outside this view")
        batch = 0
        for fixed, movable, radix in reversed(self.cells):
            key, digit = divmod(key, radix)
            if fixed and digit == radix - 1:
                batch |= fixed
            else:
                batch |= sum(((digit >> j) & 1) << i for j, i in enumerate(movable))
        return batch

    def edit(self, key, add=0, drop=0):
        self.check(add)
        if drop & ~self.cancel:
            raise ValueError("withdrawal not authorized")
        return self.record((self.representative(key) | add) & ~drop)

    def obstruction(self, other):
        """If transfer is impossible, return two indistinguishable old inputs."""
        if other.domain != self.domain:
            raise ValueError("different request domains")
        for group in self.groups:
            for i in members(group & ~self.cancel):
                p = 1 << i
                new = next(g for g in other.groups if p & g)
                exposed = (group & ~p) if p & other.cancel else (group & ~new)
                if exposed:
                    return p, p | (exposed & -exposed)
        return None

    def transfer(self, key, other):
        if self.obstruction(other) is not None:
            raise ValueError("need the original batch or supplementary evidence")
        return other.record(self.representative(key))


def axes(rows, cols):
    return (View([p // cols for p in range(rows * cols)], 0),
            View([p % cols for p in range(rows * cols)], 0))


def rectangle(u, v, batch):
    return u.representative(u.record(batch)) & v.representative(v.record(batch))


def reports(rows, cols):
    return 1 + ((1 << rows) - 1) * ((1 << cols) - 1)


def full(rows, cols):
    """Inclusion-exclusion on missing rows; require each column nonempty."""
    return sum((-1)**i * comb(rows, i) * ((1 << (rows-i)) - 1)**cols
               for i in range(rows+1))


def observed(view, batch):
    """Explicit test table, without consulting the compressed representation."""
    questions = [sum(block for j, block in enumerate(view.groups) if mask & (1 << j))
                 for mask in range(1 << len(view.groups))]
    return tuple(allowed(batch & ~drop, test)
                 for drop in masks(view.cancel) for test in questions)


def check_views(n):
    raw = range(1 << n)
    views = {}
    for names in product(range(max(n, 1)), repeat=n):
        for k in raw:
            v = View(names, k)
            views[v.groups, k] = v
    for v in views.values():
        table = {}
        for batch in raw:
            code = v.record(batch)
            answer = observed(v, batch)
            assert table.setdefault(code, answer) == answer
            assert v.record(v.representative(code)) == code
            for b in raw:
                assert v.edit(code, add=b) == v.record(batch | b)
            for d in masks(v.cancel):
                assert v.edit(code, drop=d) == v.record(batch & ~d)
        assert v.states == len(table) == len(set(table.values()))
        for w in views.values():
            failure = v.obstruction(w)
            if failure is not None:
                x, y = failure
                assert v.record(x) == v.record(y) and w.record(x) != w.record(y)
            else:
                assert all(v.transfer(v.record(b), w) == w.record(b) for b in raw)
    return len(views)**2


def check_board(r, c):
    u, v = axes(r, c)
    freq = Counter()
    for b in masks(u.domain):
        pair = u.record(b), v.record(b)
        freq[pair] += 1
        hull = rectangle(u, v, b)
        assert not b & ~hull
        assert pair == (u.record(hull), v.record(hull))
    assert len(freq) == reports(r, c)
    assert max(freq.values()) == full(r, c) == freq[u.record(u.domain), v.record(v.domain)]
    if r*c <= 9:
        records = {b: (u.record(b), v.record(b)) for b in masks(u.domain)}
        for test in records:
            table = {}
            consistent = all(table.setdefault(key, allowed(b, test)) == allowed(b, test)
                             for b, key in records.items())
            assert consistent == (test == rectangle(u, v, test))
    return sum(freq.values())


def verify():
    cases = sum(check_views(n) for n in range(4))
    boards = sum(check_board(r, c) for r in range(1, 5) for c in range(1, 5))
    v = View([p // 3 for p in range(12)], sum(1 << p for p in range(12) if p % 3 < 2))
    assert len({v.record(b) for b in masks(v.domain)}) == v.states == 625
    assert all((full(d, d) - 1).bit_length() == d*d for d in range(4, 33))
    return cases, boards


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, nargs=2, default=(4, 3), metavar=("ROWS", "COLS"))
    parser.add_argument("--cancellable", type=int, help="first k names per row; default all but last")
    parser.add_argument("--batch", type=int, nargs="*", help="cell numbers in row-major order, from 0")
    parser.add_argument("--drop", type=int, nargs="*", default=[])
    parser.add_argument("--test", type=int, nargs="*", help="accepted cells, default main diagonal")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    r, c = args.size
    k = c-1 if args.cancellable is None else args.cancellable
    if not (1 <= r <= 32 and 1 <= c <= 32 and 0 <= k <= c):
        parser.error("use dimensions 1 to 32 and 0 to COLS cancellable names per row")

    def as_mask(ids):
        if any(not 0 <= i < r*c for i in ids):
            parser.error("cell number out of range")
        return sum(1 << i for i in set(ids))

    diagonal = [i*c+i for i in range(min(r, c))]
    batch = as_mask(diagonal if args.batch is None else args.batch)
    test = as_mask(diagonal if args.test is None else args.test)
    drop = as_mask(args.drop)
    rights = as_mask([p for p in range(r*c) if p % c < k])
    if drop & ~rights:
        parser.error("withdrawal not authorized for that name")
    if args.check:
        cases, boards = verify()
        print(f"Checked {cases} transfers and {boards} boards")
    grouped = View([p // c for p in range(r*c)], rights)
    key = grouped.edit(grouped.record(batch), drop=drop)
    current = batch & ~drop
    assert key == grouped.record(current)
    print(f"Batch after withdrawal: {members(current)}")
    print(f"Row observer: stable key {key}, {grouped.states} states vs {1 << (r*c)} batches")
    individual = View(range(r*c), 0)
    conflict = grouped.obstruction(individual)
    if conflict:
        print("Cannot upgrade all keys to individual reports; example:", *map(members, conflict))
    else:
        print("Individual report can be recovered:", grouped.transfer(key, individual))
    # A separate comparison. These reports come from the authoritative batch.
    u, v = axes(r, c)
    print(f"Without withdrawals: rows and columns together need {reports(r,c)} states")
    print("Maximum compatible boards:", full(r, c))
    print("Extra bits for any later question:", (full(r, c)-1).bit_length())
    print("Extra bits if this question is known:", int(test != rectangle(u, v, test)))
    print("All pending paths resolved?", allowed(current, test))


if __name__ == "__main__":
    main()
