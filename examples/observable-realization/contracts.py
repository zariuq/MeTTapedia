"""Exact finite oracles and competing aggregate implementations.

A consumer receives a histogram, never a deduplicated answer stream.
Edges and providers may repeat. Named provider zero is represented by -1.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from experiment import histogram, lcp, raw_pairs


def pattern(row, pinned):
    ids = {}
    return tuple(-1 if pinned and x == 0 else ids.setdefault(x, len(ids)) for x in row)


def patterns(n, arity, pinned):
    """Generate restricted growth words. Track orbit cardinality as we descend."""
    def visit(prefix, used, size):
        if len(prefix) == arity:
            yield prefix, size
            return
        for i in range(-int(pinned), used):
            yield from visit(prefix + (i,), used, size)
        left = n - pinned - used
        if left:
            yield from visit(prefix + (used,), used+1, size*left)
    yield from visit((), 0, 1)


def ground(weights, pinned, arity=4):
    result = Counter()
    for xs in product(range(len(weights)), repeat=arity):
        mass = 1
        for x in xs:
            mass *= weights[x]
        result[pattern(xs, pinned)] += mass
    return +result


def direct(n, pinned, arity=4):
    return dict(patterns(n, arity, pinned))


def moments(weights, arity):
    return [sum(w**r for w in weights) for r in range(1, arity+1)]


def lifted(n, pinned, zero, sums):
    """An injective sum over distinct free names, by diagonal subtraction.

    A block of m equal positions contributes w^m. A fresh block may
    choose any name except each of the already distinct previous names.
    """
    @lru_cache(None)
    def distinct(blocks):
        if not blocks:
            return 1
        r, *rest = blocks
        mass = (sums[r-1] - (zero**r if pinned else 0)) * distinct(tuple(rest))
        for i in range(len(rest)):
            merged = rest.copy()
            merged[i] += r
            mass -= distinct(tuple(sorted(merged)))
        return mass

    out = {}
    for key, _ in patterns(n, len(sums), pinned):
        counts = Counter(key)
        charge = zero**counts.pop(-1, 0)
        mass = charge * distinct(tuple(sorted(counts.values())))
        if mass:
            out[key] = mass
    distinct.cache_clear()
    return out


class Population:
    """A unit-weight background, with explicitly retained exceptions."""

    def __init__(self, n, arity=4):
        self.n = n
        self.exceptions = {}
        self.sums = [n] * arity

    def change(self, i, w):
        if not 0 <= i < self.n or w < 0:
            raise ValueError("invalid provider or weight")
        old = self.exceptions.get(i, 1)
        if w == 1:
            self.exceptions.pop(i, None)
        else:
            self.exceptions[i] = w
        for r in range(1, len(self.sums)+1):
            self.sums[r-1] += w**r - old**r

    def query(self, pinned):
        if not self.exceptions:
            return direct(self.n, pinned, len(self.sums))
        return lifted(self.n, pinned, self.exceptions.get(0, 1), self.sums)


def hist_ground(k, d):
    out = [0] * (k+1)
    for x, y in raw_pairs(k, d):
        out[lcp(x,y,k)] += 1
    return out


def hist_scan(k, d):
    """Stop at a mismatch. Pay the number of unvisited completions."""
    out = [0] * (k+1)
    alive = 1
    for i in range(k):
        if i >= d:
            out[i] = 2*alive * 4**(k-i-1)
        alive *= 2
    out[k] = alive
    return out


def hist_memo(k, d):
    @lru_cache(None)
    def count(i):
        if i == k:
            return (1,)
        tail = tuple(2*m for m in count(i+1))
        return ((0 if i < d else sum(tail)),) + tail
    result = list(count(0))
    count.cache_clear()
    return result


def encounter(graph, allowed, start):
    """A three-hop query: return to start via an allowed intermediate.
    Preserve every multiplicity, including repeated last hops."""
    for x in graph[start]:
        for y in graph[x]:
            if y in allowed:
                for z in graph[y]:
                    if z == start:
                        yield x, y, z


def focused(graph, allowed, start):
    """Drive from the last obligation. Test before binding the intermediate."""
    closes = {y: graph[y].count(start) for y in allowed}
    return sum(closes.get(y,0) for x in graph[start] for y in graph[x])


def memo_walk(graph, allowed, start):
    @lru_cache(None)
    def finish(y):
        return graph[y].count(start) if y in allowed else 0
    return sum(finish(y) for x in graph[start] for y in graph[x])


def contract_edges(graph, allowed, start):
    first = Counter(graph[start])
    last = {y: graph[y].count(start) for y in allowed}
    return sum(m * last.get(y,0) for x,m in first.items() for y in graph[x])
