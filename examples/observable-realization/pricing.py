"""Streaming binary payoff edits. Price is numerator over 2**(k-d).

Entry i < k pays at the first mismatch after i agreements. The last
entry pays at the cutoff. The bit string is consumed once and belongs
to each implementation; no initial array is supplied for free.
"""
from itertools import product
from time import process_time_ns
import argparse
import random
import tracemalloc

from experiment import raw_pairs, lcp


class Digits:
    """Direct positional formula with an editable digit per depth."""
    def __init__(self, k, bits):
        self.row = bytearray(48+b for b in bits)

    def flip(self, i):
        self.row[i] ^= 1

    def price(self, d):
        return int(self.row[d:-1] or b"0", 2) + (self.row[-1]-48)


class Cache(Digits):
    """Ordinary memoization. An edit affects only queries starting at or before i."""
    def __init__(self, k, bits):
        super().__init__(k,bits)
        self.memo = {}

    def flip(self, i):
        super().flip(i)
        for key in list(self.memo):
            if key <= i:
                del self.memo[key]

    def price(self, d):
        if d not in self.memo:
            self.memo[d] = super().price(d)
        return self.memo[d]


class Packed:
    """A contiguous binary integer. Updates still copy limbs in CPython."""
    def __init__(self, k, bits):
        self.k = k
        bits = iter(bits)
        # Fill bytes from low bit to high in each successive group.
        buf = bytearray((k+7)//8)
        for i in range(k):
            j = k-1-i
            buf[j//8] |= next(bits) << (j%8)
        self.word = int.from_bytes(buf,"little")
        self.last = next(bits)

    def flip(self, i):
        if i == self.k:
            self.last ^= 1
        else:
            self.word ^= 1 << (self.k-i-1)

    def price(self, d):
        return (self.word & ((1 << (self.k-d))-1)) + self.last


class Blocks:
    """Mutable packed bytes; reconstruct only the requested suffix."""
    def __init__(self, k, bits):
        self.k = k
        bits = iter(bits)
        self.buf = bytearray((k+7)//8)
        for i in range(k):
            j = k-1-i
            self.buf[j//8] |= next(bits) << (j%8)
        self.last = next(bits)

    def flip(self, i):
        if i == self.k:
            self.last ^= 1
        else:
            j = self.k-i-1
            self.buf[j//8] ^= 1 << (j%8)

    def price(self, d):
        width = self.k-d
        data = int.from_bytes(self.buf[:(width+7)//8],"little")
        return (data & ((1 << width)-1)) + self.last


METHODS = {cls.__name__:cls for cls in (Digits,Cache,Packed,Blocks)}


def verify():
    for k in range(6):
        for bits in product(range(2),repeat=k+1):
            for d in range(k+1):
                total = sum(bits[lcp(x,y,k)] for x,y in raw_pairs(k,d))
                for cls in METHODS.values():
                    rep = cls(k,bits)
                    if (rep.price(d) << k) != total:
                        raise AssertionError((k,d,bits,rep))
    for k in (0,1,7,8,9,16,63,64,65,123):
        rng = random.Random(31)
        data = [rng.randrange(2) for _ in range(k+1)]
        reps = [cls(k,data) for cls in METHODS.values()]
        for _ in range(120):
            i, d = rng.randrange(k+1), rng.randrange(k+1)
            data[i] ^= 1
            for rep in reps:
                rep.flip(i)
                expected = sum(data[j] << (k-1-j) for j in range(d,k)) + data[-1]
                if rep.price(d) != expected:
                    raise AssertionError((k,d,i,rep))

def replay(cls, k, queries, memory):
    rng = random.Random(538)
    if memory:
        tracemalloc.start()
    start = process_time_ns()
    model = cls(k,(rng.getrandbits(1) for _ in range(k+1)))
    ready = process_time_ns()
    digest = 0
    for _ in range(queries):
        model.flip(rng.randrange(k+1))
        digest ^= hash(model.price(rng.randrange(k+1)))
    end = process_time_ns()
    peak = tracemalloc.get_traced_memory()[1] if memory else "-"
    print(digest,peak,ready-start,end-ready)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--method", choices=METHODS)
    parser.add_argument("--k", type=int, default=32768)
    parser.add_argument("--queries", type=int, default=4096)
    parser.add_argument("--memory", action="store_true")
    args = parser.parse_args()
    if args.method:
        replay(METHODS[args.method],args.k,args.queries,args.memory)
    else:
        verify()
        print("Exact bit prices and live edits passed")
