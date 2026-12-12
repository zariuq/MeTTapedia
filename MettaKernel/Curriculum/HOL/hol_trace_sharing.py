#!/usr/bin/env python3
"""Measure a chronological primitive-proof DAG using its two-parent edge file and root bitset.

Each input record is a pair of little-endian signed int32 parent addresses
with -1 for an empty slot. The root bitset is LSB first. A tree expansion
recursively executes each cited occurrence. Its size lower bound is computed
with downward-rounded integers, without expanding the tree.
"""
import argparse
from array import array
import json
import mmap
from pathlib import Path
import struct


def live_addresses(bits):
    for byte_index, mask in enumerate(bits):
        while mask:
            low = mask & -mask
            yield 8 * byte_index + low.bit_length() - 1
            mask ^= low


def exact_tree_size(edges, bits, root, ranks, last_use):
    """Evaluate the tree-size recurrence exactly and discard each value at its last citation."""
    cache = {}
    peak = 0
    for row, addr in enumerate(live_addresses(bits)):
        parents = [p for p in struct.unpack_from("<ii", edges, 8 * addr) if p >= 0]
        cache[addr] = 1 + sum(cache[p] for p in parents)
        peak = max(peak, len(cache))
        for p in set(parents):
            slot, j = divmod(p, 8)
            ordinal = ranks[slot] + (bits[slot] & ((1 << j) - 1)).bit_count()
            if last_use[ordinal] == row:
                del cache[p]
    if set(cache) != {root}:
        raise ValueError("unexpected retained proof nodes")
    return cache[root], peak


def measure(edges, bits, root, exact_tree=False):
    record = struct.Struct("<ii")
    n, rem = divmod(len(edges), record.size)
    if rem or not 0 <= root < n or len(bits) != (n + 7) // 8:
        raise ValueError("invalid graph or root dimensions")
    if not bits[root // 8] & (1 << (root % 8)):
        raise ValueError("root absent from bitset")

    # One rank per byte gives constant-time lookup in dense arrays of live rows.
    ranks = array("I")
    rows = 0
    for byte in bits:
        ranks.append(rows)
        rows += byte.bit_count()
    if rows > 0xffffffff:
        raise ValueError("the edge format supports only 32-bit addresses")
    depth, mantissa, shift, uses, last_use = [array("I", [0]) * rows for _ in range(5)]
    parents = 0
    for row, addr in enumerate(live_addresses(bits)):
        if addr >= n:
            raise ValueError("out-of-range bit in final byte")
        earlier = []
        for p in record.unpack_from(edges, record.size * addr):
            if p == -1:
                continue
            q, j = divmod(p, 8)
            if p < 0 or p >= addr or not bits[q] & (1 << j):
                raise ValueError(f"unavailable dependency {p} at {addr}")
            i = ranks[q] + (bits[q] & ((1 << j) - 1)).bit_count()
            uses[i] += 1
            last_use[i] = row
            earlier.append(i)
        parents += len(earlier)
        depth[row] = 1 + max((depth[i] for i in earlier), default=0)
        exponent = max((shift[i] for i in earlier), default=0)
        # Round every addend down, including the one entry for this node.
        m = (1 >> exponent) + sum(mantissa[i] >> (exponent - shift[i]) for i in earlier)
        discard = max(0, m.bit_length() - 32)
        mantissa[row], shift[row] = m >> discard, exponent + discard

    r = ranks[root // 8] + (bits[root // 8] & ((1 << (root % 8)) - 1)).bit_count()
    if uses[r] or uses.count(0) != 1:
        raise ValueError("bitset includes nodes outside the selected root's closure")
    expires = array("I", [0]) * rows
    for i, t in enumerate(last_use):
        if i != r:
            expires[t] += 1
    alive = peak = 0
    for ending in expires:
        alive += 1
        peak = max(peak, alive)
        alive -= ending
    if alive != 1:
        raise ValueError("root liveness mismatch")
    result = dict(proof_nodes=rows, premise_occurrences=parents, depth=depth[r],
                reused_nodes=sum(k > 1 for k in uses), max_uses=max(uses),
                peak_live_handles_in_trace_order=peak, tree_lower_mantissa=mantissa[r],
                tree_lower_shift=shift[r], tree_at_least_power_of_two=shift[r]+mantissa[r].bit_length()-1)
    if exact_tree:
        exact, observed_peak = exact_tree_size(edges, bits, root, ranks, last_use)
        if exact < mantissa[r] << shift[r] or observed_peak != peak:
            raise ValueError("exact accounting disagrees with the bound or the liveness calculation")
        result["tree_size_bits"] = exact.bit_length()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("edges", type=Path)
    parser.add_argument("bitset", type=Path)
    parser.add_argument("root", type=int)
    parser.add_argument("--exact-tree", action="store_true", help="also calculate the exact tree size by last-use replay")
    args = parser.parse_args()
    with args.edges.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as edges:
        print(json.dumps(measure(edges, args.bitset.read_bytes(), args.root, args.exact_tree), indent=2))


if __name__ == "__main__":
    main()
