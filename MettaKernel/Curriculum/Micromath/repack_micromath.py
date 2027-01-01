"""Reallocate native Micromath theorem slots without changing proof occurrences."""

import argparse
import hashlib
import heapq
import json
import struct
from collections import Counter, defaultdict
from pathlib import Path


ARITY = (0, 1, 5, 3, 3, 2, 5, 5)
OPAQUE, SUB1, SUB2 = 1, 6, 7
HOT_SLOTS = 128
SLOT_BYTES = 32


def read_proof(data):
    header = data[:8]
    if header not in (b'MLPROOF\1', b'MiPROOF\1'):
        raise ValueError('bad proof header')
    pos = 8
    steps = []
    while pos < len(data):
        op = data[pos]
        pos += 1
        if op == 0:
            if pos != len(data):
                raise ValueError('trailing proof bytes')
            return header, steps
        if op >= len(ARITY):
            raise ValueError('bad opcode')
        args = []
        for _ in range(ARITY[op]):
            value = 0
            for shift in range(0, 70, 7):
                if pos == len(data):
                    raise ValueError('truncated operand')
                byte = data[pos]
                pos += 1
                if shift == 63 and byte > 1:
                    raise ValueError('overflowing operand')
                value |= (byte & 127) << shift
                if byte < 128:
                    break
            args.append(value)
        steps.append((op, tuple(args)))
    raise ValueError('missing END')


def varint(value):
    out = bytearray()
    while value >= 128:
        out.append((value & 127) | 128)
        value >>= 7
    out.append(value)
    return out


def write_proof(header, steps):
    out = bytearray(header)
    for op, args in steps:
        out.append(op)
        for arg in args:
            out.extend(varint(arg))
    out.append(0)
    return bytes(out)


def proof_occurrences(steps, restore_slot=None):
    """Resolve every input to the initial slot or the earlier producing step."""
    if restore_slot is None:
        restore_slot = {}
    active = {}
    for i, (op, args) in enumerate(steps):
        if op == OPAQUE:
            yield op, args, ()
            continue
        if op in (SUB1, SUB2):
            parents = tuple(active.get(s, -1 - restore_slot.get(s, s)) for s in args[:-1])
            yield op, (), parents
        else:
            yield op, args[:-1], ()
        active[args[-1]] = i


def schedule_input(snapshot, source):
    """Make default reads explicit for the 32-bit Four Colour producers.

    The compiler can read the first unused slot before writing it. Stock
    reads four zeroes there. A scheduler needs an actual producer for
    each such premise. The one projection precedes every original step,
    so a later write still replaces it. Return None outside this fragment.
    """
    header, steps = read_proof(source)
    if header != b'MiPROOF\1' or len(snapshot) < 56 or snapshot[:8] != b'MiMATH\0\4':
        return None
    frontier, count = struct.unpack_from('<QQ', snapshot, 8)
    if not frontier or count > (len(snapshot) - 56) // SLOT_BYTES:
        raise ValueError('bad snapshot counts')
    if max(frontier, count) >= 1 << 32 or any(max(args) >= 1 << 32 for _, args in steps):
        return None
    missing = {-1 - p for _, _, parents in proof_occurrences(steps) for p in parents if p < -count}
    if not missing:
        return source
    if missing != {count}:
        return None
    # PROJ1(0, 0) produces (0, 0, 0, 0). REFL(0) produces (0, 0, 0, 1).
    return header + bytes([3, 0, 0]) + bytes(varint(count)) + source[len(header):]


class FreeCapacity:
    """Range minimum and interval reservation for the one-byte slot bank."""

    def __init__(self, length):
        self.size = 1 << (length - 1).bit_length()
        self.free = [HOT_SLOTS] * (2 * self.size)
        self.shift = [0] * (2 * self.size)

    def _range(self, start, end, amount, node, left, right):
        if end <= left or right <= start:
            return HOT_SLOTS
        if start <= left and right <= end:
            self.free[node] += amount
            self.shift[node] += amount
            return self.free[node]
        mid = (left + right) // 2
        before = self._range(start, end, amount, node * 2, left, mid)
        after = self._range(start, end, amount, node * 2 + 1, mid, right)
        self.free[node] = self.shift[node] + min(self.free[node * 2], self.free[node * 2 + 1])
        return self.shift[node] + min(before, after)

    def reserve(self, start, end):
        if start >= end:
            return True
        if self._range(start, end, 0, 1, 0, self.size) <= 0:
            return False
        self._range(start, end, -1, 1, 0, self.size)
        return True


def allocate(occurrences, relocate, weighted):
    uses = Counter()
    lasts = {}
    releases = defaultdict(list)
    for i, (_, _, parents) in enumerate(occurrences):
        for parent in parents:
            uses[parent] += 1
            lasts[parent] = i
    place = {v: relocate.get(-1 - v, -1 - v) for v in lasts if v < 0}
    pinned = set(place.values())
    for occurrence, end in lasts.items():
        releases[end].append(occurrence)

    selected = set()
    if weighted:
        capacity = FreeCapacity(len(occurrences) + 1)
        for v, slot in place.items():
            if slot < HOT_SLOTS and not capacity.reserve(0, lasts[v]):
                raise ValueError('inconsistent initial slot binding')
        live = sorted(
            (i for i, (op, _, _) in enumerate(occurrences) if op != OPAQUE),
            key=lambda i: (-uses[i], max(lasts.get(i, i + 1) - i, 1), i),
        )
        for i in live:
            if capacity.reserve(i, max(i + 1, lasts.get(i, i + 1))):
                selected.add(i)

    cheap = [s for s in range(HOT_SLOTS) if s not in pinned]
    heapq.heapify(cheap)
    expensive = []
    next_expensive = HOT_SLOTS
    result = []
    for i, (op, symbols, parents) in enumerate(occurrences):
        # All reads observe the old slot bindings. The current write may use a
        # slot whose final read was one of those operands, even if it recurs.
        args = tuple(place[parent] for parent in parents) if parents else symbols
        for last in releases[i]:
            slot = place.pop(last)
            heapq.heappush(cheap if slot < HOT_SLOTS else expensive, slot)
        if op == OPAQUE:
            result.append((op, args))
            continue
        if i not in lasts:
            releases[i + 1].append(i)
        if (weighted and i in selected) or (not weighted and cheap):
            if not cheap:
                raise RuntimeError('overbooked one-byte slots')
            dest = heapq.heappop(cheap)
        else:
            while next_expensive in pinned:
                next_expensive += 1
            if expensive and expensive[0] < next_expensive:
                dest = heapq.heappop(expensive)
            else:
                dest = next_expensive
                next_expensive += 1
        place[i] = dest
        result.append((op, args + (dest,)))
    return result


def theorem_identifiers(data, n):
    pos = 56 + SLOT_BYTES * n
    if pos == len(data):
        return
    # Each table has a count. Syntax entries have two bytes after the symbol.
    # The other five kinds of entries hold a word, a length and a byte string.
    for table in range(6):
        count = struct.unpack_from('<Q', data, pos)[0]
        pos += 8
        for _ in range(count):
            if table == 3:
                pos += 10
                continue
            slot, size = struct.unpack_from('<QQ', data, pos)
            if table == 5:
                yield data[pos + 16:pos + 16 + size], pos, slot
            pos += 16 + size
    if pos != len(data):
        raise ValueError('unrecognized snapshot metadata')


def relocated_snapshot(data, relocate):
    """Permute the physical slots of the same snapshot and its stable keys."""
    n = struct.unpack_from('<Q', data, 16)[0]
    if set(relocate) != set(range(n)) or set(relocate.values()) != set(range(n)):
        raise ValueError('the slot mapping must be a bijection')
    new = bytearray(data)
    for old, dest in relocate.items():
        source = 24 + SLOT_BYTES * old
        target = 24 + SLOT_BYTES * dest
        new[target:target + SLOT_BYTES] = data[source:source + SLOT_BYTES]
    for _, offset, slot in theorem_identifiers(data, n):
        struct.pack_into('<Q', new, offset, relocate[slot])
    return bytes(new)


def order_snapshot(data, count, rank):
    """Rank slots subject to the prover's definition and constant witnesses."""
    ids = {key: slot for key, _, slot in theorem_identifiers(data, count)}
    bodies = list(struct.iter_unpack('<QQQQ', data[24:24 + SLOT_BYTES * count]))
    joined = {slot for key, slot in ids.items() if key.startswith(b'state.constant.v1/')}
    joined.update(i for i, (x, y) in enumerate(zip(bodies, bodies[1:]))
                  if x[0] == x[1] and x[2:] == (0, 0) and y == (x[0], x[1], 1, 1))
    if any(slot >= count - 1 for slot in joined):
        raise ValueError('missing constant pair')
    chunks = []
    owner = []
    for i in range(count):
        if i == 0 or i - 1 not in joined:
            chunks.append([])
        chunks[-1].append(i)
        owner.append(len(chunks) - 1)

    first = {}
    after = defaultdict(set)
    predecessors = [0] * len(chunks)
    for i, (out, f, x, y) in enumerate(bodies):
        if out <= 1 or max(f, x, y) >= out:
            continue
        intro = owner[first.setdefault(out, i)]
        here = owner[i]
        if intro != here and here not in after[intro]:
            after[intro].add(here)
            predecessors[here] += 1
    ready = []
    def enqueue(i):
        heapq.heappush(ready, (min(rank(slot) for slot in chunks[i]), i))
    for i, left in enumerate(predecessors):
        if left == 0:
            enqueue(i)
    order = []
    while ready:
        _, i = heapq.heappop(ready)
        order.extend(chunks[i])
        for later in after[i]:
            predecessors[later] -= 1
            if predecessors[later] == 0:
                enqueue(later)
    if len(order) != count:
        raise RuntimeError('cannot preserve snapshot witness order')
    return order


def repack(snapshot, source, ordering, weighted):
    header, steps = read_proof(source)
    expected_snapshot = b'MiMATH\0\4' if header == b'MiPROOF\1' else b'MLMETA\0\4'
    if len(snapshot) < 56 or snapshot[:8] != expected_snapshot:
        raise ValueError('bad or mismatched snapshot header')
    frontier, count = struct.unpack_from('<QQ', snapshot, 8)
    if frontier < 1 or count > (len(snapshot) - 56) // SLOT_BYTES:
        raise ValueError('bad snapshot counts')
    metadata_bytes = struct.unpack_from('<Q', snapshot, 48 + SLOT_BYTES * count)[0]
    if 56 + SLOT_BYTES * count + metadata_bytes != len(snapshot):
        raise ValueError('bad snapshot metadata length')
    occurrences = list(proof_occurrences(steps))
    relocate = {}
    if ordering != 'original':
        uses = Counter(-1 - v for _, _, parents in occurrences for v in parents if v < 0)
        lasts = {-1 - v: i for i, (_, _, parents) in enumerate(occurrences) for v in parents if v < 0}

        def rank(slot):
            benefit = uses[slot]
            if ordering == 'density':
                benefit /= lasts.get(slot, 0) + 1
            if ordering == 'lifetime':
                return (lasts.get(slot, -1), -benefit, slot)
            return (-benefit, lasts.get(slot, 0), slot)
        order = order_snapshot(snapshot, count, rank)
        relocate = {old: new for new, old in enumerate(order)}
    reduced = allocate(occurrences, relocate, weighted)
    inverse = {new: old for old, new in relocate.items()}
    if list(proof_occurrences(reduced, inverse)) != occurrences:
        raise RuntimeError('reallocation changed the proof graph')
    if relocate:
        permuted = relocated_snapshot(snapshot, relocate)
        if relocated_snapshot(permuted, inverse) != snapshot:
            raise RuntimeError('relocation changed a snapshot grant or declaration')
        snapshot = permuted
    return snapshot, write_proof(header, reduced), len(reduced), relocate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('snapshot', type=Path)
    parser.add_argument('proof', type=Path)
    parser.add_argument('output', type=Path, help='new directory for the emitted snapshot, proof and slot map')
    parser.add_argument('--order', choices=('original', 'frequency', 'density', 'lifetime'), default='original')
    parser.add_argument('--greedy', action='store_true', help='use the lowest free slot')
    args = parser.parse_args()
    original = args.proof.read_bytes()
    authority = args.snapshot.read_bytes()
    snapshot, proof, steps, relocate = repack(authority, original, args.order, not args.greedy)
    args.output.mkdir()
    (args.output / 'challenge.umd').write_bytes(snapshot)
    (args.output / 'solution.ump').write_bytes(proof)
    receipt = {
        'source_snapshot': hashlib.sha256(authority).hexdigest(),
        'repacked_snapshot': hashlib.sha256(snapshot).hexdigest(),
        'source_proof': hashlib.sha256(original).hexdigest(),
        'repacked_proof': hashlib.sha256(proof).hexdigest(),
        'old_to_new_slots': relocate,
    }
    (args.output / 'slots.json').write_text(json.dumps(receipt, sort_keys=True) + '\n')
    print(f'{steps} steps, {len(original)} -> {len(proof)} proof bytes')


if __name__ == '__main__':
    main()
