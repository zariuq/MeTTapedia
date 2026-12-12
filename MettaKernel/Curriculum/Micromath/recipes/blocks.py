"""Infer reusable proof signatures from bounded Micromath instruction blocks."""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache

CODES = dict(OPAQUE=1, DEF=2, PROJ1=3, PROJ2=4, REFL=5, SUB1=6, SUB2=7)
OPAQUE, DEFINE, PROJ1, PROJ2, REFL, SUB1, SUB2 = CODES.values()
RECIPE_FIRST = 8
MAX_LENGTH = 9


@dataclass(frozen=True)
class Shape:
    # Negative premise references index the inputs, and nonnegative ones
    # index results of preceding instructions in the block.
    code: tuple
    outputs: tuple
    ninputs: int


@dataclass
class Instance:
    inputs: list
    extra: list
    outputs: list


def block(events, last, start, stop):
    external = {}
    inputs, extra, code, outputs, destinations = [], [], [], [], []
    for pc in range(start, stop):
        event = events[pc]
        op = CODES[event["op"]]
        if op in (OPAQUE, DEFINE):
            return None
        if op in (SUB1, SUB2):
            references = []
            for entry, slot in zip(event["parents"], event["args"][:-1], strict=True):
                if entry[0] == "at" and entry[1] >= start:
                    references.append(entry[1] - start)
                else:
                    origin = ("unset", slot) if entry in ("unset", ["unset"]) else tuple(entry)
                    if origin not in external:
                        external[origin] = -1 - len(inputs)
                        inputs.append(slot)
                    references.append(external[origin])
            code.append((op, tuple(references)))
        else:
            code.append((op, ()))
            extra.extend(event["args"][:-1])
        if last[pc] >= stop or pc == len(events) - 1:
            outputs.append(pc - start)
            destinations.append(event["dest"])
    if not outputs:
        return None
    return Shape(tuple(code), tuple(outputs), len(inputs)), Instance(inputs, extra, destinations)


def last_use(events):
    last = [-1] * len(events)
    for event in events:
        for parent in event["parents"]:
            if parent[0] == "at":
                last[parent[1]] = event["pc"]
    return last


@dataclass
class Plan:
    sources: list
    checks: list
    outputs: list
    nextra: int
    # One representative for each raw scalar operand in the expanded block.
    scalars: list
    input_claims: list
    claims: list
    last: tuple


@lru_cache(maxsize=16384)
def plan(shape):
    """Reduce the block's side conditions to equalities on its free fields."""
    # 0 and 1 are constants. Input proof fields begin at 2.
    free_start = 2 + 4 * shape.ninputs
    parent = list(range(free_start))
    claims, scalars = [], []

    def find(i):
        while parent[i] != i:
            i = parent[i]
        return i

    def merge(a, b):
        a, b = sorted((find(a), find(b)))
        if (a, b) == (0, 1):
            raise ValueError("incompatible projections in a template")
        parent[b] = a

    def extra():
        i = len(parent)
        parent.append(i)
        scalars.append(i)
        return i

    def premise(i):
        if i >= 0:
            return claims[i]
        begin = 2 + 4 * (-1 - i)
        return tuple(range(begin, begin + 4))

    for op, refs in shape.code:
        if op in (PROJ1, PROJ2):
            a, b = extra(), extra()
            claims.append((a, 0, a, b) if op == PROJ1 else (b, 1, a, b))
        elif op == REFL:
            a = extra()
            claims.append((a, a, 0, 1))
        else:
            main, left, right, result = map(premise, refs)
            merge(left[1], main[2])
            merge(right[1], main[3])
            merge(left[2], right[2])
            merge(left[3], right[3])
            if op == SUB1:
                merge(result[1], main[0])
                merge(result[2], left[2])
                merge(result[3], left[3])
                claims.append((result[0], main[1], left[0], right[0]))
            else:
                merge(result[1], main[1])
                merge(result[2], left[0])
                merge(result[3], right[0])
                claims.append((result[0], main[0], left[2], left[3]))

    checks = [(i, find(i)) for i in range(2, free_start) if i != find(i)]
    independent = sorted({find(i) for i in scalars if find(i) >= free_start})
    scalar_index = {i: j for j, i in enumerate(scalars)}
    sources = [scalar_index[i] for i in independent]
    renumber = {i: free_start + j for j, i in enumerate(independent)}

    def port(i):
        rep = find(i)
        return renumber.get(rep, rep)

    claims = [tuple(map(port, claim)) for claim in claims]
    inputs = [tuple(map(port, premise(-1 - i))) for i in range(shape.ninputs)]
    return Plan(sources, checks, [claims[i] for i in shape.outputs], len(independent),
                list(map(port, scalars)), inputs, claims, claims[-1])


def all_blocks(events, last, limit):
    counts, savings = Counter(), Counter()
    for start in range(len(events)):
        native_size = 0
        for stop in range(start + 1, min(len(events), start + limit) + 1):
            event = events[stop - 1]
            if CODES[event["op"]] in (OPAQUE, DEFINE):
                break
            native_size += len(event["args"]) + 1
            if stop - start < 2:
                continue
            candidate = block(events, last, start, stop)
            if candidate is None:
                continue
            shape, _ = candidate
            calls_size = 1 + shape.ninputs + plan(shape).nextra + len(shape.outputs)
            if calls_size < native_size:
                counts[shape] += 1
                savings[shape] += native_size - calls_size
    return counts, savings
