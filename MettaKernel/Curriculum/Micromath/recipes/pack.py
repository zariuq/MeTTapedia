"""Schedule checked Micromath proof calls and encode their ordered witnesses."""

import sys
from pathlib import Path

from blocks import (
    CODES, MAX_LENGTH, OPAQUE, DEFINE, PROJ1, PROJ2, REFL, SUB1, SUB2,
    RECIPE_FIRST, all_blocks, block, last_use, plan,
)

CURRICULUM = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(CURRICULUM))
from repack_micromath import read_proof, proof_occurrences, varint


def encoded_width(args):
    return sum(len(varint(value)) for value in args)


def arguments(shape, instance):
    scalars = [instance.extra[i] for i in plan(shape).sources]
    return instance.inputs + scalars + instance.outputs


def original_shape(events):
    return [(CODES[event["op"]], tuple(event["args"])) for event in events]


def with_layout(events, proof_path):
    _, instructions = read_proof(proof_path.read_bytes())
    original = list(proof_occurrences(original_shape(events)))
    if original != list(proof_occurrences(instructions)):
        raise ValueError("slot allocation changed the authenticated proof graph")
    for event, (op, args) in zip(events, instructions, strict=True):
        event["args"] = list(args)
        if op != OPAQUE:
            event["dest"] = args[-1]


def schedule(events, maximum=MAX_LENGTH, libraries=248):
    if not 2 <= maximum <= MAX_LENGTH or not 1 <= libraries <= 256 - RECIPE_FIRST:
        raise ValueError("unsupported recipe limits")
    last = last_use(events)
    counts, estimates = all_blocks(events, last, maximum)
    library = {shape for shape, _ in estimates.most_common(libraries) if counts[shape] > 1}
    n = len(events)
    cost = [0] * (n + 1)
    choose = [None] * n
    raw = original_shape(events)
    # Choose the least expensive tiling after selecting candidate signatures.
    for start in range(n - 1, -1, -1):
        op, args = raw[start]
        cost[start] = 1 + encoded_width(args) + cost[start + 1]
        if op in (OPAQUE, DEFINE):
            continue
        for stop in range(start + 2, min(n, start + maximum) + 1):
            if raw[stop - 1][0] in (OPAQUE, DEFINE):
                break
            candidate = block(events, last, start, stop)
            if candidate is None:
                continue
            shape, instance = candidate
            if shape not in library:
                continue
            size = 1 + encoded_width(arguments(shape, instance)) + cost[stop]
            if size < cost[start]:
                cost[start] = size
                choose[start] = candidate

    stream, index = [], {}
    pc = 0
    while pc < n:
        selected = choose[pc]
        if selected is None:
            op, args = raw[pc]
            stream.append((op, list(args), pc, None))
            pc += 1
        else:
            shape, instance = selected
            op = index.setdefault(shape, RECIPE_FIRST + len(index))
            stream.append((op, arguments(shape, instance), pc, shape))
            pc += len(shape.code)
    visible = 1 + max(
        slot for op, args in raw if op != OPAQUE
        for slot in (args if op in (SUB1, SUB2) else args[-1:])
    )
    return stream, list(index), visible


def packed_bytes(stream, visible, dictionary):
    encoded = bytearray(b"MiRECIP1")
    encoded.extend(varint(visible))
    encoded.extend(varint(len(dictionary)))
    encoded.extend(dictionary)
    for op, args, _, _ in stream:
        encoded.append(op)
        for value in args:
            encoded.extend(varint(value))
    encoded.append(0)
    return bytes(encoded)


def verify_and_expand(events, authority, stream, visible):
    slots = {i: tuple(atom["body"]) for i, atom in enumerate(authority["final_slots"])}
    expanded = []
    for op, args, pc, shape in stream:
        if shape is None:
            expanded.append((op, tuple(args)))
            if op != OPAQUE:
                slots[args[-1]] = tuple(events[pc]["claim"])
            continue
        recipe = plan(shape)
        inputs = args[:shape.ninputs]
        field_end = shape.ninputs + recipe.nextra
        scalar, targets = args[shape.ninputs:field_end], args[field_end:]
        values = [0, 1, *(f for s in inputs for f in slots.get(s, (0, 0, 0, 0))), *scalar]
        if any(values[a] != values[b] for a, b in recipe.checks):
            raise ValueError("a proof block violates its generalized signature")
        coords = [visible + j for j in range(len(shape.code))]
        for step, target in zip(shape.outputs, targets, strict=True):
            coords[step] = target
        scalars = iter(values[i] for i in recipe.scalars)
        for j, (inner, refs) in enumerate(shape.code):
            if inner in (PROJ1, PROJ2, REFL):
                operands = [next(scalars) for _ in range(1 if inner == REFL else 2)]
            else:
                operands = [coords[i] if i >= 0 else inputs[-1-i] for i in refs]
            expanded.append((inner, (*operands, coords[j])))
            if tuple(values[i] for i in recipe.claims[j]) != tuple(events[pc+j]["claim"]):
                raise ValueError("a generalized proof changed an intermediate conclusion")
        for target, claim in zip(targets, recipe.outputs, strict=True):
            slots[target] = tuple(values[i] for i in claim)
    if list(proof_occurrences(expanded)) != list(proof_occurrences(original_shape(events))):
        raise ValueError("expansion changed the ordered native proof trace")
    return expanded


def dictionary_bytes(shapes):
    data = bytearray()
    for shape in shapes:
        data.extend((len(shape.code), shape.ninputs, len(shape.outputs), *shape.outputs))
        for op, refs in shape.code:
            data.append(op)
            data.extend(i + 64 for i in refs)
    return bytes(data)
