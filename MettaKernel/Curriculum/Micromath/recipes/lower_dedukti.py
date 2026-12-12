"""Lower checked pointwise Dedukti proof bindings to stock Micromath.

This reader accepts the explicit applications rendered by render_dedukti. The
output is a candidate proof for stock Micromath, which checks every inference.
"""

import argparse
import re
from pathlib import Path

from pack import CODES, plan
from blocks import MAX_LENGTH, RECIPE_FIRST, Shape
from check_micromath_cetta import authority
from repack_micromath import allocate, proof_occurrences, write_proof

NAME = r"[A-Za-z_][A-Za-z0-9_]*"
PROOF = re.compile(rf"thm ({NAME}) : MmEquality\.holds (.+) := (.+)\.")
DEFINE = re.compile(r"def s(\d+) : MmEquality\.Op := MmEquality\.compose (.+)\.")
CALL = re.compile(r"ProofTemplates\.t(\d+)_(\d+)")
SYMBOL = re.compile(r"(?:Challenge\.)?s(\d+)")
REFERENCES = {"MmEquality.first": 0, "MmEquality.second": 1}


def words(expression):
    def symbol(token):
        if token in REFERENCES:
            return REFERENCES[token]
        matched = SYMBOL.fullmatch(token)
        if matched is None:
            raise ValueError(f"expected a named binary operation, got {token!r}")
        return int(matched[1])

    return tuple(map(symbol, expression.split()))


def read_dictionary(data):
    position = 0

    def take(count):
        nonlocal position
        end = position + count
        if end > len(data):
            raise ValueError("truncated recipe dictionary")
        part = data[position:end]
        position = end
        return part

    recipes = []
    while position < len(data):
        steps, inputs, count = take(3)
        if not 2 <= steps <= MAX_LENGTH or inputs > 4 * steps:
            raise ValueError("the recipe exceeds the supported instruction bound")
        outputs = tuple(take(count))
        code = []
        for j in range(steps):
            opcode, = take(1)
            if opcode not in range(3, 8):
                raise ValueError("unexpected primitive in the recipe")
            refs = tuple(word - 64 for word in take(4)) if opcode >= 6 else ()
            if any(not -inputs <= ref < j for ref in refs):
                raise ValueError("invalid input to the recipe")
            code.append((opcode, refs))
        if not outputs or tuple(sorted(set(outputs))) != outputs or outputs[-1] >= len(code):
            raise ValueError("invalid live outputs")
        recipes.append(Shape(tuple(code), outputs, inputs))
    if len(recipes) > 256 - RECIPE_FIRST:
        raise ValueError("too many recipes for the package opcode space")
    return recipes


def decode_source(path, initial, shapes):
    from dedukti import ports
    frontier, snapshot, original = initial
    known = {f"Challenge.h{i}": (i, tuple(claim)) for i, claim in enumerate(original)}
    known["unset"] = (snapshot, (0, 0, 0, 0))
    next_slot = snapshot + 1
    definitions = {}
    native = []
    last = None

    def append(op, fields, claim):
        nonlocal next_slot, last
        native.append((op, (*fields, next_slot)))
        proof = (next_slot, claim)
        next_slot += 1
        last = proof
        return proof

    def declaration(line):
        match = PROOF.fullmatch(line)
        if match is None:
            raise ValueError(f"expected a theorem declaration, got {line[:85]!r}")
        name, claim, term = match.groups()
        claim = words(claim)
        if len(claim) != 4:
            raise ValueError("the conclusion must name four operators")
        function, *params = term.split()
        return name, claim, function, params

    def check_claim(actual, expected):
        if actual != expected:
            raise ValueError(f"incorrect derived claim: {actual} instead of {expected}")

    names = {f"MmEquality.{k.lower()}": v for k, v in CODES.items() if v in range(3, 8)}
    names["MmEquality.definition"] = CODES["DEF"]
    with path.open() as source:
        for line in source:
            line = line.strip()
            definition = DEFINE.fullmatch(line)
            if definition:
                definitions[int(definition[1])] = words(definition[2])
                continue
            name, goal, function, params = declaration(line)
            if name == "unset":
                check_claim(goal, known["unset"][1])
                if function != "MmEquality.proj1" or words(" ".join(params)) != (0, 0):
                    raise ValueError("the default slot must use the primitive projection")
                continue
            if name == "delivered":
                if params or known.get(function) != last or last is None or next(source, None) is not None:
                    raise ValueError("the deliverable must cite the last published theorem")
                check_claim(goal, last[1])
                return native
            if name in known:
                raise ValueError("duplicate theorem name")
            call = CALL.fullmatch(function)
            if call:
                opcode, result = map(int, call.groups())
                if not 8 <= opcode < 8 + len(shapes):
                    raise ValueError("unsupported proof recipe")
                shape = shapes[opcode - 8]
                if result != shape.outputs[0]:
                    raise ValueError("the recipe must start at its first live result")
                layout = plan(shape)
                fields = ports(layout)
                if len(params) != len(fields) + shape.ninputs:
                    raise ValueError("wrong number of recipe arguments")
                params_by_field = dict(zip(fields, words(" ".join(params[:len(fields)]))))
                params_by_field.update({0: 0, 1: 1})

                def instantiate(claim):
                    return tuple(params_by_field[i] for i in claim)

                externals = [known[p] for p in params[len(fields):]]
                for (_, actual), pattern in zip(externals, layout.input_claims):
                    check_claim(instantiate(pattern), actual)
                bindings = [(name, goal)]
                for output in shape.outputs[1:]:
                    other_name, other_goal, operation, other_args = declaration(next(source).strip())
                    if operation != f"ProofTemplates.t{opcode}_{output}" or other_args != params:
                        raise ValueError("a recipe must supply each of its live outputs")
                    bindings.append((other_name, other_goal))
                claims = []
                extras = iter(params_by_field[i] for i in layout.scalars)
                for j, (primitive, refs) in enumerate(shape.code):
                    if refs:
                        inputs = [(claims[i] if i >= 0 else externals[-1-i])[0] for i in refs]
                    else:
                        count = 1 if primitive == CODES["REFL"] else 2
                        inputs = [next(extras) for _ in range(count)]
                    claims.append(append(primitive, inputs, instantiate(layout.claims[j])))
                for (binding, declared), output in zip(bindings, shape.outputs):
                    if binding in known:
                        raise ValueError("duplicate recipe output")
                    proof = claims[output]
                    check_claim(declared, proof[1])
                    known[binding] = proof
                continue
            op = names[function]
            if op in (CODES["SUB1"], CODES["SUB2"]):
                if len(params) != 13:
                    raise ValueError("wrong number of substitution arguments")
                premises = [known[p] for p in params[9:]]
                main, left, right, result = [p[1] for p in premises]
                expected_fields = (*main, left[0], right[0], result[0], left[2], left[3])
                check_claim(words(" ".join(params[:9])), expected_fields)
                fields = [p[0] for p in premises]
            else:
                fields = words(" ".join(params))
                if op == CODES["DEF"]:
                    frontier += 1
                    check_claim(fields, definitions[frontier])
                    check_claim(goal, (frontier, *fields))
                    fields = (frontier, *fields)
                elif op == CODES["REFL"]:
                    a, = fields
                    check_claim(goal, (a, a, 0, 1))
                else:
                    a, b = fields
                    check_claim(goal, (a, 0, a, b) if op == CODES["PROJ1"] else (b, 1, a, b))
            known[name] = append(op, fields, goal)
    raise ValueError("missing delivered theorem")


def lower(path, dictionary, wire, output):
    with wire.open() as stream:
        header, slots = authority(stream)
    shapes = read_dictionary(dictionary.read_bytes())
    proof = decode_source(path, (header[0], len(slots), slots), shapes)
    realized = list(proof_occurrences(proof))
    instructions = allocate(realized, {}, True)
    if list(proof_occurrences(instructions)) != realized:
        raise ValueError("slot allocation changed the proof dependencies")
    output.write_bytes(write_proof(b"MiPROOF\x01", instructions))
    return len(instructions)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("proof", type=Path)
    cli.add_argument("dictionary", type=Path)
    cli.add_argument("authority_wire", type=Path)
    cli.add_argument("output", type=Path)
    opts = cli.parse_args()
    print(f"Lowered {lower(opts.proof, opts.dictionary, opts.authority_wire, opts.output)} instructions")
