"""Render open proof blocks as parameterized Dedukti theorems."""

from pack import plan
from check_micromath_dedukti import holds, root_cone, symbol_name
from blocks import CODES
from check_micromath_declarations import write_recorded


NAMES = {op: name.lower() for name, op in CODES.items()}


def application(name, operands, facts, symbol):
    return " ".join([name, *(symbol(n) for n in operands), *facts])


def substitute(op, claims, facts, symbol):
    main, left, right, result = claims
    fields = (*main, left[0], right[0], result[0], left[2], left[3])
    return application("MmEquality." + NAMES[op], fields, facts, symbol)


def ports(layout):
    return sorted({n for claim in layout.input_claims + layout.claims for n in claim if n > 1})


def write_templates(path, shapes):
    def symbol(i):
        return symbol_name(i, 1, local=True)

    def proof_name(ref):
        return f"q{ref}" if ref >= 0 else f"p{-1-ref}"

    with path.open("x") as f:
        for index, shape in enumerate(shapes, 8):
            layout = plan(shape)
            parameters = " ".join(f"({symbol(i)}:MmEquality.Op)" for i in ports(layout))
            premises = " ".join(
                f"(p{i}:{holds(claim, symbol)})" for i, claim in enumerate(layout.input_claims)
            )
            terms = []
            scalar = iter(layout.scalars)
            for op, refs in shape.code:
                if refs:
                    claims = [
                        layout.claims[ref] if ref >= 0 else layout.input_claims[-1-ref]
                        for ref in refs
                    ]
                    term = substitute(op, claims, list(map(proof_name, refs)), symbol)
                else:
                    values = [next(scalar) for _ in range(1 if op == CODES["REFL"] else 2)]
                    term = application("MmEquality." + NAMES[op], values, [], symbol)
                terms.append(term)
            for result in shape.outputs:
                needed = {result}
                for j in range(result, -1, -1):
                    if j in needed:
                        needed.update(ref for ref in shape.code[j][1] if ref >= 0)
                body = terms[result]
                for j in sorted(needed - {result}, reverse=True):
                    body = f"(q{j}:({holds(layout.claims[j], symbol)}) => {body}) ({terms[j]})"
                claim = holds(layout.claims[result], symbol)
                print(f"thm t{index}_{result} {parameters} {premises} : {claim} := {body}.", file=f)


def write_solution(path, data, stream, authority):
    header, slots, events, symbols, defs, info = data
    needed = {edge[1] for event in events for edge in event["parents"] if edge[0] == "seed"}
    grants = write_recorded(path / "Challenge.dk", header, slots, symbols, needed, authority)

    def symbol(i):
        return symbol_name(i, header[0])

    cells = {i: (f"Challenge.h{i}", claim) for i, claim in enumerate(slots)}
    unset = ("unset", (0, 0, 0, 0))

    def cell(i):
        return cells.get(i, unset)

    def theorem(stream, pc, claim, term):
        name = f"p{pc}"
        print(f"thm {name} : {holds(claim, symbol)} := {term}.", file=stream)
        return name, claim

    with (path / "Solution.dk").open("x") as f:
        for n in sorted(sym for sym in symbols if sym > header[0]):
            if n in defs:
                body = application("MmEquality.compose", defs[n], [], symbol)
                print(f"def s{n} : MmEquality.Op := {body}.", file=f)
            else:
                print(f"s{n} : MmEquality.Op.", file=f)
        print(f"thm unset : {holds(unset[1], symbol)} := "
              "MmEquality.proj1 MmEquality.first MmEquality.first.", file=f)
        for opcode, fields, pc, shape in stream:
            if opcode == CODES["OPAQUE"]:
                continue
            if shape is None:
                if opcode in (CODES["SUB1"], CODES["SUB2"]):
                    facts, claims = zip(*(cell(i) for i in fields[:-1]))
                    term = substitute(opcode, claims, facts, symbol)
                else:
                    operands = fields[1:-1] if opcode == CODES["DEF"] else fields[:-1]
                    name = "definition" if opcode == CODES["DEF"] else NAMES[opcode]
                    term = application("MmEquality." + name, operands, [], symbol)
                last = cells[fields[-1]] = theorem(f, pc, events[pc]["claim"], term)
                continue
            layout = plan(shape)
            facts, claims = zip(*(cell(i) for i in fields[:shape.ninputs])) if shape.ninputs else ([], [])
            values = [0, 1, *(n for claim in claims for n in claim)]
            values.extend(fields[shape.ninputs:shape.ninputs + layout.nextra])
            for step, target in zip(shape.outputs, fields[shape.ninputs + layout.nextra:]):
                term = application(
                    f"ProofTemplates.t{opcode}_{step}", [values[k] for k in ports(layout)], facts, symbol
                )
                last = cells[target] = theorem(f, pc + step, events[pc + step]["claim"], term)
        if last[1] != info["root"]:
            raise ValueError("the delivered theorem differs from the trusted goal")
        print(f"thm delivered : {holds(info['root'], symbol)} := {last[0]}.", file=f)
    _, root_support, _ = root_cone(events)
    return sorted(root_support.intersection(grants)), len(grants)

