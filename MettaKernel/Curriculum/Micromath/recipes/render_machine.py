"""Specialize the recipe signatures to four-field claims and ordered slot reads."""

from io import StringIO

from pack import plan


def tpl_body(claim):
    return "(ThmBody){" + ", ".join(f"v{i}" for i in claim) + "}"


def render_machine(shapes, dictionary):
    out = StringIO()

    def line(s=""):
        print(s, file=out)

    def numbered(name, values):
        line(f"static const uint8_t {name}[] = {{")
        for i in range(0, len(values), 16):
            line("  " + ", ".join(map(str, values[i:i + 16])) + ",")
        line("};")

    numbered("proof_dictionary", list(dictionary))
    line("static const Recipe recipes[] = {")
    for shape in shapes:
        p = plan(shape)
        line("  {")
        line(f"    .inputs = {shape.ninputs}, .scalars = {p.nextra},")
        line(f"    .output_count = {len(shape.outputs)}, .step_count = {len(shape.code)},")
        line("    .outputs = {" + ", ".join(map(str, shape.outputs)) + "},")
        line("    .scalar_fields = {" + ", ".join(map(str, p.scalars)) + "},")
        line("    .steps = {")
        for op, refs in shape.code:
            args = ", ".join(str(ref) for ref in (refs or [0]))
            line(f"      {{{op}, {{{args}}}}},")
        line("    },")
        line("  },")
    line("};")
    line()
    line("static bool apply_recipe(unsigned index, const uint64_t *a, ThmBody *last) {")
    line("  switch (index) {")
    for index, shape in enumerate(shapes):
        p = plan(shape)
        used = {i for cmp in p.checks for i in cmp}
        used.update(i for claim in [*p.outputs, p.last] for i in claim)
        line(f"  case {index}: {{")
        target = shape.ninputs + p.nextra
        latest = [-1] * shape.ninputs
        for step, (_, refs) in enumerate(shape.code):
            for ref in refs:
                if ref < 0:
                    latest[-1-ref] = step
        conflicts = []
        for i, write in enumerate(shape.outputs):
            conflicts.extend(f"a[{target + i}] == a[{j}]" for j, read in enumerate(latest) if read > write)
            conflicts.extend(f"a[{target + i}] == a[{target + j}]" for j in range(i))
        if conflicts:
            line("    if (" + " ||\n        ".join(conflicts) + ") return false;")
        for i in range(2):
            if i in used:
                line(f"    const Symbol v{i} = {i};")
        for j in range(shape.ninputs):
            fields = [(2 + 4*j + k, f) for k, f in enumerate(("out", "f", "x", "y"))
                      if 2 + 4*j + k in used]
            if fields:
                line(f"    const ThmBody h{j} = *get_thm(a[{j}]);")
                for i, field in fields:
                    line(f"    const Symbol v{i} = h{j}.{field};")
        for j in range(p.nextra):
            i = 2 + 4*shape.ninputs + j
            if i in used:
                line(f"    const Symbol v{i} = a[{shape.ninputs + j}];")
        if p.checks:
            line("    if (" + " ||\n        ".join(f"v{x} != v{y}" for x, y in p.checks) + ") return false;")
        line("    *last = " + tpl_body(p.last) + ";")
        atoms = []
        for i, claim in enumerate(p.outputs):
            values = ", ".join(f"v{x}" for x in claim)
            atoms.append(f"_set_thm({values}, a[{target + i}])")
        line("    return " + " &&\n           ".join(atoms) + ";")
        line("  }")
    line("  default: return false;")
    line("  }")
    line("}")
    return out.getvalue()

