"""Publish the Dedukti recipe signatures as ordinary Transform pattern rules."""

from pack import plan


def chain(items):
    result = "nil"
    for entry in reversed(list(items)):
        result = f"(cons {entry} {result})"
    return result


def field(i):
    if i < 2:
        return ("z", "(s z)")[i]
    return f"$v{i}"


def pattern(claim):
    output, operator, left, right = map(field, claim)
    return f"(eq {output} (super {operator} {left} {right}))"


def render_transform(path, shapes):
    with path.open("x") as f:
        print("""(store set)
(prefix "mmr_")

(signature
  (ctor z 0 :sort Word)
  (ctor s 1 :sort Word)
  (ctor nil 0 :sort List)
  (ctor cons 2 :sort List)
  (ctor eq 2 :sort Claim)
  (ctor super 3 :sort Superposition)
  (ctor result 2 :sort Outcome))""", file=f)
        for opcode, shape in enumerate(shapes, 8):
            layout = plan(shape)
            tag = f"tag{opcode}"
            fields = chain([*(pattern(claim) for claim in layout.input_claims),
                            *(field(2 + 4*shape.ninputs + i) for i in range(layout.nextra))])
            results = chain(pattern(claim) for claim in layout.outputs)
            print(f"\n(infer recipe/r{opcode}\n  ---\n  "
                  f"(recipe {tag} {fields} (result {results} {pattern(layout.last)})))", file=f)
        print("\n(mode recipe (in $tag $args) (out $outcome) export)", file=f)

