"""Generate one checked primitive-expansion equation per recipe."""

from pack import plan
from dedukti import ports

PRELUDE = """import Mettapedia.Languages.Micromath.InstructionSemantics

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.InstructionSemantics

namespace MicromathProofRecipes

def expandBlock : List Inference → List Claim → Option (List Claim)
  | [], cells => some cells
  | op :: ops, cells =>
    match op.result (fun i => cells[i]?.getD ⟨0, 0, 0, 0⟩) with
    | none => none
    | some claim => expandBlock ops (cells ++ [claim])
"""


def field(index):
    return str(index) if index < 2 else f"s{index}"


def pattern(claim):
    return f"⟨{', '.join(map(field, claim))}⟩"


def render_lean(path, shapes):
    with path.open("x") as f:
        print(PRELUDE, file=f)
        for opcode, shape in enumerate(shapes, 8):
            layout = plan(shape)
            names = iter(map(field, layout.scalars))
            tape = []
            for instruction, refs in shape.code:
                if refs:
                    ctor = "subst1" if instruction == 6 else "subst2"
                    args = [shape.ninputs + ref if ref >= 0 else -1-ref for ref in refs]
                else:
                    ctor = {3: "proj1", 4: "proj2", 5: "refl"}[instruction]
                    args = [next(names) for _ in range(1 if instruction == 5 else 2)]
                tape.append(f".{ctor} " + " ".join(map(str, args)))
            parameters = " ".join(map(field, ports(layout)))
            params = f" ({parameters} : Symbol)" if parameters else ""
            premises = ", ".join(map(pattern, layout.input_claims))
            results = ", ".join(map(pattern, layout.input_claims + layout.claims))
            lemmas = ["expandBlock", "Inference.result"]
            for op in sorted({op for op, _ in shape.code}):
                lemmas.extend({
                    3: ["projectionFirst"], 4: ["projectionSecond"], 5: ["reflexivity"],
                    6: ["substitute1?", "Substitute1Guard"],
                    7: ["substitute2?", "Substitute2Guard"],
                }[op])
            print(f"""theorem recipe{opcode}{params} :
    expandBlock [{', '.join(tape)}]
      [{premises}] =
      some [{results}] := by
  simp [{', '.join(lemmas)}]
""", file=f)
        for opcode in range(8, 8 + len(shapes)):
            print(f"#print axioms recipe{opcode}", file=f)
        print("\nend MicromathProofRecipes", file=f)

