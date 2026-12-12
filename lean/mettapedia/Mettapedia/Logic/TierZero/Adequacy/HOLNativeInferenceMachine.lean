module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceControl
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamed

/-! The concrete address-only machine. Typed lexical abstraction and named
primitive BETA use the same graph as every sequent and inference operand. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
open HOLNativeTermGraph (Id Graph)

def graphBinding : BindingOps where
  abstract := HOLNativeTermGraph.abstract
  beta g named := do
    let (redex,body) ← HOLNativeTermGraph.betaNamed? g named
    return (g,redex,body)

def step := stepWith graphBinding
def runDAG := runDAGWith graphBinding
def runFlat := runFlatWith graphBinding
def runFrames := runFramesWith graphBinding

theorem concrete_triangle (grants : Array Id) {keys : Array Primitive}
    {fs : List FlatOp} {ds : List Instruction} (linked : Linked keys fs ds) (s : State) :
    runFlat grants keys s fs = runDAG grants s ds ∧
      runDAG grants s ds = runFrames grants s (ds.flatMap frameBlock) :=
  triangle graphBinding grants linked s

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference
