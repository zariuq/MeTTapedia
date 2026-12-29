import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Reasoning
import Mettapedia.Tools.ProofsByCases.Hints

/-!
# The search for the proofs of the inferences of Lean's kernel

This program finds the proofs that are stored in `LeanComputationSource.Proofs`: for every fact about the judgments of
the kernel, and for every inference of the kernel, a proof by cases and by induction from Lean's logic
(`LeanComputationSource.Reasoning`). Nothing rests on this program. The kernel of Lean checks the stored proofs, however
they were found, and no other file imports this one. It is of use when an inference of the page changes. The complete
search takes about 40 seconds of processor time.

    lake exe leanKernelProofs find LemmaReplacing FactCount
    lake exe leanKernelProofs --jobs 3 find
    lake exe leanKernelProofs show FactCount

The first line writes the proofs of two inferences, in the form in which they are stored. The second line does so for
all of them. The third line writes what is asked, here the cases of an induction. Proofs go to the standard output, and
times and messages to the standard error. What the search is told about single inferences stands in `LeanKernel.hints`,
and `Hints.lean` says how such a file is written.
-/

set_option autoImplicit false

namespace Mettapedia.Tools.ProofsByCases.LeanKernel

open Mettapedia.GSLT.Compilation.Correctness CodedDerivations
open Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
open TypedSearch (TypedGuide)

/-- The place of an inference. -/
def entry (name : String) : Nat := ruleNames.idxOf name

/-- The number of a judgment. -/
def judgment (name : String) : Nat := judgmentNames.idxOf name

/-- The names of the operations. The text has the prefix `lean:` for those of the logic. -/
def shortNames : List String := operationNames.map (·.replace "lean:" "")

/-- The number of an operation. -/
def operation (name : String) : Nat := shortNames.idxOf name

/-- The sort of the terms that an operation gives. -/
def resultOf (name : String) : SortCode := ((table.operations[operation name]?).map (·.result)).getD (.variable 0)

/-- The inferences for equality, the congruences and the computations of Lean's logic. -/
def logic : TypedGuide where
  relation := judgment "eq"
  entry := judgment "lookup"
  reading := entry "Var"
  value := judgment "vlookup"
  unfolding := entry "VarZeta"
  symm := entry "Symm"
  trans := entry "Trans"
  conversion := entry "Conv"
  sort := operation "sort"
  sorts := entry "SortEq"
  level := judgment "level"
  levelSymm := entry "LevelSymm"
  levels := resultOf "zero"
  function := operation "lam"
  product := operation "pi"
  functions := entry "Lam"
  expression := resultOf "app"
  congruences := [("app", "App"), ("sort", "SortEq"), ("lam", "Lam"), ("pi", "Pi"), ("let", "Let"),
    ("Const", "Constant"), ("Field", "FieldOf"), ("lit", "Number"),
    ("lit", "Sequence")].map fun p => (operation p.1, entry p.2)
  computations := ["Beta", "Zeta", "Unfold", "FieldComputation", "LiftOfClass", "NumberZero", "NumberNext",
    "LiteralValue", "LiteralData", "Precedes", "PrecedesZero", "Computes", "ComputesResidue", "ComputesLogarithm", "IsEqual",
    "IsLess", "IsGreater", "IsAtMost", "IsNotAtMost", "PlusZero", "PlusNext"].map entry
  expansions := ["Extensionality", "Eta"].map entry
  pairs := ["ProofIrrel"].map entry
  others := ["Computation", "Extensionality"].map entry
  excluded := ["LevelCases", "LevelTrans", "Trans", "Symm", "Conv"].map entry
  turned := ["Field"].map operation
  assumed := ["says", "computes", "parameter"].map judgment

/-- **The page of Lean's kernel.** -/
def page : Page where
  names := .ofNames reasoning shortNames judgmentNames ruleNames rules
  table := table
  limit := limitAt
  firstDefinition := entry "DefFollowing"
  firstShown := firstShown
  logic := logic
  replacing := entry "LemmaReplacing"

end Mettapedia.Tools.ProofsByCases.LeanKernel

def main (args : List String) : IO UInt32 :=
  Mettapedia.Tools.ProofsByCases.LeanKernel.page.run "Mettapedia/Tools/ProofsByCases/LeanKernel.hints" args
