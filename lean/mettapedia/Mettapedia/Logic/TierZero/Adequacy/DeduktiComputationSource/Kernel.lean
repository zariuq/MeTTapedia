module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Search
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Search
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# Dedukti's kernel page is a kernel for its logic

Every inference of the page that concludes a judgment with a definition has a derivation from its premises, by the
inferences of the logic, the laws of equality and the definitions (`kernel_sound`). Nothing is claimed of the others
(`claimless`).

The table and the derivations are written out, and the kernel of Lean checks that they are right. A changed page needs
no new proof as long as the search finds the derivations.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

/-! ## Derivations -/

/-- The inferences of the logic, the laws of equality and the definitions in numbers, written out. -/
def table : DefinitionCode := evaluated% (kernelTable formers logic meanings)

theorem table_eq : kernelTable formers logic meanings = table := by kernel_reflexivity

namespace Finding
/-! A program finds the derivations. Nothing is claimed about it. -/

/-- The place of the first law of equality in the table. The laws stand behind the inferences of the logic. -/
def laws : Nat := DeduktiLogicSource.signature.rules.length

/-- What the search is told: the places of the laws of equality, and the inference `Conversion` of the logic. -/
def guide : Search.Guide where
  relation := kernel.judgments.length
  refl := laws
  symm := laws + 1
  trans := laws + 2
  congruences := (List.range kernel.constructors.length).map fun i => (i, laws + 3 + i)
  eliminations := []
  conversions := [inferenceNames.idxOf "Conversion"]

/-- `e == e`. -/
def refl : Outline := .inference guide.refl []

/-- An equation read from right to left. -/
def back (o : Outline) : Outline := .inference guide.symm [o]

/-- Equations between functions and between arguments give one between applications. -/
def app (f a : Outline) : Outline := .inference (laws + 3 + operationNames.idxOf "App") [f, a]

/-- Several equations, one after the other. -/
def chain : List Outline → Outline
  | [] => refl
  | [o] => o
  | o :: os => .inference guide.trans [o, chain os]

/-- An equation that is known. -/
def known : Outline := .search 1

/-- What a judgment means proves it. -/
def definition (name : String) (parts : List Outline) : Outline :=
  .inference (table.definitions + definitionNames.idxOf name) parts

/-- From `s == c x r` follows `c y s == c x (c y r)`. -/
def exchange : Outline := chain [app refl known, back known, app (app refl known) refl, known]

/-- From `s == c q[x] t` and `t == c y q[y]` follows `c x s == c (c x y) q[c x y]`. -/
def collect : Outline := chain [app refl known, app refl (app refl known), app refl (back known),
  app refl (app (app refl known) refl), app refl known, back known, app refl (back known)]

/-- The inferences whose equations need several steps of association and exchange. -/
def outlines : List (String × Outline) :=
  [("AmongNext", definition "DefAmong" [exchange]), ("DividedWithout", definition "DefDivided" [exchange]),
    ("FitsMore", definition "DefFits" [collect])]

/-- A derivation of the inference with this name. -/
def find (name : String) (c : InferenceCode) : Option CodedDerivations.Derivation :=
  match outlines.lookup name with
  | some o => outlined? table guide 200000 c o
  | none => derivation? table guide 5 4000 c
end Finding

/-- For every inference at `places` a derivation. -/
def derivations : List CodedDerivations.Derivation := evaluated%
  (places.map fun i => ((inferenceNames[i]?).bind fun name => (inferences[i]?).bind (Finding.find name)).getD
    (.hypothesis 0))

theorem all_derived : allDerived table (part inferences places) derivations = true := by kernel_reflexivity

/-- **The inferences of Dedukti's kernel are derivable in its logic** from what the judgments mean. These are 93 of the
149 inferences of the page. The 56 of the theory `Rules` decide whether a rewrite rule may be taken, and the logic has
no judgment for that. -/
theorem kernel_sound : Kernel formers logic levels meanings table [] (part kernel.rules places) :=
  .of_tests_part (by kernel_reflexivity) meanings_define table_eq own_part.accepted inferences_eq own_part.inside
    all_derived

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource
