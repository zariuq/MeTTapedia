module

public import Mettapedia.Validation.GSLT.DeclaredSteps
public import Mettapedia.GSLT.Compilation.Correctness.StageReadings
public import Mettapedia.GSLT.Compilation.Correctness.InterpretedOccurrences

/-!
# An exchanged binder in a filtered stage

The active declaration of ReadBody is installed after parsing. A
returned index zero must become index one under the exchanged names,
and conversely. The bare presentation gives the unchanged index.
An accepted occurrence therefore separates the two presentations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ScopedStage

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness
open AuthoredStages (Stage)
open AuthoredStages.Structural (Event)
open AuthoredStages.Interpretations (Object)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open DeclaredSteps (seed witness judgment result provider)
open AuthoredSteps (steps)

def request (A : Stage) (index expected : Nat) (positions : List Nat) : A.Visit :=
  ⟨judgment,seed,witness index,result expected,
    steps judgment.input positions A.entry.installation⟩

theorem different {A : Stage} {i j : Nat} (diff : i ≠ j)
    (raw : checkStep A.provider A.entry.source.language seed (witness i) = some (result i))
    (ok : (request A i j [1]).verify 0) : A.definition ≠ A.entry.source.language := by
  intro same
  have observed : checkStep A.provider A.definition seed (witness i) = some (result j) :=
    ((request A i j [1]).checked ok).2.2.1
  rw [same,raw] at observed
  exact diff (by simpa [result,DeclaredSteps.under] using observed)

theorem transported {A B : Object} (f : A ⟶ B) {i j : Nat}
    (ok : (request A.stage i j [1]).verify 0) :
    ∃ p, f.val.event (request A.stage i j [1]).event = some p ∧ Event.program B.stage p ∧
      p.start = f.val.term seed ∧ p.finish = f.val.term (result j) :=
  f.property.program _ ((request A.stage i j [1]).checked ok).1

def checks (A : Stage) (i : Nat) : Decode Unit := do
  let before := checkStep A.provider A.entry.source.language seed (witness i)
  let after := checkStep A.provider A.definition seed (witness i)
  let j := 1 - i
  unless before == some (result i) do throw "unexpected bare result"
  unless after == some (result j) do throw "lost the installed exchange"
  unless (request A i j [1]).verify 0 do throw "rejected the transported answer"
  if (request A i i [1]).verify 0 then throw "accepted an unmoved answer"
  if (request A i j [2]).verify 0 then throw "accepted the wrong inference"
  unless A.result.program.image.rules.toArray.size == A.entry.source.language.rewrites.length do
    throw "the installation changed the number of source positions"

/-- The caller's provider and search order are independent of
declaration interpretation. Both inputs use the same parsed module. -/
def run (input : ModuleGrammar.Files String) (rounds : Nat) : Decode Nat := do
  let some stages := Stage.inferred (provider 0) ModuleGrammar.Notation.source input .nominal
    .equational (fun _ => true) ContextualReduction.compatible rounds
    | throw "the parse chart did not close"
  if stages.isEmpty then throw "no checked reading"
  for A in stages do
    checks A 0
    checks {A with provider := provider 1,select := fun _ => false} 1
  return stages.length

#print axioms different
#print axioms transported

end Mettapedia.Validation.GSLT.ScopedStage
