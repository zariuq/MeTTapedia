module

public import Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings
public import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource
meta import Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings
meta import Mettapedia.GSLT.Compilation.Correctness.ModuleGrammarSource

/-!
# Exhaustive and unresolved readings of ordinary declarations

The checks use the grammar's module reader and then the typed family
of the selected theory. They distinguish a forced inconsistent use,
a change of result sort, and a context still open for inference.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings.Examples

open AuthoredCompilation (Family)

abbrev Summary := List (String × Option Nat)

def catalogue (a : Family) : Summary × Summary :=
  let rules := (List.finRange a.signature.rewrites.length).map fun i =>
    ((a.signature.rewrites.get i).name,(rewrites a.source.literals a.reading i).map List.length)
  let laws := (List.finRange a.signature.equations.length).map fun i =>
    ((a.signature.equations.get i).name,(equations a.source.literals a.reading i).map List.length)
  (rules,laws)

def exampleSource :=
  "Module Fields {
     Theory Uses() {
       Types { Input; Output; }
       Terms {
         A . |- \"a\" : Input;
         F . p:Input |- \"f\" p : Input;
         G . p:Output |- \"g\" p : Output;
         H . p:Input |- \"h\" p : Output;
       }
       Rewrites {
         Bad : \"F\"(x) ~> \"G\"(x);
         Good . x:Input |- \"F\"(x) ~> \"H\"(x);
         Omitted : \"F\"(x) ~> \"H\"(x);
         Unbound . |- #0 ~> \"A\";
       }
       Equations {
         BadLaw . x:Input |- \"F\"(x) = \"G\"(x);
         GoodLaw . x:Input |- \"F\"(x) = x;
       }
     }
     theory Uses()
   }"

/-- The inferred context succeeds for Omitted despite the absence
of an exhaustive result. Good changes the result sort while keeping
the shared operand at one sort. -/
def inspect : Option (Summary × Summary × List Nat) := do
  let [(_,e)] ← ModuleGrammar.Notation.reader.entries 4096 ⟨[],exampleSource⟩ .nominal | none
  let a ← (Family.read e []).toOption
  let (rules,laws) := catalogue a
  let listed := DeclarationFamilies.rewrites a.source.literals a.reading 0
  return (rules,laws,listed.map fun row => row.2.length)

#guard inspect == some
  ([("Bad",some 0),("Good",some 1),("Omitted",none),("Unbound",some 0)],
   [("BadLaw@0",some 0),("GoodLaw@0",some 1)],[0,1,1,0])

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource

def fields : Sorts := fun _ => none
def pending : SortInference.Problem fields String := {next := 1}

/-- An empty finite stock gives no answers, although either parameter
can discharge this same open problem. -/
theorem empty_stock :
    SortEnumeration.choices pending [] = [] ∧ assignments pending = none ∧
    FamilyFormation.Solved pending [.param "A"] ∧ FamilyFormation.Solved pending [.param "B"] := by
  have a : FamilyFormation.Solved pending [.param "A"] :=
    (FamilyFormation.solved_iff ..).mpr (by decide +kernel)
  have b : FamilyFormation.Solved pending [.param "B"] :=
    (FamilyFormation.solved_iff ..).mpr (by decide +kernel)
  have unknown := unresolved_of_two a b (by decide +kernel)
  exact ⟨without_stock unknown,unknown,a,b⟩

#print axioms empty_stock

/-- A parameter reused in the result and in an argument of a binder
has to solve both equations. The variable numbered zero is an
inference unknown. The parameter `A` is rigid. -/
def shared (result : Unification.Open fields String) : SortInference.Problem fields String :=
  let x := Ty.param (.inr 0)
  let a := Ty.param (.inl "A")
  {next := 1, constraints := [(.arrow x x, .arrow a result)]}

theorem shared_unique (ts : List (Ty fields String)) :
    FamilyFormation.Solved (shared (.param (.inl "A"))) ts ↔ ts = [.param "A"] := by
  have found : assignments (shared (.param (.inl "A"))) = some [[.param "A"]] := by
    decide +kernel
  simpa only [List.mem_singleton] using solved_iff _ found ts

theorem shared_clash (ts : List (Ty fields String)) :
    ¬ FamilyFormation.Solved (shared (.param (.inl "B"))) ts := by
  have absent : assignments (shared (.param (.inl "B"))) = some [] := by decide +kernel
  exact fun h => List.not_mem_nil ((solved_iff _ absent ts).mp h)

theorem shared_cycle (ts : List (Ty fields String)) :
    ¬ FamilyFormation.Solved ({pending with constraints :=
      [(.param (.inr 0), .collection .hashBag (.param (.inr 0)))]}) ts := by
  have absent : assignments ({pending with constraints :=
      [(.param (.inr 0), .collection .hashBag (.param (.inr 0)))]}) = some [] := by decide +kernel
  exact fun h => List.not_mem_nil ((solved_iff _ absent ts).mp h)

#print axioms shared_unique
#print axioms shared_clash
#print axioms shared_cycle

end Mettapedia.GSLT.Compilation.Correctness.DeterminedReadings.Examples
