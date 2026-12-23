module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedBranchingGrowth
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitFields

/-!
# Two compiled proofs under the same binder

The installed SplitRequests program has an explicit Body rule and a
Leaf rule. The contextual policy also admits a visit to the body of
Box. On Box(λx.Step(x)) both routes return Box(λx.Return(x)).
The first uses an ordered step premise. The second opens the port
and fires Leaf there, retaining its opening name in the event.
A proof observer separates them before and after the round trip.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Exchange.Box

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram LaxRelFunctor)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Split (stage entry)
open Ordered.Split.OpenJob (beginAt endAt leafRule body book rules single_matched single_reduced)
open Mettapedia.GSLT.Control (FramedAt Selected)

abbrev installed := stage .empty
def fromBody (p : Pattern) := beginAt .source p
def toBody (p : Pattern) := endAt .source p
def leaf (p : Pattern) := Witness.rule 2 [("x",p)] []
def before := body.wrap (fromBody (.bvar 0))
def after := body.wrap (toBody (.bvar 0))

theorem leaf_checked (p : Pattern) :
    StepValid installed.provider installed.definition (fromBody p) (leaf p) (toBody p) := by
  refine .rule (rule := leafRule .source) (final := [("x",p)]) ?_ ?_ (.nil _) ?_
  · change entry.language.rewrites[2]? = _
    rw [rules]
    rfl
  · have eq := single_matched .source p
    exact eq.symm ▸ List.mem_singleton_self _
  · exact single_reduced .source p

def proof := body.proof (fromBody (.bvar 0)) (toBody (.bvar 0)) (leaf (.bvar 0))

theorem body_checked : StepValid installed.provider installed.definition before proof after := by
  have found : installed.definition.rewrites[body.index]? = some body.written := by
    change entry.language.rewrites[body.index]? = _
    rw [rules]
    rfl
  exact (body.valid found _ _ _ none).mpr (leaf_checked _)

def direct : Firing installed := ⟨root before proof after,root_program body_checked⟩

def opened (n : String) : Event :=
  ⟨before,before,[.port 0],
    ⟨[[n]],fromBody (.fvar n),leaf (.fvar n),toBody (.fvar n)⟩,after,after,0,0⟩

theorem at_name (n : String) : Event.declared installed
    (fromBody (.fvar n)) (leaf (.fvar n)) (toBody (.fvar n)) :=
  stepValid_equational_of_presentation _ _ (leaf_checked _)

theorem port_checked (n : String) : Event.program installed (opened n) := by
  refine (Event.check_iff _ _).mpr ⟨rfl,?_,rfl⟩
  let b := fromBody (.bvar 0)
  let c := toBody (.bvar 0)
  refine Selected.port (n := 1) (b := .lambda none b)
    (body := b) (body' := c) (args := [.lambda none b]) (i := 0)
    (c := "Box") (a := []) (p := ⟨[],fromBody (.fvar n),leaf (.fvar n),toBody (.fvar n)⟩)
    (opened := fun _ => ()) [] [n] rfl rfl rfl ?_ rfl (by simp) (by simp) ?_
  · intro xs hx _ _
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hx
    refine FramedAt.root ⟨leaf (.fvar x),?_⟩
    simpa [b,c,LanguageDef.NamedFreeContext.openNames, Substitution.openBVar, fromBody, toBody, beginAt, endAt] using at_name x
  · simpa [b,c,LanguageDef.NamedFreeContext.openNames, Substitution.openBVar, fromBody, toBody, beginAt, endAt]
      using Selected.root (F := installed.places) (at_name n)

def atPort (name : String) : Firing installed := ⟨opened name,port_checked name⟩

theorem different (n : String) : atPort n ≠ direct := by
  intro eq
  have h := congrArg (fun e : Firing installed => e.val.place) eq
  exact List.cons_ne_nil _ _ h

noncomputable def exchangeWith (n : String) := swap direct (atPort n) rfl

theorem alternatives (n : String) :
    Growth.alternatives (arrow (exchangeWith n)) (unit direct) =
      {unit direct,unit (atPort n)} :=
  exact_pair direct (atPort n) rfl

theorem moves (n : String) : (exchangeWith n).flip direct ≠ direct := by
  exact fun eq => different n ((swap_first direct (atPort n) rfl).symm.trans eq)

theorem ongoing (n : String) :
    histories.Absorbs (stages (exchangeWith n) ℕ) ∧
    ¬ Growth.Unique (stages (exchangeWith n) ℕ) := by
  let u := exchangeWith n
  refine ⟨absorbs u,fun h => ?_⟩
  let v : (0 : ℕ) ⟶ 1 := homOfLE (by decide)
  exact ambiguous u v (by decide) direct (moves n) (fun p _ _ => (h v p).unique)

/-- At the last version, using the terminal proof class as a context
for substitution can identify the two proofs across an identity map. -/
theorem obstruction (n : String) :
    ¬ histories.Absorbs (stopped (exchangeWith n)) :=
  not_absorbing (exchangeWith n) direct (moves n)

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Exchange.Box
