module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedGrades
public import Mettapedia.GSLT.Compilation.Correctness.ObservationControls

/-!
# Controls for declaration grades

Two steps charge noncommuting operations. A declared alias gives two
output spellings of a single event. A growing diagram tests descent of
the positive-weight observation before and after a final reindexing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.GradeObservations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate)
open Mettapedia.GSLT.LanguageDef (WeightedRuleDecl)
open ScopedPremiseCorrespondence.Controls (atom)
open CallConversion.Examples (aliasLaw first)
open ScopedGrades
open IndExecution (Language)
open ScopedHistories (Instance Fired Source fired_iff written executed histories)
open Core.InteractionComposition (EventPath)

abbrev a := atom "A"
abbrev b := atom "B"
abbrev c := atom "C"

def back : RewriteRule := ⟨"Back",[],[],c,b,none⟩

abbrev counter : Language :=
  ⟨⟨LanguageDef.Source.ofRows "Counter" [] [] [aliasLaw] [first,back],
     Engine.RelationEnv.empty, .equational⟩, fun _ => true⟩

def toC : Instance := ⟨b,c,[],[]⟩
def toB : Instance := ⟨c,b,[],[]⟩

theorem alias_ab : counter.stage.source.Equiv a b := by
  refine ⟨1, .rel _ _ (.apply .hole (.inr ?_))⟩
  refine ⟨aliasLaw,List.mem_singleton_self _,.forward,0,?_⟩
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_left (by decide +kernel)]
  exact ⟨by decide +kernel, [], by decide +kernel, [], [], .equationalNil _, by decide +kernel⟩

theorem forward : Source counter 0 b c toC :=
  ⟨counter.stage.source.equations.iseqv.refl _,
    .equationalRule (rule := first) (final := []) (by decide +kernel) (by decide +kernel)
      (.equationalNil _) (by decide +kernel), counter.stage.source.equations.iseqv.refl _⟩

theorem backward : Source counter 1 c b toB :=
  ⟨counter.stage.source.equations.iseqv.refl _,
    .equationalRule (rule := back) (final := []) (by decide +kernel) (by decide +kernel)
      (.equationalNil _) (by decide +kernel), counter.stage.source.equations.iseqv.refl _⟩

def there : EventPath (written counter) b c :=
  .cons (site := (0 : Nat)) (middle := c) ⟨toC,forward⟩ (.nil _)

def again : EventPath (written counter) c b :=
  .cons (site := (1 : Nat)) (middle := b) ⟨toB,backward⟩ (.nil _)

def order : List (WeightedRuleDecl (Function.End ℕ)) :=
  [⟨"First", Nat.succ⟩,⟨"Back", fun n => 2 * n⟩]

def atOne {x y : Pattern} (p : EventPath (written counter) x y) :=
  (cost (authored counter order) .inert ((histories counter x y p).sites _)).map (· 1)

/-- The histories act differently even though each contains each label
exactly once. -/
theorem order_matters :
    atOne (there.append _ again) = some 3 ∧ atOne (again.append _ there) = some 4 := by
  decide +kernel

/-- Missing, free and explicitly zero have three different readings. -/
theorem charges_differ :
    let p := (histories counter _ _ (there.append _ again)).sites _
    let one : List (WeightedRuleDecl ℕ) := [⟨"First",2⟩]
    charges (authored counter one) .inert p = none ∧
    charges (authored counter one) .free p = some [2,1] ∧
    charges (authored counter (one ++ [⟨"Back",0⟩])) .inert p = some [2,0] := by
  decide +kernel

theorem two_spellings_one_charge :
    Fired counter 1 c b toB ∧ Fired counter 1 c a toB ∧
    ∃! z, (test .inert counter [⟨"Back",3⟩]).observed (Fired counter) 1 c z toB ∧
      (test .inert counter [⟨"Back",3⟩]).weight 1 toB = 3 := by
  have actual := (fired_iff _ _ _ _ _).mpr backward
  have other : Fired counter 1 c a toB := (fired_iff _ _ _ _ _).mpr
    ⟨backward.1,backward.2.1,counter.stage.source.equations.iseqv.symm alias_ab⟩
  exact ⟨actual,other,once .inert counter [⟨"Back",3⟩] Empty.elim (fun _ _ => ()) other rfl⟩

theorem zero_is_available :
    let d := test .inert counter [⟨"Back",0⟩]
    d.observed (Fired counter) 1 c b toB ∧ d.weight 1 toB = 0 ∧
      ¬ (test (.inert (V := ℕ)) counter []).observed (Fired counter) 1 c b toB :=
  ⟨⟨(fired_iff _ _ _ _ _).mpr backward,rfl,rfl⟩,rfl,
    omitted (.inert (V := ℕ)) counter [] Empty.elim (fun _ _ => ()) (i := 1) rfl c b toB⟩


section Growth

open _root_.CategoryTheory
open IndexedOperational.OperationalColimits (theory)
open ScopedMaps.Forward (atStage data system)
open ObservationControls.Change (X diagonal counting counted enabled counted_growth)
open WeightedAdequacy (supportTest)

local instance : SmallCategory (ℕ × ℕ) := Preorder.smallCategory _

/-- A finite-stage predicate can fail descent even with the free unit
grade everywhere. The added equation in the growing system enables the
request at the second stage. The final tail has a coherent observation. -/
theorem descent_changes :
    let Y := X.reindex diagonal.functor
    (¬ ∃! Q : EquationPredicate (theory (system X)), ∀ i x,
      Q.val (atStage X i x) ↔ Enabled (.free (V := ℕ)) (data (X.F.obj i)) [] x) ∧
    (∃! Q : EquationPredicate (theory (system Y)), ∀ i x,
      Q.val (atStage Y i x) ↔ Enabled (.free (V := ℕ)) (data (X.F.obj (diagonal.functor.obj i))) [] x) := by
  intro Y
  have yes (i : X.I) : Enabled (.free (V := ℕ)) (data (X.F.obj i)) [] =
      (counting i).computed.sat supportTest enabled :=
    funext fun x => propext ((enabled_free_iff _ _).trans (counted i x).symm)
  simp only [yes]
  exact counted_growth

end Growth

end Mettapedia.GSLT.Compilation.Correctness.GradeObservations
