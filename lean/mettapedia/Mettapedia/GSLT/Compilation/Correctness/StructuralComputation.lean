module

public import Mettapedia.GSLT.Compilation.Correctness.DependentBoundaries

/-!
# Structural computation in a sequent

Substituting an abstraction for a formal may create applications.
The rule instance and its displayed result have the same judgment
when these applications compute away. The fields are compared in the
same context. An inequality is about values, so it can be concluded for
other representatives of its two sides. An absence cannot: computing can
remove a name.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation.Standard (decoder)
variable {n : Nat} {ds : Signature}

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y

def agreesAt (fuel : Nat) (x y : Term n) : Bool :=
  (StructuralConversionSearch.compare decoder (fun _ => none)
    (headEq := Tower.rules.headEq) fuel x y).isSome

theorem agreesAt_sound {fuel : Nat} {x y : Term n} (ok : agreesAt fuel x y) :
    Conv Tower.rules.headEq x y Tower.rules.computation := by
  obtain ⟨proof,checked⟩ := Option.isSome_iff_exists.mp ok
  exact StructuralConversionSearch.compare_sound decoder (fun _ => none) fuel x y proof checked

def fields : Goal ds n → Goal ds n → Option (List (Term n × Term n))
  | .judgment c, .judgment d =>
    if c.index = d.index then some ((forward c.values).zip (forward d.values)) else none
  | .step x y, .step u v | .path x y, .path u v =>
    some [(x.type,u.type),(x.value,u.value),(y.type,v.type),(y.value,v.value)]
  | .equation a x y, .equation b u v | .apart a x y, .apart b u v => some [(a,b),(x,u),(y,v)]
  | _, _ => none

def computes (fuel : Nat) (x y : Sequent ds) : Bool :=
  if h : x.depth = y.depth then
    let g : Goal ds x.depth := h.symm ▸ y.goal
    decide ({x with goal := g} = y) &&
      ((fields x.goal g).any fun ps => ps.all fun p => agreesAt fuel p.1 p.2)
  else false

theorem computes_sound {fuel : Nat} {x y : Sequent ds} (ok : computes fuel x y) :
    ∃ (g : Goal ds x.depth) (ps : List (Term x.depth × Term x.depth)),
      {x with goal := g} = y ∧ fields x.goal g = some ps ∧
        ∀ p ∈ ps, Conv Tower.rules.headEq p.1 p.2 Tower.rules.computation := by
  unfold computes at ok
  split at ok
  · rename_i eq
    let g : Goal ds x.depth := eq.symm ▸ y.goal
    rw [Bool.and_eq_true] at ok
    obtain ⟨same,seen⟩ := ok
    change (fields x.goal g).any _ = true at seen
    cases h : fields x.goal g with
    | none => simp [h] at seen
    | some ps =>
      simp only [h,Option.any_some,List.all_eq_true] at seen
      exact ⟨g,ps,of_decide_eq_true same,h,fun p mem => agreesAt_sound (seen p mem)⟩
  · contradiction

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
