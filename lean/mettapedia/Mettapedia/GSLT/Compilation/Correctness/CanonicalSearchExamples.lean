module

public import Mettapedia.GSLT.Compilation.Correctness.CanonicalSearch
public import Mettapedia.GSLT.Compilation.Correctness.ComparisonAndReplayExamples
public meta import Mettapedia.GSLT.Compilation.Correctness.CanonicalSearch
public meta import Mettapedia.GSLT.Compilation.Correctness.ComparisonAndReplayExamples

/-!
# An effective filtered category with a nontrivial endomorphism

There is one stage and an idempotent arrow. The arrow identifies the
two caller variables of a typed theory. The identity arrow still keeps
them distinct. A finite open sequent true only after that identification
tests both the canonical presentation and the search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Canonical.Examples

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open ContextualPresentation (Interpretation Provable)
open ContextualPresentation.Examples (A param first no_open_answer)
open Mettapedia.OSLF.Binding.ContextualFamily (generator)

inductive Point where | state

instance : SmallCategory Point where
  Hom _ _ := Bool
  id _ := false
  comp f g := f || g
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> rfl

instance : IsFiltered Point where
  nonempty := ⟨.state⟩
  cocone_objs _ _ := ⟨.state,false,false,trivial⟩
  cocone_maps _ _ f g := ⟨.state,true,by cases f <;> cases g <;> rfl⟩

instance : Encodable (Edge Point) where
  encode e := if e.2.2 then 0 else 1
  decode
    | 0 => some ⟨.state,.state,true⟩
    | 1 => some ⟨.state,.state,false⟩
    | _ => none
  encodek := by
    rintro ⟨_,_,f⟩
    cases f <;> rfl

def identify : A ⟶ A where
  forms := (Interpretation.ident A).forms
  proof := (Interpretation.ident A).proof
  assign _ := generator A.frame.arity false

theorem idempotent : identify ≫ identify = identify := by
  refine Interpretation.ext (f := identify ≫ identify) (g := identify)
    identify.forms.ident_comp ?_
  intro i
  cases i <;> rfl

abbrev diagram : IndDiagram ContextualPresentation where
  I := Point
  F :=
    { obj := fun _ => A
      map := fun f => if f then identify else 𝟙 A
      map_id := fun _ => rfl
      map_comp := by
        intro _ _ _ f g
        cases f <;> cases g
        · exact (Category.id_comp _).symm
        · exact (Category.id_comp _).symm
        · exact (Category.comp_id _).symm
        · exact idempotent.symm }

def index : Paths Point := (Paths.of Point).obj .state
def action : index ⟶ index := (Paths.of Point).map true

theorem idempotence_only :
    (presentation Point).relation (action ≫ action) action ∧
      ¬ (presentation Point).relation action (𝟙 index) := by
  rw [relation]
  exact ⟨rfl,by intro h; cases h⟩

def trial : Nat → Bool :=
  inferences diagram (fun _ => first) [index] (by simp) []
    (fun _ : Bool => ⟨index,by simp⟩) param (fun _ : Fin 1 => [false]) (fun _ => true)

theorem at_limit : Provable diagram (fun _ : Bool => Point.state) param [false] true := by
  have found := (inferences_iff diagram (fun _ => first) [index] (by simp) []
    (by intro n h; contradiction) (fun _ : Bool => ⟨index,by simp⟩) param
    (fun _ : Fin 1 => [false]) (fun _ => true)).mp
  exact found (show ∃ n, trial n = true from ⟨4,by decide +kernel⟩) 0

#guard !trial 2
#guard trial 4

#print axioms idempotence_only
#print axioms no_open_answer
#print axioms at_limit

end Mettapedia.GSLT.Compilation.Correctness.PresentedRoutes.Canonical.Examples
