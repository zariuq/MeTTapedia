module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualInformation
public import Mettapedia.OSLF.Syntax.ContextualFamilySupport

/-!
# A private binding and a shared equality

Two unknowns have the same contextual arity, possibly with parameters.
Equating them determines the private one uniquely given the public one.
If both are public the very same equation removes joint possibilities.
Each individual projection still has every previous value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualBindingVisibility

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open ContextualFrameUnifier (Models)
open ContextualInformation (ConservativeOn)

variable {S : Signature} (arity : MetaArity S)
  {Future : Type} {future : Future → MetaArity S}

abbrev ports (_ : Bool) : MetaArity S := arity

def aliasEquation : EquationStore (Term (signature S (ports arity)) arity.1 arity.2) :=
  [(generator (ports arity) false, generator (ports arity) true)]

theorem models_iff (y : Assignment (ports arity) future) :
    Models y (aliasEquation arity) ↔ y false = y true := by
  simp [Models, aliasEquation, instantiate_generator]

/-- A fresh alias is a functional extension in every future frame. -/
theorem unique_extension (visible : Bool) (x : Assignment (ports arity) future) :
    ∃! y : Assignment (ports arity) future, Models y (aliasEquation arity) ∧ y visible = x visible := by
  refine ⟨fun _ => x visible, ⟨(models_iff arity _).mpr rfl, rfl⟩, ?_⟩
  rintro y ⟨model, value⟩
  have same := (models_iff arity y).mp model
  funext i
  rw [← value]
  cases i <;> cases visible <;> first | rfl | exact same | exact same.symm

theorem private_binding (visible : Bool) :
    ConservativeOn (· = visible) [] (aliasEquation arity) := by
  intro F f x _
  obtain ⟨y, ⟨model, value⟩, _⟩ := unique_extension arity visible x
  exact ⟨y, model, fun i h => by subst i; exact value⟩

/-- Keeping both identities public distinguishes this tell from a private let.
The two original generators witness the lost joint possibility. -/
theorem shared_equality :
    ¬ ConservativeOn (· ∈ (Set.univ : Set Bool)) [] (aliasEquation arity) := by
  intro keep
  obtain ⟨y, model, agree⟩ := keep Bool (ports arity) (generator (ports arity))
    (by simp [Models])
  have same := (agree false (Set.mem_univ _)).symm.trans
    (((models_iff arity y).mp model).trans (agree true (Set.mem_univ _)))
  have names := congrArg (fun t : Term (signature S (ports arity)) arity.1 arity.2 => support t) same
  simp only [support_generator] at names
  contradiction

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ContextualBindingVisibility
