module

public import Mettapedia.GSLT.LanguageDef.DefinitionalAdmission

/-!
# First-order definition metadata controls

An explicit arity-zero declaration still describes an ordinary value.
Applications retain their arguments even when neither endpoint binds a name.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DefinitionalRawnessControls
open Mettapedia.OSLF.MeTTaIL.Syntax
open DefinitionalEquations EquationSemantics SortedFirstOrderRules

def row : Row := ⟨"Identity",["x"],.fvar "x"⟩
def equation (specification : RuleBindingSpec) : Equation :=
  ⟨"identity",[],[],.apply "Identity" [.fvar "x"],.fvar "x",some specification⟩

theorem defines (specification : RuleBindingSpec)
    (arity : nullary (equation specification)) : Defines (equation specification) row :=
  ⟨rfl,rfl,rfl,arity⟩

theorem formed : row.WellFormed :=
  ⟨by decide, .metavariable (by simp [row])⟩

theorem metadata_is_readable (specification : RuleBindingSpec)
    (arity : nullary (equation specification)) : readsRaw (equation specification) = true :=
  readsRaw_of_defines (defines specification arity) formed

theorem metadata_row_recognized (specification : RuleBindingSpec)
    (arity : nullary (equation specification)) : rowOf? (equation specification) = some row :=
  rowOf?_complete (defines specification arity)

def explicitSpecification : RuleBindingSpec := ⟨[("x",[])],[]⟩

theorem explicit_metadata_is_readable : readsRaw (equation explicitSpecification) = true :=
  readsRaw_of_defines (defines explicitSpecification rfl) formed

theorem explicit_metadata_row_recognized : rowOf? (equation explicitSpecification) = some row :=
  rowOf?_complete (defines explicitSpecification rfl)

/-- The equation has the same two syntax trees as the identity,
but applies its parameter to a different argument on each side. -/
def application : Equation :=
  { equation ⟨[("x",[.base "T"])],
      [⟨"x",.left,[0],[.apply "A" []]⟩, ⟨"x",.right,[],[.apply "B" []]⟩]⟩ with
    typeContext := [("x",.base "T")] }

theorem application_requires_its_arguments :
    Mettapedia.OSLF.MeTTaIL.Match.binderFree application.left ∧
    Mettapedia.OSLF.MeTTaIL.Match.binderFree application.right ∧
    readsRaw application = false ∧ rowOf? application = none := by decide +kernel

theorem application_is_no_definition : ¬ Defines application row := by
  intro d
  have wrong := (rowOf?_complete d).symm.trans application_requires_its_arguments.2.2.2
  contradiction

def binderEquation (specification : RuleBindingSpec) : Equation :=
  ⟨"binder",[],[],.lambda "x" (.fvar "body"),.fvar "body",some specification⟩

theorem binder_requires_declared_route (specification : RuleBindingSpec) :
    readsRaw (binderEquation specification) = false := rfl

theorem binder_row_refused (specification : RuleBindingSpec) :
    rowOf? (binderEquation specification) = none := rfl

#print axioms metadata_is_readable
#print axioms metadata_row_recognized
#print axioms binder_requires_declared_route
end Mettapedia.GSLT.LanguageDef.DefinitionalRawnessControls
