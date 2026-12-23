module

public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Schemas
public import Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.LibraryReplay
public import Mettapedia.Languages.Lean.Spec.Versions.ReplayControls

/-! # Separating ordinary declarations, blocks, equations and visibility -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised.Controls

open Mettapedia.Languages.Lean.Spec
open Revision Revision.Theory Revision.ReplayControls Revision.OpacityControls
open CheckControls
open Revision.Core (Event result)

def library : Library := collect Theory.empty Library.empty basis
def newTheory := result Theory.empty basis

theorem built : Builds AxiomPolicy.standard newTheory library :=
  from_empty accepted

/-- The example contains an inductive family, the quotient, an axiom,
an ordinary definition, an opaque value and a theorem. -/
theorem exported :
    Schema.declared `propIdentity 0 statement ∈ library.schemas .safe ∧
    Schema.declared `unseen 0 tNat ∈ library.schemas .safe ∧
    Schema.equation 0 (.const `one []) (recApp (tS tZ)) tNat ∈ library.schemas .safe ∧
    Schema.equation quotEqn.uvars quotEqn.lhs quotEqn.rhs quotEqn.type ∈ library.schemas .safe := by
  decide +kernel

theorem hidden_bodies :
    Schema.equation 0 (.const `propIdentity []) evidence statement ∉ library.schemas .safe ∧
    Schema.equation 0 (.const `unseen []) (.const `one []) tNat ∉ library.schemas .safe ∧
    Schema.declared `one 1 tNat ∉ library.schemas .safe := by
  decide +kernel

theorem duplicate_refused {arity : Nat} {A v : Expr} :
    ¬ Admits AxiomPolicy.standard newTheory (.constant (.defnInfo `one arity A v .safe)) := by
  intro admitted
  have empty := (built.exact_library.2.unused_iff (n := `one)).mpr (constant_iff.mp admitted).1
  exact absurd empty (by decide +kernel)

theorem standalone_constructor {p : AxiomPolicy} {t : Theory} {n U A I i k fields risk} :
    ¬ Admits p t (.constant (.ctorInfo n U A I i k fields risk)) := by
  intro admitted
  cases (constant_iff.mp admitted).2.2

theorem standalone_recursor {p : AxiomPolicy} {t : Theory} {n U A names k i motives minors rules isK risk} :
    ¬ Admits p t (.constant (.recInfo n U A names k i motives minors rules isK risk)) := by
  intro admitted
  cases (constant_iff.mp admitted).2.2

theorem premature_quotient (p : AxiomPolicy) :
    ¬ Admits p Theory.empty .quotient := by
  intro admitted
  have h := (quotient_iff.mp admitted).1.2.1
  simp [Theory.empty,EqInstalled,Env.empty] at h

def mutualLibrary := collect Theory.empty Library.empty [selfPair]

theorem mutual_built : Builds unsafePolicy (result Theory.empty [selfPair]) mutualLibrary :=
  from_empty unsafe_choices.2.1

theorem safety :
    Schema.declared `first 0 (.sort (.succ .zero)) ∈ mutualLibrary.schemas .unsafe ∧
    mutualLibrary.schemas .safe = [] := by
  decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.LeanDeclarations.Revised.Controls
