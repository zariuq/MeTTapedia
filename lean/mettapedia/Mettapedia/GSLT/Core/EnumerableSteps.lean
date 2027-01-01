module

public import Mettapedia.GSLT.Core.ComputabilityClasses
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.ReferenceSteps

/-!
# Recursive enumerability of fixed-input steps

A GSLT has enumerable steps when a function computable on codes lists, for a
fuel bound and a term, finitely many successors, every successor at some fuel,
and distinct terms have distinct codes (`enumerable_of_fuelFrontier`).

The fixed-input executor lists derivations within each bound. This gives
enumerability for `ReferenceStep.Fixed.Step` when the relation environment
is computable on codes, including the empty environment. Conversely,
`RewritingUniversality.re_iff_steps` realizes every recursively enumerable
relation on numerals with that reading. For schematic requests, use the
public search and its agreement criterion in `ScopedComputability`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.EnumerableSteps

open Mettapedia.Computability
open ComputabilityClasses

/-- The steps of the theory are given by a fuel-indexed frontier computable on codes. -/
def FuelFrontier (G : GSLT.{0}) [Coded G.Term] : Prop :=
  ∃ frontier : ℕ → G.Term → List G.Term, CodeComputable₂ frontier ∧
    ∀ s t, G.Step s t ↔ ∃ fuel, t ∈ frontier fuel s

/-- A fuel-indexed frontier makes the steps enumerable: search for a fuel at
which the target is listed. -/
theorem enumerable_of_fuelFrontier {G : GSLT.{0}} [Coded G.Term]
    (injective : Function.Injective (code : G.Term → ℕ)) (listed : FuelFrontier G) : EnumerableSteps G := by
  obtain ⟨frontier, computable, exact⟩ := listed
  exact enumerableOnCodes_of_bounded injective computable exact

/-! ## Languages -/

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.PatternCode

/-- The fixed-input relation of a language, with equality as equations. -/
def referenceTheory (relEnv : RelationEnv) (language : LanguageDef.Source) : GSLT.{0} where
  Term := Pattern
  equations := equality Pattern
  rewrites := Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.Step relEnv language
  rewrites_resp_left := fun {_ _ u} same moved => by
    cases same
    exact ⟨u, moved, rfl⟩
  rewrites_resp_right := fun moved same => by
    cases same
    exact moved

instance (relEnv : RelationEnv) (language : LanguageDef.Source) : Coded (referenceTheory relEnv language).Term :=
  inferInstanceAs (Coded Pattern)

/-- Fixed-input steps are recursively enumerable for a computable relation environment. -/
theorem referenceSteps_enumerable (relEnv : RelationEnv) (relations : CodeComputable₂ relEnv.tuples)
    (language : LanguageDef.Source) : EnumerableSteps (referenceTheory relEnv language) :=
  Mettapedia.OSLF.MeTTaIL.EngineCoded.fixedStep_enumerable relEnv language relations

/-- Fixed-input steps with the empty provider are recursively enumerable on codes. -/
theorem referenceSteps_enumerable_closed (language : LanguageDef.Source) :
    EnumerableSteps (referenceTheory RelationEnv.empty language) :=
  referenceSteps_enumerable RelationEnv.empty ((CodeComputable.const []).of_eq fun _ => rfl) language

end Mettapedia.GSLT.EnumerableSteps

#print axioms Mettapedia.GSLT.EnumerableSteps.referenceSteps_enumerable
#print axioms Mettapedia.GSLT.EnumerableSteps.referenceSteps_enumerable_closed
