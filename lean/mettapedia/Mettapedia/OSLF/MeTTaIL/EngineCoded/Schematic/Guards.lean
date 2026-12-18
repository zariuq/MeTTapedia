module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Passages
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Premises
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.ReferenceMatching

/-!
# Environments whose tuples are computable on codes

The environment of the public reading ranges over a family indexed by values with codes. Its tuples are computable
on codes when they are computable in the index, the relation and the request (`TuplesComputable`). Whether a name may
be omitted from the subject of a freshness premise is computable on codes (`independent_computable`). The guards,
requests and replies themselves are computed on codes, uniformly in the language, in `Uniform.Guards` and
`Uniform.Inputs`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.EngineCoded (freeVars_computable lowerBVars?_computable)
open CodeComputable

theorem optionAny_computable {α : Type} [Coded α] {option : α → Option Pattern} {test : α → Pattern → Bool}
    (hOption : CodeComputable option) (hTest : CodeComputable₂ test) :
    CodeComputable fun a => (option a).any (test a) :=
  (option_casesOn hOption (const false) hTest).of_eq fun a => by cases option a <;> rfl

/-! ## Base premises -/

variable {ι : Type} [Coded ι] (env : ι → RelationEnv)

/-- The tuples of a family of environments, computable on codes in the index, the relation and the request. -/
def TuplesComputable : Prop :=
  CodeComputable fun input : ι × String × List Pattern => (env input.1).tuples input.2.1 input.2.2

/-- Whether a name may be omitted from a subject, as computed on codes. -/
theorem independent_computable : CodeComputable₂ ReferenceStep.Guard.independent := by
  have onFree : CodeComputable fun input : (Pattern × Pattern) × String =>
      Substitution.checkFreshness ⟨input.2, input.1.1⟩ :=
    (not (list_contains stringCode_injective' (freeVars_computable.comp (fst.comp fst)) snd)).of_eq fun _ => rfl
  have onBound : CodeComputable fun input : (Pattern × Pattern) × ℕ =>
      (Substitution.lowerBVars? input.2 1 input.1.1).isSome :=
    option_isSome (lowerBVars?_computable.comp (pair (pair snd (const 1)) (fst.comp fst)))
  exact (casesOn (pattern := fun input : Pattern × Pattern => input.2)
    (onBVar := fun input index => (Substitution.lowerBVars? index 1 input.1).isSome)
    (onFVar := fun input name => Substitution.checkFreshness ⟨name, input.1⟩)
    (onApply := fun _ _ _ => false) (onLambda := fun _ _ _ => false) (onMultiLambda := fun _ _ _ _ => false)
    (onSubst := fun _ _ _ => false) (onCollection := fun _ _ _ _ => false) snd onBound onFree
    (const false) (const false) (const false) (const false) (const false)).of_eq fun input => by
    rcases input with ⟨subject, name⟩
    cases name <;> rfl

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
