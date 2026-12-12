module

public import Mettapedia.GSLT.Compilation.Uniform.LoweringStrengthening

/-!
# Controls: the compiler's lowering is strengthening

The clauses of scopes and of lowering form a lowering program, and on the erasure of a weakened term they derive
the erasure of the term it was weakened from.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.LoweringStrengtheningControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Relations)
open RootRewritesOnTheStep (encode numeral)
open DemandTransformation (Clause Derives)
open ScopeClauses (LowerProgram ScopeProgram scopeClauses lowerClauses scopeClauses_relation lowerClauses_relation
  lowerRelation)
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.PatternPresentation
open LoweringStrengthening (lowers_strengthenT)

/-- The clauses of scopes and of lowering. -/
def loweringProgram : List Clause := scopeClauses ++ lowerClauses

theorem loweringProgram_lowers : LowerProgram loweringProgram := by
  refine ⟨⟨fun c inside => List.mem_append_left _ inside, fun c inside low high => ?_⟩,
    fun c inside => List.mem_append_right _ inside, fun c inside low high => ?_⟩
  · rcases List.mem_append.mp inside with inScope | inLower
    · exact inScope
    · have bounds := lowerClauses_relation c inLower
      simp only [ScopeClauses.subtractRelation, ScopeClauses.instantiateListRelation] at bounds high
      omega
  · rcases List.mem_append.mp inside with inScope | inLower
    · have bounds := scopeClauses_relation c inScope
      simp only [ScopeClauses.atMostRelation, ScopeClauses.instantiateListRelation, ScopeClauses.subtractRelation]
        at bounds low
      omega
    · exact inLower

/-- **The lowering of a weakened term is the term it was weakened from**, as the clauses derive it. -/
theorem lowers_weakened {R : Relations} {Γ : Ctx patSig} {s : PatSrt} (t : Term patSig Γ s) :
    Derives R loweringProgram lowerRelation (.app (.app (numeral 0) (numeral 1)) (encode (erase (weaken
      (t := PatSrt.pat) t)))) (encode (erase t)) :=
  lowers_strengthenT loweringProgram_lowers shiftsAtBy_succ (unweaken patSig PatSrt.pat)
    (strengthenT_rename (unweaken patSig PatSrt.pat) t)

#print axioms loweringProgram_lowers
#print axioms lowers_weakened

end Mettapedia.GSLT.Compilation.Uniform.LoweringStrengtheningControls
