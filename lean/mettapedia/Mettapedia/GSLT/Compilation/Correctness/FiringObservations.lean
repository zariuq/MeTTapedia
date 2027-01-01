module

public import Mettapedia.GSLT.Core.PolicyFamilySufficiency
public import Mettapedia.GSLT.Compilation.Correctness.ScopedContexts

/-!
# Which distinctions must survive compilation?

A use of a language specifies the evidence it keeps. To forget part of
a term, all terms with the same representation must offer the same
observations. The observation can retain an entire witness, one answer
class, or just the existence of an answer.

Preserving every possible open match is stricter. Even a single
unrestricted capture can recover the whole subject.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax Engine ReferenceStep
open Mettapedia.GSLT.Core (PolicyFamily)

namespace ScopedContexts

variable {α β : Type} (env : RelationEnv) (l : LanguageDef.Source)
  (mode : Reading) (select : Nat → Bool)

/-- One coordinate for each observable answer, with the full source of
that answer available to the observer. -/
def observations (see : Witness → Pattern → α) : PolicyFamily Pattern where
  Policy := α
  Result _ := Prop
  decide o s := ∃ w t, fires mode select (compile env l) s w t ∧ see w t = o

/-- Exact criterion on the authored reading for realizing all answers
of the emitted program through a given representation. -/
theorem sufficient_iff (see : Witness → Pattern → α) (view : Pattern → β) :
    (observations env l mode select see).SupportsReadout view ↔
      ∀ s s', view s = view s' → ∀ w t, StepValid env l s w t (policy env l mode) →
        ∃ w' t', StepValid env l s' w' t' (policy env l mode) ∧ see w' t' = see w t := by
  let : Nonempty Pattern := ⟨.bvar 0⟩
  rw [PolicyFamily.supportsReadout_iff_compatible]
  simp only [PolicyFamily.CompatibleReadout,PolicyFamily.PolicyEquivalent,observations,fires_iff]
  constructor
  · intro h s s' same w t step
    exact (h s s' same (see w t)) ▸ ⟨w,t,step,rfl⟩
  · intro h s s' same o
    apply propext
    constructor
    · rintro ⟨w,t,step,rfl⟩
      exact h s s' same w t step
    · rintro ⟨w,t,step,rfl⟩
      exact h s' s same.symm w t step

end ScopedContexts

namespace ScopedPatterns

def matchResults : PolicyFamily Pattern where
  Policy := RewriteRule
  Result _ := List Match.Bindings
  decide r := run (entry .schematic r)

private def captureAll : RewriteRule :=
  ⟨"Capture",[],[],.fvar "x",.fvar "x",none⟩

theorem all_matches_iff {β : Type} (view : Pattern → β) :
    matchResults.SupportsReadout view ↔ Function.Injective view := by
  let : Nonempty Pattern := ⟨.bvar 0⟩
  rw [PolicyFamily.supportsReadout_iff_compatible]
  constructor
  · intro h s t same
    have read (x : Pattern) : matchResults.decide captureAll x = [[("x",x)]] := by
      change [[("x",Substitution.liftBVars 0 0 x)]] = _
      rw [Substitution.liftBVars_zero]
    have result := h s t same captureAll
    rw [read,read] at result
    exact (Prod.mk.inj (List.cons.inj (List.cons.inj result).1).1).2
  · intro h s t same _
    rw [h same]

end ScopedPatterns

#print axioms ScopedContexts.sufficient_iff
#print axioms ScopedPatterns.all_matches_iff

end Mettapedia.GSLT.Compilation.Correctness
