module

public import Mettapedia.GSLT.Compilation.BottomUp.ScopedGuard

/-!
# Deciding a fixed-target guard and delaying it when necessary

For a well-moded scheme the test returns a decision or a request for
more bindings. A decision is stable when more unknowns acquire values.
The controls include a flexible head applied to a bound argument, a
fixed mismatch, and a non-pattern application for which failure of
matching would give the wrong answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ScopedGuard

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill)
open Hosting.Premises.ModedInferences

namespace Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme.Examples

def lam : Term Unit := .node () (.cons 1 (.idx 0) .nil)
def star : Term Unit := .node () .nil

theorem ready_binder : Ready [] 0 atVariable := by
  intro n mem
  right
  exact mem

theorem scoped_decisions :
    check [] 0 atVariable star = some false ∧
    check [] 0 atVariable lam = none ∧
    check [(true,.idx 0)] 0 atVariable lam = some true ∧
    check [(true,star)] 0 atVariable lam = some false := by
  decide +kernel

/-- Instantiating the distinguished unknown as a rigid symbol and
testing once would lose the identity instance. -/
theorem one_valuation_misses :
    fill id (fun _ => star) 0 atVariable ≠ lam ∧
    fill id (fun _ => .idx 0) 0 atVariable = lam := by
  decide +kernel

theorem mode_is_needed :
    ¬ Ready [] 0 atTerm ∧ test [] 0 atTerm star = some false ∧
      check [] 0 atTerm star = none ∧
      ∃ v : Bool → Term Unit, fill id v 0 atTerm = star := by
  refine ⟨?_,by decide +kernel,by decide +kernel,fun _ => star,?_⟩
  · intro ready
    have wrong := ready true (by decide +kernel)
    simp [determined,atTerm_rigid] at wrong
    cases wrong
  · rfl

end Controls

end Mettapedia.GSLT.Compilation.BottomUp.ScopedGuard
