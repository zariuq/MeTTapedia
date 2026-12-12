module

public import Mettapedia.GSLT.Causality.SemiringFactDeltaTransport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.StepWeb.GradedStore
public import Mathlib.Algebra.Tropical.Basic

/-! # A binding is shared by every premise of a graded firing
Use the existing every-grain keep rule with its finite catalogue of
complete substitutions. This result is for one actual snapshot firing,
which retains the current store, not a saturation tick from a fixed seed. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBindingRound
open Mettapedia.GSLT.Causality.ResourceInteraction.Deltas
open StepWeb.GradedStore (KeepRule)
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space Presence)
variable {B G K : Type*} [DecidableEq G] [CommSemiring K] (r : KeepRule B G)

def layout : Layout r.system where
  args e := r.reads e.2
  exact _ := rfl

theorem firing (cat : Finset B) (old fresh : Space K G) :
    ⇑(r.fireOn cat (old+fresh)) =
      (⇑(r.fireOn cat old) + ⇑fresh) + increment r.system (layout r) (r.catalogue cat) (fun _ => 1) old fresh := by
  rw [r.fireOn_eq_add_kStep_zero,r.fireOn_eq_add_kStep_zero]
  have patch := step_change r.system (layout r) (r.catalogue cat) (0 : G → K) (fun _ => 1) old fresh
  rw [Finsupp.coe_add,← patch]
  abel

/-- An annotation observer that sees multiplication order cannot evaluate
an ordered read word by treating it as a bag. All premises are fresh,
so the difference is in the new contribution, not a cached old one. -/
theorem order_visible :
    let supply := fun r : Bool => if r then Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra.Controls.upper
                                  else Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra.Controls.lower
    (sweep 0 supply [true,false]).2 ≠ (sweep 0 supply [false,true]).2 := by
  simpa [sweep] using Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra.Controls.upper_mul_lower_ne

/-- One established proof at cost ten now has an alternative of cost two.
For two repeated premises the best old cost is twenty and the best new
cost four. No key entered the support at the improved premise. -/
theorem shorter_occupied :
    let cost := fun n : Nat => MinTropical.trop (n : WithTop Nat)
    let s := sweep (fun _ : Unit => cost 10) (fun _ => cost 2) [(),()]
    (cost 10 ≠ 0) ∧ s.1=cost 4 ∧ s.2=cost 4 := by decide

/-- Forgetting multiplicity also forgets whether a new proof arrived. -/
theorem no_delta_from_presence :
    ¬ ∃ decode : Presence → Presence → Presence, ∀ old fresh, decode old (old+fresh)=fresh := by
  rintro ⟨d,h⟩
  have no : d 1 1=0 := by simpa using h 1 0
  have yes : d 1 1=1 := by simpa only [show (1:Presence)+1=1 from rfl] using h 1 1
  exact (by decide : (0 : Presence) ≠ 1) (no.symm.trans yes)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedBindingRound
