module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SignatureHeaders

/-!
# Keeping the computations of one component

A component supplies the origins of computational laws. The union
supplies the declarations and feature permissions. Every law in
the component was already enabled there, so adding the other
headers cannot change which computations are active.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)

namespace IndependentSignatures

variable {a t : Theory} {df : Equation}

def keeping (a t : Theory) := { t with registered := a.registered }

theorem includes (more : Grows a t) : Grows a (keeping a t) where
  revision := more.revision
  projection := more.projection
  names := more.names
  features := more.features
  equations _ _ h := h

theorem included (more : Grows a t) : Grows (keeping a t) t where
  revision := rfl
  projection := rfl
  names := Env.LE.refl _
  features _ _ h := h
  equations := more.equations

theorem laws (more : Grows a t) (valid : a.Valid) : (keeping a t).equations df ↔ a.equations df := by
  refine ⟨?_,fun h => (includes more).laws h⟩
  rintro ⟨o,seen,_⟩
  exact ⟨o,seen,valid.active seen⟩

theorem closed (more : Grows a t) (valid : t.Valid) :
    EnvClosed (keeping a t).visible (keeping a t).equations where
  type_closed := valid.hidden.type_closed
  value_closed := valid.hidden.value_closed
  eqn_closed h := valid.hidden.eqn_closed ((included more).laws h)

theorem no_registrations (t : Theory) (valid : a.Valid) (quiet : ∀ df, ¬ a.equations df) :
    keeping a t = headers t := by
  have eq := congrArg Theory.registered (fixed valid quiet)
  unfold keeping headers
  rw [← eq]
  rfl

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
