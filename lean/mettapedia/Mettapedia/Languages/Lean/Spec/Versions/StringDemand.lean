module

public import Mettapedia.Languages.Lean.Spec.Versions.StringObservations
public import Mettapedia.Languages.Lean.Spec.Versions.DemandImage

/-!
# A demand for the bytes of a string

Keep the original proof of validity, expressed as projection one.
Its domain mentions the old bytes. The field comparison transports
that domain. The structural judgment therefore works with any
expression realizing the string observations. There is no axiom
for a literal spelling or for the name of the encoding function.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text

open Bytes DemandImage

variable {t : Theory} {Γ : List LocalDecl} {k : Constructors}
    {e b x y T : Expr} {s : String}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

theorem Observed.expose (seen : Observed t k Γ s e b) (yes : compareExpanded t k) :
    J e (Text.mk (expand k (utf8 s)) (evidence e)) typeOf := by
  obtain ⟨text,array⟩ := Bool.and_eq_true_iff.mp yes
  exact as_pair text seen.typed (.trans seen.octets (seen.content.to_constructor array))

/-- The caller need not inspect the original proof term when following
the new application. It occurs as an unchanged projection in the image. -/
theorem Observed.question (seen : Observed t k [] s e b) (yes : compareExpanded t k)
    (closed : EnvClosed t.visible t.equations) (paths : Plan t 0 .safe Γ e typeOf x T) :
    J (fixed e (Text.mk (expand k (utf8 s)) (evidence e)) x) y T ↔ J x y T :=
  paths.closed_equivalent closed (seen.expose yes)

/-- Access to the field alone is insufficient to synthesize this comparison
when the theory's eta permission has changed. -/
theorem disabled (denied : t.allow Features.eta stringName = false) :
    compareExpanded t k = false := by simp [compareExpanded,compareString,denied]

theorem requires_observed_data (yes : compareExpanded t k) :
    reads t = true ∧ payload t k = true ∧ t.revision = .v438 := by
  obtain ⟨text,array⟩ := Bool.and_eq_true_iff.mp yes
  have active := (Bool.and_eq_true_iff.mp array).1
  exact ⟨(Bool.and_eq_true_iff.mp text).1,active,(payload_sound active).revision⟩

end Mettapedia.Languages.Lean.Spec.Revision.Text
