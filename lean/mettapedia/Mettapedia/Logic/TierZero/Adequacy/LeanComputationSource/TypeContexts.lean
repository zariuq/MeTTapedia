module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeFormation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackContexts

/-!
# Valid contexts under the conversion rules

Every domain introduced from an inhabitant or a typed function
is formed. A local value is checked before it is added to the
context, so even values exposing a product have formed components.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (DefinitionSafety Name)

namespace TypeFormation

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A x y : Expr} {P : Name → Prop} (closed : EnvClosed t.visible t.equations) (known : Signature t s)
include closed known

theorem entered (issued : ReadbackTerms.Entered .introduced U P t s Γ) : Context t U s Γ := by
  generalize eq : ReadbackTerms.LocalRule.introduced = rule at issued
  induction issued with
  | initial => exact .empty
  | external bad => cases eq.trans bad
  | formed _ ty ih => exact ih.bind closed ⟨_,ty⟩
  | inhabited _ typed ih => exact ih.bind closed (validity closed known typed ih)
  | domain _ fn ih => exact ih.bind closed (product closed known ih (validity closed known fn ih)).1
  | defined _ typed ih => exact ih.define closed known (validity closed known typed ih) typed

theorem regular (issued : ReadbackTerms.Entered .introduced U P t s Γ) (proof : Revision.Derives t U s Γ x y A) :
    RevisionProducts.Formed t s U Γ A :=
  validity closed known proof (entered closed known issued)

end TypeFormation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
