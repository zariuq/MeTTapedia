module

public import Mettapedia.Languages.Lean.Spec.BodySearch
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedTyping
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck

/-!
# Structural introduction in the revised common fragment

Lift exactly the introductions produced by the common search.
Changing a type transports the conversion proof under the same scopes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Marked

open Check
open _root_.Lean (DefinitionSafety)

variable {t : Theory} {U fuel : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x A : Expr} {eqL : List Equation}

theorem ofCore (h : IntroducedAt false t.guard t.visible t.equations U s Γ x A) :
    Body t U s Γ x A := by
  induction h with
  | var found => exact .var found
  | sort wf => exact .sort wf
  | const hit ok scope levels count => exact .const hit ok scope levels count
  | app _ _ f a => exact .app f a
  | lam _ _ dom body => exact .lam dom body
  | pi _ _ dom body => exact .pi dom body
  | cast _ equality a => exact .cast a (Core.lift equality)
  | letE impossible | nat impossible | string impossible | projection impossible => cases impossible

theorem introduce (laws : ∀ df ∈ eqL, t.equations df)
    (found : run false t.guard t.visible eqL [] U s fuel (.synth Γ x x) = .ok A) :
    Body t U s Γ x A :=
  ofCore (BodySearch.introduce (ops := []) laws (fun _ x => nomatch x) found)

theorem checked (laws : ∀ df ∈ eqL, t.equations df)
    (yes : check false t.guard t.visible eqL [] U s fuel Γ x x A = true) :
    Body t U s Γ x A :=
  ofCore (BodySearch.checked (ops := []) laws (fun _ x => nomatch x) yes)

end Mettapedia.Languages.Lean.Spec.Revision.Marked
