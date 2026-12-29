module

public import Mettapedia.OSLF.Syntax.ContextualFamilySupport
public import Mettapedia.OSLF.Syntax.OpenAssignment

/-!
# Support for open contextual assignments

The two assignments can supply values with local dependencies and a
shared outer context. Equality of their values on the finite support
of the expression suffices under further substitution, including the
lifts needed by higher-order arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.OSLF.Binding
open ContextualFamily
open ContextualAssignment (weakenSub)
open OpenAssignment (act actArgs)

namespace OpenSupport

variable {S : Signature} {V W : Type} {d : V → MetaArity S} {e : W → MetaArity S}
    {Γ : Ctx S} (a b : OpenAssignment d e Γ)

mutual

theorem same :
    ∀ {Ξ Δ : Ctx S} {s : S.Srt} (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (x : Term (signature S d) Ξ s),
      (∀ i ∈ support x, a i = b i) → act a ρ σ x = act b ρ σ x
  | _,_,_,_,_,.var _,_ => rfl
  | _,_,_,ρ,σ,.op (.inl op) xs,agree =>
    congrArg (Term.op (S := signature S e) (.inl op)) (arguments ρ σ xs agree)
  | _,_,_,ρ,σ,.op (.inr (.mk i)) xs,agree => by
    obtain ⟨head,more⟩ := List.forall_mem_cons.mp agree
    rw [act,act,head,arguments ρ σ xs more]

theorem arguments :
    ∀ {arities : List (MetaArity S)} {Ξ Δ : Ctx S}
      (ρ : Sub (signature S e) Γ Δ) (σ : Sub (signature S e) Ξ Δ)
      (xs : Args (signature S d) arities Ξ),
      (∀ i ∈ supportArgs xs, a i = b i) → actArgs a ρ σ xs = actArgs b ρ σ xs
  | _,_,_,_,_,.nil,_ => rfl
  | _,_,_,ρ,σ,.cons (bs := bs) x xs,agree => by
    obtain ⟨head,more⟩ := List.forall_mem_append.mp agree
    exact congrArg₂ Args.cons
      (same (weakenSub (S := signature S e) bs ρ) (liftSub σ bs) x head)
      (arguments ρ σ xs more)

end

end OpenSupport
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
