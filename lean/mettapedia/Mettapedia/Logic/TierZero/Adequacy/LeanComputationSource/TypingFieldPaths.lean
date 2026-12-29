module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingIff

/-!
# Comparing field types along conversion paths

A path between the receiver types suffices once the arguments of
the equivalence type can be recovered. The forward field and the
reverse field exchange the roles of the two arguments. Changes of
domain are handled under the actual binder at each intermediate
type, so that no assumption of a common universe is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U i : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {owner : Name}
    {S A x y : Expr}

open EquivalenceRecord (carrier implies)

variable {p q p' q' B T : Expr}

variable (closed : EnvClosed t.visible t.equations)
include closed

theorem Path.domain (domains : Path t U s Γ A B)
    (formed : RevisionProducts.Formed t s U (.cdecl B :: Γ) S) :
    Path t U s Γ (.forallE A S) (.forallE B S) := by
  induction domains with
  | same => exact .same
  | next _ step ih =>
    obtain ⟨_,body⟩ := formed
    have old := RevisionProducts.change closed step.symm body
    exact .next (ih ⟨_,old⟩) (.forallEDF step old)

variable (types : TypeFormation.Signature t s) (ctx : TypeFormation.Context t U s Γ)
include types ctx

theorem implication_path
    (left : RevisionProducts.Formed t s U Γ (implies p q))
    (right : RevisionProducts.Formed t s U Γ (implies p' q'))
    (domains : Path t U s Γ p p') (results : Path t U s Γ q q') :
    Path t U s Γ (implies p q) (implies p' q') := by
  obtain ⟨_,first⟩ := (TypeFormation.product closed types ctx left).1
  have final := (TypeFormation.product closed types ctx right).2
  exact ((results.under closed (.cdecl p)).product first).trans (domains.domain closed final)

theorem component_path (left : RevisionProducts.Formed t s U Γ (component i p q))
    (right : RevisionProducts.Formed t s U Γ (component i p' q'))
    (first : Path t U s Γ p p') (second : Path t U s Γ q q') :
    Path t U s Γ (component i p q) (component i p' q') := by
  unfold component at left right ⊢
  split
  · next h =>
      rw [ite_eq_left h] at left right
      exact implication_path closed types ctx left right first second
  · next h =>
      rw [ite_eq_right h] at left right
      exact implication_path closed types ctx left right second first

theorem Selection.path (all : EquivalenceOnly t)
    (injective : ∀ ⦃p q p' q'⦄, Path t U s Γ (carrier p q) (carrier p' q') →
      Path t U s Γ p p' ∧ Path t U s Γ q q')
    (first : Selection t U s Γ owner i x S A) (second : Selection t U s Γ owner i y T B)
    (common : Path t U s Γ S T) : Path t U s Γ A B := by
  have left := first.formed
  have right := second.formed
  obtain ⟨_,_,_,p,q,rfl,rfl⟩ := first.iff all
  obtain ⟨_,_,_,p',q',rfl,rfl⟩ := second.iff all
  obtain ⟨a,b⟩ := injective common
  exact component_path closed types ctx left right a b

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
