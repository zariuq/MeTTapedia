module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LambdaDomains
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingUniqueness

/-!
# Comparing method types after changing their domains

A method at a recursor may have its induction hypothesis written at a
reduced type. Compare the remaining products under a single variable
of the required domain. Repeating this step yields an exact criterion
for consuming the method, including when a later argument makes the
method computationally irrelevant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (DefinitionSafety Name)

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {A B C D R f m x y T : Expr} {P : Name → Prop}

local notation "J" => Revision.Derives t U s

/-- Domain and result paths may use different universes. No formation
assumption about the product on the right is necessary. -/
theorem one_product (closed : EnvClosed t.visible t.equations)
    (split : Splits t U s Γ) (dom : RevisionProducts.Formed t s U Γ A)
    (body : RevisionProducts.Formed t s U (.cdecl A :: Γ) B) :
    Path t U s Γ (.forallE A B) (.forallE C D) ↔
      Path t U s Γ A C ∧ Path t U s (.cdecl A :: Γ) B D := by
  refine ⟨fun p => split p, ?_⟩
  rintro ⟨first, last⟩
  obtain ⟨_,type⟩ := dom
  exact (last.product type).trans (first.change_domain closed (last.formation body))

variable (ok : Generation t s)
    (products : ∀ ⦃Δ⦄, Entered .introduced U P t s Δ → Splits t U s Δ)
    (ctx : Entered .introduced U P t s Γ)

include ok products ctx

theorem product_path (pairs : List Pair)
    (expected : RevisionProducts.Formed t s U Γ (.forallTel (pairs.map Prod.fst) C)) :
    Path t U s Γ (.forallTel (pairs.map Prod.fst) C) (.forallTel (pairs.map Prod.snd) D) ↔
      visit (Path t U s) Γ pairs ∧ Path t U s (inside Γ pairs) C D := by
  induction pairs generalizing Γ with
  | nil => simp [visit,inside]
  | cons pair pairs ih =>
    obtain ⟨a,b⟩ := pair
    simp only [List.map_cons,Expr.forallTel_cons,visit] at expected ⊢
    obtain ⟨dom,tail⟩ := TypeFormation.product ok.closed ok.types
      (TypeFormation.entered ok.closed ok.types ctx) expected
    obtain ⟨v,h⟩ := dom
    exact (one_product ok.closed (products ctx) ⟨v,h⟩ tail).trans
      ((and_congr_right (fun _ => ih (.formed ctx h) tail)).trans and_assoc.symm)

section
variable (fields : FieldAgreement t U s P) (inv : Inversion t U s P)
include fields inv

/-- An application has a type exactly when both the
domain comparisons and the final result comparison succeed. Here the
outer arguments of the operator may already have been supplied. -/
theorem consumes (pairs : List Pair)
    (operator : J Γ f f (.forallE (.forallTel (pairs.map Prod.fst) C) R))
    (method : J Γ m m (.forallTel (pairs.map Prod.snd) D)) :
    (∃ T, J Γ (.app f m) (.app f m) T) ↔
      visit (Path t U s) Γ pairs ∧ Path t U s (inside Γ pairs) C D := by
  have context := TypeFormation.entered ok.closed ok.types ctx
  have supplied := TypeFormation.validity ok.closed ok.types operator context
  have expected := (TypeFormation.product ok.closed ok.types context supplied).1
  rw [← product_path ok products ctx pairs expected]
  constructor
  · rintro ⟨_,typed⟩
    obtain ⟨_,_,funType,argType,_⟩ := ok.application ctx typed
    have dom := (products ctx (ok.path fields inv ctx operator funType)).1
    exact dom.trans (ok.path fields inv ctx argType method)
  · intro p
    exact ⟨_,.appDF operator (p.symm.cast method)⟩

/-- Failing the method check rules out every typing of a longer call.
The last arguments need not themselves be typable. -/
theorem wrong_result (pairs : List Pair)
    (operator : J Γ f f (.forallE (.forallTel (pairs.map Prod.fst) C) R))
    (method : J Γ m m (.forallTel (pairs.map Prod.snd) D))
    (different : ¬ Path t U s (inside Γ pairs) C D) (args : List Expr) :
    ¬ J Γ ((Expr.app f m).appN args) y T := by
  intro h
  have initial : ∀ {g}, J Γ (Expr.appN g args) y T → ∃ B, J Γ g g B := by
    clear h
    induction args with
    | nil => exact fun {_} a => ⟨_,a.trans a.symm⟩
    | cons a xs ih =>
      intro g next
      obtain ⟨_,typed⟩ := ih (g := .app g a) next
      obtain ⟨_,_,fn,_⟩ := ok.application ctx typed
      exact ⟨_,fn⟩
  exact different ((consumes ok products ctx fields inv pairs operator method).mp (initial h)).2

end
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypeGeneration.Domains
