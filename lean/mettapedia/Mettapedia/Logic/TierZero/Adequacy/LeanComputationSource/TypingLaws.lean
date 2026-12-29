module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingProofRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPrincipal

/-!
# Inversion and universe levels in a fixed theory

Separating sorts, splitting products and comparing levels assigned
to one type are distinct properties. In theories with proof fields
the last follows from a finite-shape observation. In the absence of
projections it already follows by structural induction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x A B : Expr}
    {P : Name → Prop}

structure ShapeLaws (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) : Prop where
  inversion : Inversion t U s P
  domain : ∀ ⦃Γ A B C D⦄, Entered .introduced U P t s Γ →
    Path t U s Γ (.forallE A B) (.forallE C D) → Path t U s Γ A C
  levels : SortsUnique t U s P

theorem ShapeLaws.split (h : ShapeLaws t U s P) (ctx : Entered .introduced U P t s Γ) :
    Splits t U s Γ :=
  fun ⦃_ _ _ _⦄ p => ⟨h.domain ctx p,h.inversion.products ctx p⟩

theorem ShapeLaws.observable (ok : Generation t s) (proofs : ProofRecords t)
    (inv : Inversion t U s P)
    (domain : ∀ ⦃Γ A B C D⦄, Entered .introduced U P t s Γ →
      Path t U s Γ (.forallE A B) (.forallE C D) → Path t U s Γ A C)
    (view : Visibility t U s P) : ShapeLaws t U s P :=
  ⟨inv,domain,view.levels ok inv (proofs.selections ok)⟩

theorem ShapeLaws.inactive (ok : Regular t s) (inv : Inversion t U s P)
    (domain : ∀ ⦃Γ A B C D⦄, Entered .introduced U P t s Γ →
      Path t U s Γ (.forallE A B) (.forallE C D) → Path t U s Γ A C) :
    ShapeLaws t U s P :=
  ⟨inv,domain,fun ⦃_ _ _ _⦄ ctx => ok.level inv ctx⟩

theorem ShapeLaws.compare (h : ShapeLaws t U s P) (ok : Generation t s) (proofs : ProofRecords t)
    (ctx : Entered .introduced U P t s Γ)
    (left : Revision.Derives t U s Γ x x A) (right : Revision.Derives t U s Γ x x B) :
    Path t U s Γ A B ∨ Proposition t U s Γ A ∧ Proposition t U s Γ B :=
  ok.path_or_propositions h.inversion (proofs.selections ok) h.levels ctx left right

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
