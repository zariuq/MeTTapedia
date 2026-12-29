module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingRelations

/-!
# Uniqueness at observable universes

Observing a sort through an application observes the enclosing
product. Observing a product observes its codomain at a suitable
argument. Propositions have no such observation. The comparison
therefore never needs to recover the arguments of a proof record.
This first pass proves uniqueness of the sort of any type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {A B : Expr}
    {P : Name → Prop}

abbrev Proposition (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl) (A : Expr) :=
  Revision.Derives t U s Γ A A (.sort .zero)

def ProofSelections (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) :=
  ∀ ⦃Γ n i x S A⦄, Entered .introduced U P t s Γ → Selection t U s Γ n i x S A →
    Proposition t U s Γ A

structure Visibility (t : Theory) (U : Nat) (s : DefinitionSafety) (P : Name → Prop) where
  sees : List LocalDecl → Expr → Prop
  sort : ∀ ⦃Γ l⦄, Entered .introduced U P t s Γ → sees Γ (.sort l)
  proof : ∀ ⦃Γ A⦄, Entered .introduced U P t s Γ → Proposition t U s Γ A → ¬ sees Γ A
  along : ∀ ⦃Γ A B l⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ A B (.sort l) → sees Γ B → sees Γ A
  apply : ∀ ⦃Γ A B x⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ x x A → sees Γ (B.inst x) → sees Γ (.forallE A B)
  bind : ∀ ⦃Γ A B l⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ A A (.sort l) → sees Γ (.forallE A B) → sees (.cdecl A :: Γ) B
  letE : ∀ ⦃Γ A B v⦄, Entered .introduced U P t s Γ →
    Revision.Derives t U s Γ v v A → sees Γ (B.inst v) → sees (.ldecl A v :: Γ) B

variable (view : Visibility t U s P)

theorem Visibility.back (ctx : Entered .introduced U P t s Γ)
    (path : Path t U s Γ A B) (seen : view.sees Γ B) : view.sees Γ A := by
  induction path with
  | same => exact seen
  | next _ step ih => exact ih (view.along ctx step seen)

def Visibility.Related (Γ : List LocalDecl) (A B : Expr) :=
  view.sees Γ A → Path t U s Γ A B

theorem Visibility.compatible (ok : Generation t s) (inv : Inversion t U s P)
    (fields : ProofSelections t U s P) : Compatible t U s P view.Related where
  path _ _ _ p _ := p
  move _ _ _ _ _ ctx l r bridge seen := l.symm.trans ((bridge (view.back ctx l seen)).trans r)
  sorts _ _ _ ctx reach := inv.sorts ctx (reach (view.sort ctx))
  apply _ _ _ _ _ _ ctx arg _ bridge seen :=
    (inv.products ctx (bridge (view.apply ctx arg seen))).fill ok.closed arg
  bind _ _ _ _ _ ctx dom bridge seen := (bridge (view.bind ctx dom seen)).product dom
  letE _ _ _ _ _ ctx arg bridge seen := (bridge (view.letE ctx arg seen)).fill ok.closed arg
  field _ _ _ _ _ _ _ _ ctx pick _ _ seen := (view.proof ctx (fields ctx pick) seen).elim

include view in
theorem Visibility.levels (ok : Generation t s) (inv : Inversion t U s P)
    (fields : ProofSelections t U s P) : SortsUnique t U s P := by
  intro Γ x l m ctx left right
  exact inv.sorts ctx (ok.classify (view.compatible ok inv fields) ctx left right (view.sort ctx))

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
