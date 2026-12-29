module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingRelations

/-!
# Structural reduction of type uniqueness

Convertible sorts must have equivalent levels. Convertible products
must have convertible codomains in the left context. For projections,
two selections of the same field of one receiver must have convertible
types once their receiver types are connected. These local conditions
suffice for structural induction on the subject.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open TypedProjection (Equivalent)
open _root_.Lean (DefinitionSafety Name)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x A B : Expr} {P : Name → Prop}

section

variable (ok : Generation t s) (fields : FieldAgreement t U s P)
    (inv : Inversion t U s P) (ctx : Entered .introduced U P t s Γ)
include ok fields inv ctx

theorem Generation.path (left : Revision.Derives t U s Γ x x A) (right : Revision.Derives t U s Γ x x B) :
    Path t U s Γ A B :=
  ok.classify (.paths ok fields inv) ctx left right

theorem Generation.level {l m : Lean4Lean.VLevel}
    (left : Revision.Derives t U s Γ x x (.sort l)) (right : Revision.Derives t U s Γ x x (.sort m)) :
    l ≈ m :=
  inv.sorts ctx (ok.path fields inv ctx left right)

theorem Generation.collapse (path : Path t U s Γ A B) : Equivalent t U s Γ A B :=
  SortsUnique.collapse ok ctx (fun ⦃_ _ _ _⦄ issued => ok.level fields inv issued) path

theorem Generation.unique : TypedSpine.Unique t U s Γ :=
  fun ⦃_ _ _⦄ left right => ok.collapse fields inv ctx (ok.path fields inv ctx left right)

end

variable (ok : Regular t s) (inv : Inversion t U s P) (ctx : Entered .introduced U P t s Γ)
include ok inv ctx

theorem Regular.path (left : Revision.Derives t U s Γ x x A) (right : Revision.Derives t U s Γ x x B) :
    Path t U s Γ A B :=
  ok.generation.path (.inactive ok.quiet) inv ctx left right

theorem Regular.level {l m : Lean4Lean.VLevel}
    (left : Revision.Derives t U s Γ x x (.sort l)) (right : Revision.Derives t U s Γ x x (.sort m)) :
    l ≈ m :=
  ok.generation.level (.inactive ok.quiet) inv ctx left right

theorem Regular.collapse (path : Path t U s Γ A B) : Equivalent t U s Γ A B :=
  ok.generation.collapse (.inactive ok.quiet) inv ctx path

theorem Regular.unique : TypedSpine.Unique t U s Γ :=
  ok.generation.unique (.inactive ok.quiet) inv ctx

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
