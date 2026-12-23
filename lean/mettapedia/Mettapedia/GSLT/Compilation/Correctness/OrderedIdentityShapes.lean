module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityFacts

/-!
# Types of closed neutral spines

The installed object constants are types, values at rigid types,
or unary operations returning one of these. Subsumption is allowed
throughout. Formation inversion excludes a Pi, Sigma or identity
type above a rigid result or a universe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

namespace Canonical

open TypedEquality (TypeLe)

def Ground (A : Term 0) := A = .head U ∨ Neutral setting.roles A

inductive Shape (A : Term 0) : Prop where
  | ground {X : Term 0} (stop : Ground X)
      (le : TypeLe extension .nil X A)
  | unary {B : Term 1} (typed : IsType extension .nil (.pi nat B))
      (result : ∀ a, Ground (inst0 a B)) (le : TypeLe extension .nil (.pi nat B) A)

inductive Built : Term 0 → Prop where
  | pi (A : Term 0) (B : Term 1) : Built (.pi A B)
  | sigma (A : Term 0) (B : Term 1) : Built (.sigma A B)
  | ident (A x y : Term 0) : Built (.id A x y)

variable {A X : Term 0}

theorem Built.form (h : Built A) : IsTypeForm setting.roles A := by
  cases h with
  | pi => exact .inr (.inl ⟨_,_,rfl⟩)
  | sigma => exact .inr (.inr (.inl ⟨_,_,rfl⟩))
  | ident => exact .inr (.inr (.inr (.inl ⟨_,_,_,rfl⟩)))

theorem Built.active (h : Built A) : ¬ Neutral setting.roles A := by
  intro neu
  cases h with
  | pi => exact neu.not_former.2.1 _ _ rfl
  | sigma => exact neu.not_former.2.2.1 _ _ rfl
  | ident => exact neu.not_former.2.2.2 _ _ _ rfl

theorem neutral_rigid (neu : Neutral setting.roles X)
    (le : TypeLe extension .nil X A) (ty : IsType extension .nil A) :
    TypeEq extension .nil X A := by
  apply TypeLe.rigid (S := setting) le ty .nil
  · intro u _ eq
    have stuck := Reducible.neutral_form laws constants eq .nil neu (.inl ⟨u,rfl⟩)
    exact stuck.not_former.1 u rfl
  · intro a b eq
    exact (Built.pi a b).active
      (Reducible.neutral_form laws constants eq .nil neu (Built.pi a b).form)
  · intro a b eq
    exact (Built.sigma a b).active
      (Reducible.neutral_form laws constants eq .nil neu (Built.sigma a b).form)

theorem Ground.disjoint (base : Ground X)
    (le : TypeLe extension .nil X A) (formed : IsType extension .nil A)
    (built : Built A) : False := by
  rcases base with rfl | neu
  · have typeU : IsType extension .nil (.head U) := ⟨U1,.sort _,.headType (.sort _)⟩
    obtain ⟨_,_,eq,_⟩ := Below.universe_source (S := setting) facts
      (TypeLe.toBelow le formed) .nil (.sort _) (IsType.refl typeU)
    cases built with
    | pi => exact TypeEq.pi_ne_head facts .nil eq
    | sigma => exact TypeEq.sigma_ne_head facts .nil eq
    | ident => exact TypeEq.id_ne_head facts .nil eq
  · have eq := neutral_rigid neu le formed
    exact built.active (Reducible.neutral_form laws constants eq .nil neu built.form)

theorem Shape.no_pair {B : Term 1} (shape : Shape (.sigma A B))
    (ty : IsType extension .nil (.sigma A B)) : False := by
  cases shape with
  | ground stop le => exact stop.disjoint le ty (.sigma ..)
  | unary formed _ le =>
    obtain ⟨_,_,eq,_,_⟩ := Below.pi_source (S := setting) facts
      (TypeLe.toBelow le ty) .nil (IsType.refl formed)
    exact TypeEq.pi_ne_sigma facts .nil eq.symm

theorem Shape.no_identity {x y : Term 0} (shape : Shape (.id A x y))
    (ty : IsType extension .nil (.id A x y)) : False := by
  cases shape with
  | ground stop le => exact stop.disjoint le ty (.ident ..)
  | unary formed _ le =>
    obtain ⟨_,_,eq,_,_⟩ := Below.pi_source (S := setting) facts
      (TypeLe.toBelow le ty) .nil (IsType.refl formed)
    exact TypeEq.pi_ne_id facts .nil eq.symm

theorem Shape.applied {x : Term 0} {B : Term 1} (shape : Shape (.pi A B))
    (ty : IsType extension .nil (.pi A B)) (arg : Has .nil x A)
    (finish : TypeLe extension .nil (inst0 x B) X) : Shape X := by
  cases shape with
  | ground stop le => exact False.elim (stop.disjoint le ty (.pi ..))
  | unary _ result le =>
    obtain ⟨domain,codomain⟩ := TypeLe.pi_parts (S := setting) facts le ty .nil
    have tx : Has .nil x nat := Typed.convType arg domain.symm
    exact .ground (result x)
      (.sub (TypedEquality.Derivable.substitutes codomain (TypedEquality.SubstMor.single tx)) finish)

end Canonical

#print axioms Canonical.Shape.no_identity
#print axioms Canonical.Shape.applied

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
