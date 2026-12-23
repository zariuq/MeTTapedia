module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityFamily

/-!
# Composition of dependent fields over open index paths

Both paths use the same carrier and family. The composite path is
formed by J in the space of paths out of the first point. The
comparison between its action and the iterated action is derived by
another J induction with both the endpoint and its path in scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

namespace Family

open AccessibleRecursion (transport)
open PathAction (paths based openAt)

variable {n m : Nat} {Γ : Context n} {A F x y z u p q : Term n}

def concat (A x y z p q : Term n) :=
  transport J A y z q (paths A x) p

theorem concat_typed (hA : Has Γ A (.head U)) (tx : Has Γ x A) (ty : Has Γ y A)
    (tz : Has Γ z A) (first : Has Γ p (.id A x y)) (second : Has Γ q (.id A y z)) :
    Has Γ (concat A x y z p q) (.id A x z) := by
  have B : Has (Γ.snoc A) (paths A x) (.head U) :=
    .idForm hA.weaken (.sort _) tx.weaken (.var 0)
  rw [← AccessibleRecursion.inst0_id_wk A x z]
  exact eliminator.transport_typed hA ty tz second B
    ((AccessibleRecursion.inst0_id_wk A x y).symm ▸ first)

theorem concat_refl (hA : Has Γ A (.head U)) (tx : Has Γ x A) (ty : Has Γ y A)
    (first : Has Γ p (.id A x y)) :
    Equal extension Γ (concat A x y y p (.refl y)) p (.id A x y) :=
  .root declared.rule (concat_typed hA tx ty ty first (.reflIntro ty)) first

theorem concat_subst (σ : Assignment n m) (A x y z p q : Term n) :
    subst σ (concat A x y z p q) = concat (subst σ A)
      (subst σ x) (subst σ y) (subst σ z) (subst σ p) (subst σ q) := by
  simp only [concat,transport,paths,AccessibleRecursion.transportMotive,
    AccessibleRecursion.subst_jSpine,subst,subst_liftSub_wk]
  rfl

theorem move_congr (hA : Has Γ A (.head U)) (hf : FamilyAt Γ A F)
    (tx : Has Γ x A) (ty : Has Γ y A) (first : Has Γ p (.id A x y))
    (field : Has Γ u (.app F x)) (same : Equal extension Γ p q (.id A x y)) :
    Equal extension Γ (move A F x y p u) (move A F x y q u) (.app F y) := by
  let Δ := Γ.snoc (.id A x y)
  have lifted : Has Δ
      (move (rename wk A) (rename wk F) (rename wk x) (rename wk y) (.var 0) (rename wk u))
      (rename wk (.app F y)) :=
    move_typed hA.weaken hf.weaken tx.weaken ty.weaken (.var 0) field.weaken
  have act (r : Term n) :
      inst0 r (move (rename wk A) (rename wk F) (rename wk x)
        (rename wk y) (.var 0) (rename wk u)) = move A F x y r u := by
    rw [inst0,move_subst]
    change move (inst0 r (rename wk A)) (inst0 r (rename wk F)) (inst0 r (rename wk x))
      (inst0 r (rename wk y)) r (inst0 r (rename wk u)) = _
    simp only [inst0_rename_wk]
  have eq := TypedEquality.Typed.instantiateEq lifted first same
  rwa [act,act,inst0_rename_wk] at eq

def square (A F x y p u : Term n) : Term (n+2) :=
  .id (.app (twice F) (.var 1))
    (move (twice A) (twice F) (twice x) (.var 1)
      (concat (twice A) (twice x) (twice y) (.var 1) (twice p) (.var 0)) (twice u))
    (move (twice A) (twice F) (twice y) (.var 1) (.var 0)
      (move (twice A) (twice F) (twice x) (twice y) (twice p) (twice u)))

theorem square_open (A F x y z p q u : Term n) :
    openAt (square A F x y p u) z q = .id (.app F z)
      (move A F x z (concat A x y z p q) u)
      (move A F y z q (move A F x y p u)) := by
  simp only [square,openAt,subst,move_subst,concat_subst,twice,subst_consSub_rename_wk,subst_ids]
  rfl

theorem square_typed (hA : Has Γ A (.head U)) (hf : FamilyAt Γ A F)
    (tx : Has Γ x A) (ty : Has Γ y A)
    (first : Has Γ p (.id A x y)) (field : Has Γ u (.app F x)) :
    Has ((Γ.snoc A).snoc (paths A y)) (square A F x y p u) (.head U) := by
  let Δ := (Γ.snoc A).snoc (paths A y)
  have a : Has Δ (twice A) (.head U) := hA.weaken.weaken
  have b : FamilyAt Δ (twice A) (twice F) := hf.weaken.weaken
  have start : Has Δ (twice x) (twice A) := tx.weaken.weaken
  have mid : Has Δ (twice y) (twice A) := ty.weaken.weaken
  have last : Has Δ (.var 1) (twice A) := .var 1
  have old : Has Δ (twice p) (.id (twice A) (twice x) (twice y)) := first.weaken.weaken
  have fresh : Has Δ (.var 0) (.id (twice A) (twice y) (.var 1)) := .var 0
  have input : Has Δ (twice u) (.app (twice F) (twice x)) := field.weaken.weaken
  exact .idForm (app b last) (.sort _)
    (move_typed a b start last (concat_typed a start mid last old fresh) input)
    (move_typed a b mid last fresh (move_typed a b start mid old input))

def coherence (A F x y z p q u : Term n) :=
  based J A y (square A F x y p u) (.refl (move A F x y p u)) z q

theorem coherence_typed (hA : Has Γ A (.head U)) (hf : FamilyAt Γ A F)
    (tx : Has Γ x A) (ty : Has Γ y A) (tz : Has Γ z A)
    (first : Has Γ p (.id A x y)) (second : Has Γ q (.id A y z))
    (field : Has Γ u (.app F x)) :
    Has Γ (coherence A F x y z p q u) (.id (.app F z)
      (move A F x z (concat A x y z p q) u)
      (move A F y z q (move A F x y p u))) := by
  have one := move_typed hA hf tx ty first field
  have atBase : Has Γ (.refl (move A F x y p u))
      (openAt (square A F x y p u) y (.refl y)) := by
    rw [square_open]
    have left := move_congr hA hf tx ty first field (.symm (concat_refl hA tx ty first))
    have right := move_refl hA hf ty one
    exact .conv (.reflIntro one)
      (.idCong (.refl (app hf ty)) (.sort _) left (.symm right)) (.sort _)
  rw [← square_open]
  exact PathAction.based_typed declared hA ty (square_typed hA hf tx ty first field) atBase tz second

theorem coherence_subst (σ : Assignment n m) (A F x y z p q u : Term n) :
    subst σ (coherence A F x y z p q u) = coherence (subst σ A) (subst σ F)
      (subst σ x) (subst σ y) (subst σ z) (subst σ p) (subst σ q) (subst σ u) := by
  simp only [coherence,based,subst_appSpine,List.map_cons,List.map_nil,subst,
    square,move_subst,concat_subst,twice,subst_liftSub_wk]
  rfl

#print axioms concat_typed
#print axioms move_congr
#print axioms coherence_typed
#print axioms coherence_subst

end Family
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
