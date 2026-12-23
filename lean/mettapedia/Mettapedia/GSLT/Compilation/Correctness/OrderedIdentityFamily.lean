module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityEliminator
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Functionality

/-!
# Open families and their sections

The based eliminator acts on any family presented by a term of
function type. The proof of section transport uses the same path
as the action. Both operations commute with substitutions, including
substitutions for the family and the section.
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

variable {n m : Nat} {Γ : Context n} {A F f x y z u p q : Term n}

def applied (F : Term n) : Term (n+1) := .app (rename wk F) (.var 0)

def overType (A F : Term n) := Tm.pi A (applied F)

theorem at_arg (F x : Term n) : inst0 x (applied F) = .app F x := by
  change Tm.app (inst0 x (rename wk F)) x = _
  rw [inst0_rename_wk]

abbrev FamilyAt (Γ : Context n) (A F : Term n) := Has Γ F (.pi A (.head U))
abbrev Member (Γ : Context n) (A F f : Term n) := Has Γ f (overType A F)

theorem app (hf : FamilyAt Γ A F) (tx : Has Γ x A) :
    Has Γ (.app F x) (.head U) :=
  TypedEquality.Derivable.appElim hf tx

theorem member (hf : Member Γ A F f) (tx : Has Γ x A) :
    Has Γ (.app f x) (.app F x) := by
  rw [← at_arg F x]
  exact TypedEquality.Derivable.appElim hf tx

theorem weaken {B : Term n} (hf : Member Γ A F f) :
    Member (Γ.snoc B) (rename wk A) (rename wk F) (rename wk f) := by
  have up := hf.weaken (extension := B)
  simp only [overType,applied,rename,TypedEquality.rename_liftRen_wk] at up
  exact up

def move (A F x y p u : Term n) := transport J A x y p (applied F) u

theorem move_typed (hA : Has Γ A (.head U)) (family : FamilyAt Γ A F)
    (tx : Has Γ x A) (ty : Has Γ y A) (path : Has Γ p (.id A x y))
    (field : Has Γ u (.app F x)) : Has Γ (move A F x y p u) (.app F y) := by
  have hB : Has (Γ.snoc A) (applied F) (.head U) := app family.weaken (.var 0)
  rw [← at_arg]
  exact eliminator.transport_typed hA tx ty path hB ((at_arg F x).symm ▸ field)

theorem move_subst (σ : Assignment n m) (A F x y p u : Term n) :
    subst σ (move A F x y p u) =
      move (subst σ A) (subst σ F) (subst σ x) (subst σ y) (subst σ p) (subst σ u) := by
  simp only [move,applied,transport,AccessibleRecursion.transportMotive,
    AccessibleRecursion.subst_jSpine,subst,rename,subst_liftSub_wk]
  rfl

theorem move_refl (hA : Has Γ A (.head U)) (family : FamilyAt Γ A F)
    (tx : Has Γ x A) (field : Has Γ u (.app F x)) :
    Equal extension Γ (move A F x x (.refl x) u) u (.app F x) :=
  .root declared.rule (move_typed hA family tx tx (.reflIntro tx) field) field

def twice (t : Term n) := rename wk (rename wk t)

def motive (A F f x : Term n) : Term (n+2) :=
  .id (.app (twice F) (.var 1))
    (move (twice A) (twice F) (twice x) (.var 1) (.var 0) (.app (twice f) (twice x)))
    (.app (twice f) (.var 1))

theorem opened (A F f x y p : Term n) :
    openAt (motive A F f x) y p =
      .id (.app F y) (move A F x y p (.app f x)) (.app f y) := by
  simp only [motive,openAt,subst,move_subst,twice,subst_consSub_rename_wk,subst_ids]
  rfl

theorem motive_typed (hA : Has Γ A (.head U)) (family : FamilyAt Γ A F)
    (hf : Member Γ A F f) (tx : Has Γ x A) :
    Has ((Γ.snoc A).snoc (paths A x)) (motive A F f x) (.head U) := by
  let Δ := (Γ.snoc A).snoc (paths A x)
  have old : Has Δ (twice x) (twice A) := tx.weaken.weaken
  have fresh : Has Δ (.var 1) (twice A) := .var 1
  have path : Has Δ (.var 0) (.id (twice A) (twice x) (.var 1)) := .var 0
  have index : Has Δ (twice A) (.head U) := hA.weaken.weaken
  have B : FamilyAt Δ (twice A) (twice F) := family.weaken.weaken
  have b : Member Δ (twice A) (twice F) (twice f) := weaken (weaken hf)
  exact .idForm (app B fresh) (.sort _)
    (move_typed index B old fresh path (member b old)) (member b fresh)

def compare (A F f x y p : Term n) :=
  based J A x (motive A F f x) (.refl (.app f x)) y p

theorem compare_typed (hA : Has Γ A (.head U)) (family : FamilyAt Γ A F)
    (hf : Member Γ A F f) (tx : Has Γ x A) (ty : Has Γ y A)
    (path : Has Γ p (.id A x y)) :
    Has Γ (compare A F f x y p)
      (.id (.app F y) (move A F x y p (.app f x)) (.app f y)) := by
  have initial : Has Γ (.refl (.app f x)) (openAt (motive A F f x) x (.refl x)) := by
    rw [opened]
    have term := member hf tx
    have same := move_refl hA family tx term
    exact .conv (.reflIntro term) (.idCong (.refl (app family tx)) (.sort _)
      (.symm same) (.refl term)) (.sort _)
  rw [← opened]
  exact PathAction.based_typed declared hA tx (motive_typed hA family hf tx) initial ty path

theorem compare_subst (σ : Assignment n m) (A F f x y p : Term n) :
    subst σ (compare A F f x y p) = compare (subst σ A) (subst σ F) (subst σ f)
      (subst σ x) (subst σ y) (subst σ p) := by
  simp only [compare,based,subst_appSpine,List.map_cons,List.map_nil,subst,
    motive,move_subst,twice,subst_liftSub_wk]
  rfl

#print axioms move_typed
#print axioms move_subst
#print axioms compare_typed
#print axioms compare_subst

end Family
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
