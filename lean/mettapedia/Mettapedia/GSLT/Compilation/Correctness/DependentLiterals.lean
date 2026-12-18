module

public import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorNames

/-!
# Reading a collection at its element type

A literal has one family and one element type throughout its spine.
An open tail can become a literal after substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

def collOf? (role : CollType → DeclName) (nm : DeclName) : Option CollType :=
  if nm == role .hashBag then some .hashBag
  else if nm == role .hashSet then some .hashSet
  else if nm == role .vec then some .vec
  else none

theorem collOf?_eq_some {role : CollType → DeclName} {nm : DeclName} {k : CollType}
    (h : collOf? role nm = some k) : nm = role k := by
  unfold collOf? at h
  repeat (split at h; · (rename_i heq; cases h; exact beq_iff_eq.mp heq))
  cases h

@[simp] theorem collOf_ty (k) : collOf? collTyName (collTyName k) = some k := by
  cases k <;> simp [collOf?,collTyName,collTag]

@[simp] theorem collOf_nil (k) : collOf? collNilName (collNilName k) = some k := by
  cases k <;> simp [collOf?,collNilName,collTag]

@[simp] theorem collOf_cons (k) : collOf? collConsName (collConsName k) = some k := by
  cases k <;> simp [collOf?,collConsName,collTag]

def unfoldCollLit {n : Nat} : Tower.Tm n → Option (CollType × Tower.Tm n × List (Tower.Tm n))
  | .app (.const c) A =>
      match collOf? collNilName c with
      | some k => some (k, A, [])
      | none => none
  | .app (.app (.app (.const c) A) x) rest =>
      match collOf? collConsName c with
      | some k =>
          match unfoldCollLit rest with
          | some (k', A', xs) => if k == k' && A == A' then some (k, A, x :: xs) else none
          | none => none
      | none => none
  | _ => none

variable {n m : Nat}

theorem unfoldCollLit_eq {t : Tower.Tm n} {k : CollType} {A : Tower.Tm n} {xs : List (Tower.Tm n)}
    (h : unfoldCollLit t = some (k, A, xs)) : t = collLit k A xs := by
  fun_induction unfoldCollLit t <;> simp_all <;> grind [collOf?_eq_some, collLit, collNil, collCons]

theorem unfoldCollLit_iff {t : Tower.Tm n} {k : CollType} {A : Tower.Tm n} {xs : List (Tower.Tm n)} :
    unfoldCollLit t = some (k, A, xs) ↔ t = collLit k A xs := by
  refine ⟨unfoldCollLit_eq, ?_⟩
  rintro rfl
  induction xs with
  | nil => simp [collLit, collNil, unfoldCollLit]
  | cons x xs ih =>
    change unfoldCollLit (collCons k A x (collLit k A xs)) = _
    simp [collCons, unfoldCollLit, ih]

theorem subst_collLit (σ : Sub Tower.Head m n) (k : CollType)
    (A : Tower.Tm m) (xs : List (Tower.Tm m)) :
    subst σ (collLit k A xs) = collLit k (subst σ A) (xs.map (subst σ)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change subst σ (collCons k A x (collLit k A xs)) = _
    simp only [collCons, subst, ih, List.map_cons]
    rfl

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.ConstructorNames
