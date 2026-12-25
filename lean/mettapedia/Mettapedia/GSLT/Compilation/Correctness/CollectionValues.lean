module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionNormalForms
public import Mathlib.Data.Finset.Dedup

/-!
# The value of a collection

A bag forgets the order of its members, a set also their repetition.
Choosing one list among those that a collection cannot tell apart
gives each collection of values one value. A law that splices nested
collections and drops the unit does not change it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit)

/-! ### Lists that a collection cannot tell apart -/

section Lists

variable {α β : Type} {k : CollType} {xs ys zs us vs : List α}

/-- The lists are equal, or equal up to order, or have the same members. -/
def Alike : CollType → List α → List α → Prop
  | .vec, xs, ys => xs = ys
  | .hashBag, xs, ys => xs.Perm ys
  | .hashSet, xs, ys => ∀ x, x ∈ xs ↔ x ∈ ys

namespace Alike

theorem refl (k : CollType) (xs : List α) : Alike k xs xs := by
  cases k with
  | vec => exact Eq.refl xs
  | hashBag => exact List.Perm.refl xs
  | hashSet => exact fun _ => Iff.rfl

theorem of_eq (h : xs = ys) : Alike k xs ys := h ▸ refl k xs

theorem symm (h : Alike k xs ys) : Alike k ys xs := by
  cases k with
  | vec => exact Eq.symm h
  | hashBag => exact List.Perm.symm h
  | hashSet => exact fun x => (h x).symm

theorem trans (h : Alike k xs ys) (g : Alike k ys zs) : Alike k xs zs := by
  cases k with
  | vec => exact Eq.trans h g
  | hashBag => exact List.Perm.trans h g
  | hashSet => exact fun x => (h x).trans (g x)

theorem mem_iff (h : Alike k xs ys) (x : α) : x ∈ xs ↔ x ∈ ys := by
  cases k with
  | vec => exact Eq.subst (motive := fun l => x ∈ xs ↔ x ∈ l) h Iff.rfl
  | hashBag => exact List.Perm.mem_iff h
  | hashSet => exact h x

theorem append (h : Alike k xs ys) (g : Alike k us vs) : Alike k (xs ++ us) (ys ++ vs) := by
  cases k with
  | vec => exact congrArg₂ (· ++ ·) h g
  | hashBag => exact List.Perm.append h g
  | hashSet => exact fun x => by simp only [List.mem_append,h x,g x]

theorem flatMap (f : α → List β) (h : Alike k xs ys) : Alike k (xs.flatMap f) (ys.flatMap f) := by
  cases k with
  | vec => exact congrArg (List.flatMap f) h
  | hashBag => exact List.Perm.flatMap_right f h
  | hashSet => exact fun x => by simp only [List.mem_flatMap,h _]

theorem filterMap (f : α → Option β) (h : Alike k xs ys) :
    Alike k (xs.filterMap f) (ys.filterMap f) := by
  cases k with
  | vec => exact congrArg (List.filterMap f) h
  | hashBag => exact List.Perm.filterMap f h
  | hashSet => exact fun x => by simp only [List.mem_filterMap,h _]

theorem map (f : α → β) (h : Alike k xs ys) : Alike k (xs.map f) (ys.map f) := by
  cases k with
  | vec => exact congrArg (List.map f) h
  | hashBag => exact List.Perm.map f h
  | hashSet => exact fun x => by simp only [List.mem_map,h _]

theorem nil_iff : Alike k xs [] ↔ xs = [] := by
  cases k with
  | vec => exact Iff.rfl
  | hashBag => exact List.perm_nil
  | hashSet =>
    refine ⟨fun h => List.eq_nil_iff_forall_not_mem.mpr fun x mem => ?_,fun h => h ▸ refl _ _⟩
    exact absurd ((h x).mp mem) (List.not_mem_nil)

/-- A part of the members that contains the only one is all of them. -/
theorem part {x : α} (h : Alike k (xs ++ ys ++ zs) [x]) (mem : x ∈ ys) : Alike k ys [x] := by
  have short (one : xs ++ ys ++ zs = [x]) : ys = [x] := by
    cases ys with
    | nil => cases mem
    | cons y ys =>
      cases xs with
      | nil =>
        obtain ⟨rfl,rest⟩ := List.cons.inj one
        rw [(List.append_eq_nil_iff.mp rest).1]
      | cons z xs =>
        have := (List.cons.inj one).2
        simp at this
  cases k with
  | vec => exact short h
  | hashBag => exact of_eq (short (List.perm_singleton.mp h))
  | hashSet =>
    refine fun y => ⟨fun p => (h y).mp ?_,fun p => ?_⟩
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr p)))
    · rwa [List.mem_singleton.mp p]

end Alike

/-- All members have a value, and these are the values. -/
theorem mapM_iff {f : β → Option α} {xs : List β} {vs : List α} :
    xs.mapM f = some vs ↔ (∀ x ∈ xs, (f x).isSome) ∧ xs.filterMap f = vs := by
  rw [List.mapM_eq_some_iff_forall₂]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨fun _ h => absurd h List.not_mem_nil,rfl⟩
    | cons one _ ih =>
      refine ⟨List.forall_mem_cons.mpr ⟨by rw [one]; rfl,ih.1⟩,?_⟩
      rw [List.filterMap_cons_some one,ih.2]
  · rintro ⟨all,rfl⟩
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨one,rest⟩ := List.forall_mem_cons.mp all
      obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp one
      rw [List.filterMap_cons_some found]
      exact .cons found (ih rest)

/-- A result that depends on the values of the members only as far as
the collection does. -/
theorem mapM_alike {γ : Type} {f : β → Option α} {xs ys : List β} (h : Alike k xs ys)
    (g : List α → Option γ) (same : ∀ us vs, Alike k us vs → g us = g vs) :
    (xs.mapM f).bind g = (ys.mapM f).bind g := by
  have one {xs ys : List β} (h : Alike k xs ys) {vs : List α} (read : xs.mapM f = some vs) :
      ∃ ws, ys.mapM f = some ws ∧ Alike k vs ws := by
    obtain ⟨all,rfl⟩ := mapM_iff.mp read
    exact ⟨_,mapM_iff.mpr ⟨fun y mem => all y ((h.mem_iff y).mpr mem),rfl⟩,h.filterMap f⟩
  cases left : xs.mapM f with
  | some us =>
    obtain ⟨vs,right,like⟩ := one h left
    rw [right]
    exact same us vs like
  | none =>
    cases right : ys.mapM f with
    | none => rfl
    | some vs =>
      obtain ⟨us,again,_⟩ := one h.symm right
      rw [left] at again
      cases again

variable [DecidableEq α]

/-- One list among those that the collection cannot tell apart. -/
noncomputable def arrange : CollType → List α → List α
  | .vec, xs => xs
  | .hashBag, xs => (xs : Multiset α).toList
  | .hashSet, xs => xs.toFinset.toList

theorem arrange_alike (k : CollType) (xs : List α) : Alike k (arrange k xs) xs := by
  cases k with
  | vec => exact Eq.refl xs
  | hashBag => exact Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  | hashSet => exact fun x => by simp only [arrange,Finset.mem_toList,List.mem_toFinset]

theorem arrange_congr (h : Alike k xs ys) : arrange k xs = arrange k ys := by
  cases k with
  | vec => exact h
  | hashBag => exact congrArg Multiset.toList (Multiset.coe_eq_coe.mpr h)
  | hashSet =>
    exact congrArg Finset.toList (Finset.ext fun x => by simp only [List.mem_toFinset,h x])

theorem arrange_eq_iff : arrange k xs = arrange k ys ↔ Alike k xs ys :=
  ⟨fun h => (arrange_alike k xs).symm.trans ((Alike.of_eq h).trans (arrange_alike k ys)),
    arrange_congr⟩

theorem arrange_arrange (k : CollType) (xs : List α) :
    arrange k (arrange k xs) = arrange k xs := arrange_congr (arrange_alike k xs)

theorem arrange_step (k : CollType) (x : α) (xs : List α) :
    arrange k (x :: arrange k xs) = arrange k (x :: xs) :=
  arrange_congr ((Alike.refl k [x]).append (arrange_alike k xs))

theorem arrange_nil (k : CollType) : arrange k ([] : List α) = [] :=
  Alike.nil_iff.mp (arrange_alike k [])

theorem arrange_eq_nil : arrange k xs = [] ↔ xs = [] := by
  rw [← arrange_nil k,arrange_eq_iff,Alike.nil_iff,arrange_nil]

theorem arrange_one (k : CollType) (x : α) : arrange k [x] = [x] := by
  cases k with
  | vec => rfl
  | hashBag => exact Multiset.toList_singleton x
  | hashSet => simp [arrange]

end Lists

/-! ### The value of an operator on collections -/

namespace CollectionLaw

variable {o : CollectionLaw} {n m : Nat}

theorem flat_member {x y : Term n} (mem : y ∈ o.flat x) : o.flat y = [y] := by
  generalize size : sizeOf x = k
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    subst size
    have last (alone : o.flatten → o.members? x = none) : o.flat y = [y] := by
      have form := flat_other alone
      by_cases h : o.neutral = some x
      · rw [form,ite_eq_left h] at mem
        cases mem
      · rw [ite_eq_right h] at form
        rw [form] at mem
        rwa [List.mem_singleton.mp mem]
    by_cases yes : o.flatten
    · cases found : o.members? x with
      | none => exact last fun _ => found
      | some ys =>
        obtain rfl := members_iff.mp found
        rw [flat_collection yes] at mem
        obtain ⟨z,inside,mem⟩ := List.mem_flatMap.mp mem
        have := smaller o.kind (liftClosed o.element) z inside
        exact ih _ (by simp only [collection,Tm.app.sizeOf_spec]; omega) mem rfl
    · exact last fun h => absurd h yes

theorem flat_bottom {xs : List (Term n)} (bottom : ∀ x ∈ xs, o.flat x = [x]) :
    xs.flatMap o.flat = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,bottom x List.mem_cons_self,
      ih fun y mem => bottom y (List.mem_cons_of_mem x mem)]
    rfl

theorem flat_simplest (yes : o.flatten) {xs : List (Term n)} (bottom : ∀ x ∈ xs, o.flat x = [x]) :
    o.flat (o.simplest xs) = xs := by
  unfold simplest
  split
  · cases h : (o.neutral : Option (Term n)) with
    | some e => exact flat_neutral h
    | none => exact flat_collection yes []
  · rename_i x
    rw [ite_eq_left yes]
    exact bottom x (List.mem_singleton_self x)
  · rw [flat_collection yes]
    exact flat_bottom bottom

variable (o) in
/-- The value of the operator on members with these values. -/
noncomputable def value (vs : List (Term n)) : Term n :=
  o.simplest (arrange o.kind (vs.flatMap o.flat))

theorem value_congr {us vs : List (Term n)}
    (h : Alike o.kind (us.flatMap o.flat) (vs.flatMap o.flat)) : o.value us = o.value vs :=
  congrArg o.simplest (arrange_congr h)

theorem value_alike {us vs : List (Term n)} (h : Alike o.kind us vs) : o.value us = o.value vs :=
  value_congr (h.flatMap _)

theorem value_nil : o.value ([] : List (Term n)) = o.neutral.getD (o.collection []) := by
  simp only [value,List.flatMap_nil,arrange_nil,simplest]

theorem flat_value (yes : o.flatten) (vs : List (Term n)) :
    Alike o.kind (o.flat (o.value vs)) (vs.flatMap o.flat) := by
  have like := arrange_alike o.kind (vs.flatMap o.flat)
  refine (Alike.of_eq (flat_simplest yes fun x mem => ?_)).trans like
  obtain ⟨y,_,inside⟩ := List.mem_flatMap.mp ((like.mem_iff x).mp mem)
  exact flat_member inside

/-- A term that is no collection of this operator is a value for its law. -/
theorem value_other (yes : o.flatten) {v : Term n} (none : o.members? v = none) :
    o.value [v] = v := by
  simp only [value,List.flatMap_cons,List.flatMap_nil,List.append_nil,flat_other fun _ => none]
  by_cases h : o.neutral = some v
  · rw [ite_eq_left h,arrange_nil,simplest,h,Option.getD_some]
  · rw [ite_eq_right h,arrange_one,simplest,ite_eq_left yes]

/-- A member that is the whole collection. -/
theorem value_single (yes : o.flatten) {vs : List (Term n)} (final : ∀ v ∈ vs, o.value [v] = v)
    {w : Term n} (one : arrange o.kind (vs.flatMap o.flat) = [w]) : w ∈ vs := by
  have like : Alike o.kind (vs.flatMap o.flat) [w] :=
    (arrange_alike o.kind _).symm.trans (.of_eq one)
  obtain ⟨v,here,inside⟩ := List.mem_flatMap.mp ((like.mem_iff w).mpr (List.mem_singleton_self w))
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem here
  rw [List.flatMap_append,List.flatMap_cons,← List.append_assoc] at like
  have form : o.value [v] = w := by
    simp only [value,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      arrange_congr (like.part inside),arrange_one,simplest,yes,ite_true]
  rwa [← form,final v here]

/-! ### The law does not change the value -/

section Law

variable {f : Term n → Option (Term m)}
  (unit : ∀ e, o.neutral = some e → ∃ e', o.neutral = some e' ∧ f e = some e')
include unit

omit unit in
private theorem extend {γ : Type} (g : List (Term m) → Option γ)
    (same : ∀ us vs, Alike o.kind (us.flatMap o.flat) (vs.flatMap o.flat) → g us = g vs)
    (us : List (Term m)) {as bs : List (Term m)}
    (h : Alike o.kind (as.flatMap o.flat) (bs.flatMap o.flat)) : g (us ++ as) = g (us ++ bs) := by
  refine same _ _ ?_
  rw [List.flatMap_append,List.flatMap_append]
  exact (Alike.refl _ _).append h

private theorem drop_units {γ : Type} (g : List (Term m) → Option γ)
    (same : ∀ us vs, Alike o.kind (us.flatMap o.flat) (vs.flatMap o.flat) → g us = g vs)
    (us : List (Term m)) (ys : List (Term n)) :
    ((ys.filter fun y => o.neutral != some y).mapM f).bind (fun as => g (us ++ as)) =
      (ys.mapM f).bind fun as => g (us ++ as) := by
  induction ys generalizing us with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : o.neutral = some y
    · obtain ⟨e,known,form⟩ := unit y h
      rw [List.filter_cons_of_neg (by simp [h]),ih,List.mapM_cons,form]
      cases ys.mapM f with
      | none => rfl
      | some as =>
        refine extend g same us ?_
        rw [List.flatMap_cons,flat_neutral known]
        exact .refl _ _
    · rw [List.filter_cons_of_pos (by simp [h]),List.mapM_cons,List.mapM_cons]
      cases f y with
      | none => rfl
      | some v =>
        have next := ih (us ++ [v])
        simp only [List.append_assoc,List.singleton_append] at next
        cases left : (ys.filter fun y => o.neutral != some y).mapM f <;>
          cases right : ys.mapM f <;> rw [left,right] at next <;> exact next

/-- Evaluate the members before or after one use of the law. The value
of the collection is the same. -/
theorem value_core (opens : o.flatten → ∀ ys, f (o.collection ys) = (ys.mapM f).map o.value)
    (us : List (Term m)) (xs : List (Term n)) :
    ((o.core xs).mapM f).map (fun vs => o.value (us ++ vs)) =
      (xs.mapM f).map fun vs => o.value (us ++ vs) := by
  induction xs generalizing us with
  | nil => rfl
  | cons x xs ih =>
    let g (as : List (Term m)) : Option (Term m) := (xs.mapM f).map fun vs => o.value (as ++ vs)
    have same : ∀ us vs, Alike o.kind (us.flatMap o.flat) (vs.flatMap o.flat) → g us = g vs := by
      intro us vs h
      refine congrArg (fun k => Option.map k _) (funext fun ws => value_congr ?_)
      rw [List.flatMap_append,List.flatMap_append]
      exact h.append (.refl _ _)
    have left : ((o.core (x :: xs)).mapM f).map (fun vs => o.value (us ++ vs)) =
        ((o.inside x).mapM f).bind fun as => g (us ++ as) := by
      rw [core_cons,List.mapM_append]
      cases (o.inside x).mapM f with
      | none => rfl
      | some as =>
        have next := ih (us ++ as)
        simp only [List.append_assoc] at next
        change _ = (xs.mapM f).map fun vs => o.value (us ++ as ++ vs)
        simp only [List.append_assoc]
        rw [← next]
        cases (o.core xs).mapM f <;> rfl
    have right : ((x :: xs).mapM f).map (fun vs => o.value (us ++ vs)) =
        (f x).bind fun v => g (us ++ [v]) := by
      rw [List.mapM_cons]
      cases f x with
      | none => rfl
      | some v =>
        change _ = (xs.mapM f).map fun vs => o.value (us ++ [v] ++ vs)
        simp only [List.append_assoc,List.singleton_append]
        cases xs.mapM f <;> rfl
    rw [left,right]
    rcases inside_cases (o := o) x with ⟨ys,yes,rfl,form⟩ | ⟨h,form⟩ | ⟨_,_,form⟩
    · rw [form,drop_units unit g same,opens yes]
      cases ys.mapM f with
      | none => rfl
      | some as =>
        refine extend g same us ?_
        simpa using (flat_value yes as).symm
    · obtain ⟨e,known,shown⟩ := unit x h
      rw [form,shown]
      refine extend g same us ?_
      rw [List.flatMap_cons,flat_neutral known]
      exact .refl _ _
    · rw [form,List.mapM_cons]
      cases f x <;> rfl

end Law

end CollectionLaw

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
