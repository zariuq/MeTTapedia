module

public import Mettapedia.Algebra.Collections.Unification
public import Mathlib.Data.List.Forall2

/-!
# Collection patterns that are never equal

A pattern lists some elements and names some rests, and each rest stands for
any collection. Two patterns are apart if they are different for all values of
their rests. The tests below find such pairs, given a test for two elements.

* **Sets.** A side without rests is apart from a side that lists an element
  which is apart from all of its elements (`setApart`). A common rest cannot be
  taken away: `{A} ∪ r = {B} ∪ r` holds for `r = {A,B}`
  (`Controls.sets_keep_a_common_rest`).
* **Bags.** What occurs on both sides is taken away first, one occurrence for
  one occurrence. This changes neither equality nor difference
  (`cancel_perm_iff`), for elements as well as for rests. Then a side without
  rests is apart from a side that lists more elements, or an element which is
  apart from all of its elements (`bagApart`).
* **Lists.** Equal lists are equal bags. In addition the elements are compared
  from the front as long as no unknown rest comes between, and in the same way
  from the back (`listApart`).

Each test is sound (`setApart_sound`, `bagApart_sound`, `listApart_sound`). If
the elements are names, so that two of them are apart as soon as they are not
the same, then the tests are also complete in these cases: for all sets
(`setApart_iff`), for bags with at most one rest on each side (`bagApart_iff`)
and for lists in which at most one rest follows the elements
(`listApart_iff`). `Controls` shows that both limits are necessary.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Algebra.Collections.Apartness

open Unification (Word)
open List (Perm Forall₂)

variable {α α' ι ι' β γ γ' : Type*}

/-! ## Patterns and their elements -/

/-- The elements of a pattern if `f` gives the value of each listed element and
`g` the elements of each rest. -/
def elements (f : α → β) (g : ι → List β) (xs : Word α ι) : List β :=
  xs.flatMap (Sum.elim (fun a => [f a]) g)

/-- The listed elements. -/
def listed (xs : Word α ι) : List α := xs.filterMap Sum.getLeft?

/-- The rests. -/
def rests (xs : Word α ι) : List ι := xs.filterMap Sum.getRight?

/-- The pattern has no rest. -/
def closed (xs : Word α ι) : Bool := xs.all Sum.isLeft

section Elements

variable {f : α → β} {g : ι → List β} {xs ys : Word α ι}

@[simp] theorem elements_nil : elements f g [] = [] := rfl

@[simp] theorem elements_left (a : α) : elements f g (.inl a :: xs) = f a :: elements f g xs := rfl

@[simp] theorem elements_right (r : ι) : elements f g (.inr r :: xs) = g r ++ elements f g xs := rfl

@[simp] theorem listed_nil : listed ([] : Word α ι) = [] := rfl
@[simp] theorem listed_left (a : α) : listed (.inl a :: xs) = a :: listed xs := rfl
@[simp] theorem listed_right (r : ι) : listed (.inr r :: xs) = listed xs := rfl
@[simp] theorem rests_nil : rests ([] : Word α ι) = [] := rfl
@[simp] theorem rests_left (a : α) : rests (.inl a :: xs) = rests xs := rfl
@[simp] theorem rests_right (r : ι) : rests (.inr r :: xs) = r :: rests xs := rfl
@[simp] theorem closed_nil : closed ([] : Word α ι) = true := rfl
@[simp] theorem closed_left (a : α) : closed (.inl a :: xs) = closed xs := rfl
@[simp] theorem closed_right (r : ι) : closed (.inr r :: xs) = false := rfl

theorem mem_listed {a : α} : a ∈ listed xs ↔ .inl a ∈ xs := by
  simp [listed,Sum.getLeft?_eq_some_iff]

theorem elements_reverse :
    elements f g xs.reverse = (elements f (fun r => (g r).reverse) xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have last (y : α ⊕ ι) : elements f g (xs.reverse ++ [y]) =
        elements f g xs.reverse ++ elements f g [y] := List.flatMap_append
    rw [List.reverse_cons,last,ih]
    cases x <;> simp

/-- Every value of a pattern contains the values of the listed elements. -/
theorem listed_sublist : ((listed xs).map f).Sublist (elements f g xs) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases x with
    | inl a => exact ih.cons_cons _
    | inr r => exact ih.trans (List.sublist_append_right _ _)

theorem elements_closed (h : closed xs) : elements f g xs = (listed xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl a => exact congrArg (f a :: ·) (ih h)
    | inr r => cases h

theorem rests_closed : closed xs ↔ rests xs = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp [ih]

end Elements

/-! ## The tests -/

/-- The second side has no rest, and the first lists an element that is apart
from all of its elements. -/
def lacks (apart : α → α → Bool) (xs ys : Word α ι) : Bool :=
  closed ys && (listed xs).any fun a => (listed ys).all (apart a)

/-- The second side has no rest, and the first lists more elements. -/
def longer (xs ys : Word α ι) : Bool :=
  closed ys && decide ((listed ys).length < (listed xs).length)

/-- Take away what occurs on both sides, one occurrence for one occurrence. -/
def cancel (eq : γ → γ → Bool) : List γ → List γ → List γ × List γ
  | [], ys => ([],ys)
  | x :: xs, ys =>
    if ys.any (eq x) then cancel eq xs (ys.eraseP (eq x))
    else (x :: (cancel eq xs ys).1,(cancel eq xs ys).2)

/-- One of the first two elements that can be compared is apart from the other,
or one side ends before the elements of the other do. -/
def frontApart (eq : α ⊕ ι → α ⊕ ι → Bool) (apart : α → α → Bool) : Word α ι → Word α ι → Bool
  | [], ys => !(listed ys).isEmpty
  | xs, [] => !(listed xs).isEmpty
  | .inl a :: xs, .inl b :: ys => apart a b || frontApart eq apart xs ys
  | .inr r :: xs, .inr s :: ys => eq (.inr r) (.inr s) && frontApart eq apart xs ys
  | _, _ => false

def setApart (apart : α → α → Bool) (xs ys : Word α ι) : Bool :=
  lacks apart xs ys || lacks (fun b a => apart a b) ys xs

def bagApart (eq : α ⊕ ι → α ⊕ ι → Bool) (apart : α → α → Bool) (xs ys : Word α ι) : Bool :=
  let left := cancel eq xs ys
  setApart apart left.1 left.2 || longer left.1 left.2 || longer left.2 left.1

def listApart (eq : α ⊕ ι → α ⊕ ι → Bool) (apart : α → α → Bool) (xs ys : Word α ι) : Bool :=
  bagApart eq apart xs ys || frontApart eq apart xs ys || frontApart eq apart xs.reverse ys.reverse

/-! ## Taking away what is common -/

section Cancel

variable {eq : γ → γ → Bool}

theorem cancel_mem : ∀ {xs ys : List γ},
    (∀ x ∈ (cancel eq xs ys).1, x ∈ xs) ∧ ∀ y ∈ (cancel eq xs ys).2, y ∈ ys
  | [], _ => ⟨fun _ h => h,fun _ h => h⟩
  | x :: xs, ys => by
    rw [cancel]
    split
    · exact ⟨fun z h => List.mem_cons_of_mem _ (cancel_mem.1 z h),
        fun z h => List.mem_of_mem_eraseP (cancel_mem.2 z h)⟩
    · refine ⟨fun z h => ?_,fun z h => cancel_mem.2 z h⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (cancel_mem.1 z h)

/-- Both sides contain what was taken away. -/
theorem cancel_spec (h : γ → List β) : ∀ {xs ys : List γ},
    (∀ x ∈ xs, ∀ y ∈ ys, eq x y → (h x).Perm (h y)) →
    ∃ c, (xs.flatMap h).Perm (c ++ (cancel eq xs ys).1.flatMap h) ∧
      (ys.flatMap h).Perm (c ++ (cancel eq xs ys).2.flatMap h)
  | [], _, _ => ⟨[],.refl _,.refl _⟩
  | x :: xs, ys, same => by
    have later := fun z (h : z ∈ xs) => same z (List.mem_cons_of_mem _ h)
    rw [cancel]
    split
    · next found =>
      obtain ⟨y,inside,alike⟩ := List.any_eq_true.mp found
      obtain ⟨z,ls,rs,_,alike,rfl,erased⟩ := List.exists_of_eraseP inside alike
      have front := same x List.mem_cons_self z (by simp) alike
      rw [erased]
      obtain ⟨c,left,right⟩ := cancel_spec h (xs := xs) (ys := ls ++ rs)
        fun x inside y at_ => later x inside y (by
          rcases List.mem_append.mp at_ with at_ | at_ <;> simp [at_])
      refine ⟨h x ++ c,?_,?_⟩
      · rw [List.flatMap_cons,List.append_assoc]
        exact left.append_left _
      · rw [List.append_assoc]
        refine .trans ?_ (front.symm.append_right _ |>.trans (right.append_left _))
        simp only [List.flatMap_append,List.flatMap_cons]
        rw [← List.append_assoc,← List.append_assoc]
        exact List.perm_append_comm.append_right _
    · obtain ⟨c,left,right⟩ := cancel_spec h (ys := ys) later
      refine ⟨c,?_,right⟩
      rw [List.flatMap_cons,List.flatMap_cons]
      exact (left.append_left _).trans (by
        rw [← List.append_assoc,← List.append_assoc]
        exact List.perm_append_comm.append_right _)

/-- Taking away common parts changes neither equality nor difference. -/
theorem cancel_perm_iff (h : γ → List β) {xs ys : List γ}
    (same : ∀ x ∈ xs, ∀ y ∈ ys, eq x y → (h x).Perm (h y)) :
    (xs.flatMap h).Perm (ys.flatMap h) ↔
      ((cancel eq xs ys).1.flatMap h).Perm ((cancel eq xs ys).2.flatMap h) := by
  obtain ⟨c,left,right⟩ := cancel_spec h same
  exact ⟨fun p => (List.perm_append_left_iff c).mp (left.symm.trans (p.trans right)),
    fun p => left.trans ((p.append_left c).trans right.symm)⟩

/-- Nothing common is left. -/
theorem cancel_disjoint [DecidableEq γ] : ∀ {xs ys : List γ},
    ∀ x ∈ (cancel (fun x y => decide (x = y)) xs ys).1,
      x ∉ (cancel (fun x y => decide (x = y)) xs ys).2
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: xs, ys, z, h => by
    rw [cancel] at h ⊢
    split at h
    · next found => rw [ite_eq_left found]; exact cancel_disjoint z h
    · next none =>
      rw [ite_eq_right none]
      rcases List.mem_cons.mp h with rfl | h
      · intro inside
        exact none (List.any_eq_true.mpr ⟨z,cancel_mem.2 z inside,decide_eq_true rfl⟩)
      · exact cancel_disjoint z h

theorem cancel_sublist : ∀ {xs ys : List γ},
    (cancel eq xs ys).1.Sublist xs ∧ (cancel eq xs ys).2.Sublist ys
  | [], _ => ⟨.refl _,.refl _⟩
  | x :: xs, ys => by
    rw [cancel]
    split
    · exact ⟨cancel_sublist.1.cons _,cancel_sublist.2.trans List.eraseP_sublist⟩
    · exact ⟨cancel_sublist.1.cons_cons _,cancel_sublist.2⟩

end Cancel

/-! ## Soundness -/

section Soundness

variable {f : α → β} {g : ι → List β} {xs ys : Word α ι}
    {eq : α ⊕ ι → α ⊕ ι → Bool} {apart : α → α → Bool}

theorem lacks_sound (h : ∀ a ∈ listed xs, ∀ b ∈ listed ys, apart a b → f a ≠ f b)
    (found : lacks apart xs ys) : ∃ v ∈ elements f g xs, v ∉ elements f g ys := by
  obtain ⟨shut,found⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨a,inside,far⟩ := List.any_eq_true.mp found
  refine ⟨f a,listed_sublist.subset (List.mem_map_of_mem inside),fun here => ?_⟩
  rw [elements_closed shut] at here
  obtain ⟨b,at_,same⟩ := List.mem_map.mp here
  exact h a inside b at_ (List.all_eq_true.mp far b at_) same.symm

/-- Sets that are apart have different elements for all values of their rests. -/
theorem setApart_sound (h : ∀ a ∈ listed xs, ∀ b ∈ listed ys, apart a b → f a ≠ f b)
    (found : setApart apart xs ys) : ¬ ∀ v, v ∈ elements f g xs ↔ v ∈ elements f g ys := by
  intro same
  rcases Bool.or_eq_true_iff.mp found with found | found
  · obtain ⟨v,here,away⟩ := lacks_sound (g := g) h found
    exact away ((same v).mp here)
  · obtain ⟨v,here,away⟩ := lacks_sound (g := g)
      (fun b hb a ha far same => h a ha b hb far same.symm) found
    exact away ((same v).mpr here)

theorem longer_sound (found : longer xs ys) :
    (elements f g ys).length < (elements f g xs).length := by
  obtain ⟨shut,more⟩ := Bool.and_eq_true_iff.mp found
  rw [elements_closed shut,List.length_map]
  have := (listed_sublist (f := f) (g := g) (xs := xs)).length_le
  rw [List.length_map] at this
  exact (of_decide_eq_true more).trans_le this

/-- Bags that are apart are different for all values of their rests. -/
theorem bagApart_sound
    (he : ∀ x ∈ xs, ∀ y ∈ ys, eq x y →
      (Sum.elim (fun a => [f a]) g x).Perm (Sum.elim (fun a => [f a]) g y))
    (h : ∀ a ∈ listed xs, ∀ b ∈ listed ys, apart a b → f a ≠ f b)
    (found : bagApart eq apart xs ys) : ¬ (elements f g xs).Perm (elements f g ys) := by
  intro same
  have same : (elements f g (cancel eq xs ys).1).Perm (elements f g (cancel eq xs ys).2) :=
    (cancel_perm_iff _ he).mp same
  simp only [bagApart,Bool.or_eq_true] at found
  rcases found with (found | found) | found
  · refine setApart_sound (fun a ha b hb => h a ?_ b ?_) found fun _ => same.mem_iff
    · exact mem_listed.mpr (cancel_mem.1 _ (mem_listed.mp ha))
    · exact mem_listed.mpr (cancel_mem.2 _ (mem_listed.mp hb))
  · exact absurd same.length_eq (longer_sound found).ne'
  · exact absurd same.length_eq (longer_sound found).ne

theorem frontApart_sound : ∀ {xs ys : Word α ι},
    (∀ r, .inr r ∈ xs → ∀ s, .inr s ∈ ys → eq (.inr r) (.inr s) → g r = g s) →
    (∀ a ∈ listed xs, ∀ b ∈ listed ys, apart a b → f a ≠ f b) →
    frontApart eq apart xs ys → elements f g xs ≠ elements f g ys
  | [], ys, _, _, found => by
    intro same
    have := (listed_sublist (f := f) (g := g) (xs := ys)).length_le
    rw [← same] at this
    cases listed ys <;> simp_all [frontApart]
  | x :: xs, [], _, _, found => by
    intro same
    have := (listed_sublist (f := f) (g := g) (xs := x :: xs)).length_le
    rw [same] at this
    cases x <;> cases h : listed xs <;> simp_all [frontApart]
  | .inl a :: xs, .inl b :: ys, he, h, found => by
    intro same
    obtain ⟨head,tail⟩ := List.cons.inj same
    rcases Bool.or_eq_true_iff.mp found with found | found
    · exact h a List.mem_cons_self b List.mem_cons_self found head
    · exact frontApart_sound
        (fun r hr s hs => he r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs))
        (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) found tail
  | .inr r :: xs, .inr s :: ys, he, h, found => by
    intro same
    obtain ⟨alike,found⟩ := Bool.and_eq_true_iff.mp found
    simp only [elements_right,he r List.mem_cons_self s List.mem_cons_self alike,
      List.append_cancel_left_eq] at same
    exact frontApart_sound
      (fun r hr s hs => he r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs)) h found same
  | .inl _ :: _, .inr _ :: _, _, _, found => by cases found
  | .inr _ :: _, .inl _ :: _, _, _, found => by cases found

/-- Lists that are apart are different for all values of their rests. -/
theorem listApart_sound
    (he : ∀ x ∈ xs, ∀ y ∈ ys, eq x y →
      Sum.elim (fun a => [f a]) g x = Sum.elim (fun a => [f a]) g y)
    (h : ∀ a ∈ listed xs, ∀ b ∈ listed ys, apart a b → f a ≠ f b)
    (found : listApart eq apart xs ys) : elements f g xs ≠ elements f g ys := by
  intro same
  simp only [listApart,Bool.or_eq_true] at found
  rcases found with (found | found) | found
  · exact bagApart_sound (fun x hx y hy at_ => .of_eq (he x hx y hy at_)) h found (.of_eq same)
  · exact frontApart_sound (fun r hr s hs => he _ hr _ hs) h found same
  · refine frontApart_sound (f := f) (g := fun r => (g r).reverse) (xs := xs.reverse)
      (ys := ys.reverse) (fun r hr s hs at_ => congrArg List.reverse
        (he _ (List.mem_reverse.mp hr) _ (List.mem_reverse.mp hs) at_))
      (fun a ha b hb => h a (mem_listed.mpr (List.mem_reverse.mp (mem_listed.mp ha))) b
        (mem_listed.mpr (List.mem_reverse.mp (mem_listed.mp hb)))) found ?_
    simpa [elements_reverse] using same

end Soundness

/-! ## Related patterns

The tests use nothing but the answers for pairs of elements. If these answers
carry over, so does the result. -/

section Relation

variable {R₁ R₂ : α → α' → Prop} {S₁ S₂ : ι → ι' → Prop}
    {xs ys : Word α ι} {xs' ys' : Word α' ι'}
    {eq : α ⊕ ι → α ⊕ ι → Bool} {eq' : α' ⊕ ι' → α' ⊕ ι' → Bool}
    {apart : α → α → Bool} {apart' : α' → α' → Bool}

theorem listed_rel (h : Forall₂ (Sum.LiftRel R₁ S₁) xs xs') : Forall₂ R₁ (listed xs) (listed xs') := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    cases h with
    | inl h => exact .cons h ih
    | inr => exact ih

theorem closed_rel (h : Forall₂ (Sum.LiftRel R₁ S₁) xs xs') : closed xs = closed xs' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    cases h with
    | inl => exact ih
    | inr => rfl

theorem all_rel {R : γ → γ' → Prop} {p : γ → Bool} {q : γ' → Bool} {l : List γ} {l' : List γ'}
    (h : Forall₂ R l l') (each : ∀ x y, R x y → p x → q y) (all : l.all p) : l'.all q := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp all
    exact Bool.and_eq_true_iff.mpr ⟨each _ _ h here,ih rest⟩

theorem any_rel {R : γ → γ' → Prop} {p : γ → Bool} {q : γ' → Bool} {l : List γ} {l' : List γ'}
    (h : Forall₂ R l l') (each : ∀ x y, R x y → p x → q y) (any : l.any p) : l'.any q := by
  induction h with
  | nil => cases any
  | cons h _ ih =>
    rcases Bool.or_eq_true_iff.mp any with here | rest
    · exact Bool.or_eq_true_iff.mpr (.inl (each _ _ h here))
    · exact Bool.or_eq_true_iff.mpr (.inr (ih rest))

theorem eraseP_rel {R : γ → γ' → Prop} {p : γ → Bool} {q : γ' → Bool} {l : List γ} {l' : List γ'}
    (h : Forall₂ R l l') (each : ∀ x y, R x y → p x = q y) :
    Forall₂ R (l.eraseP p) (l'.eraseP q) := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys h hs ih =>
    rw [List.eraseP_cons,List.eraseP_cons,each x y h]
    cases q y with
    | true => exact hs
    | false => exact .cons h ih

theorem cancel_rel {R S : γ → γ' → Prop} {eq : γ → γ → Bool} {eq' : γ' → γ' → Bool}
    (he : ∀ x x' y y', R x x' → S y y' → eq x y = eq' x' y') {xs : List γ} {xs' : List γ'}
    (hx : Forall₂ R xs xs') : ∀ {ys : List γ} {ys' : List γ'}, Forall₂ S ys ys' →
      Forall₂ R (cancel eq xs ys).1 (cancel eq' xs' ys').1 ∧
      Forall₂ S (cancel eq xs ys).2 (cancel eq' xs' ys').2 := by
  induction hx with
  | nil => exact fun hy => ⟨.nil,hy⟩
  | @cons x x' xs xs' h hs ih =>
    intro ys ys' hy
    have found : ys.any (eq x) = ys'.any (eq' x') := Bool.eq_iff_iff.mpr
      ⟨any_rel hy fun y y' e => (he x x' y y' h e ▸ ·),
        any_rel hy.flip fun y' y e => (he x x' y y' h e ▸ ·)⟩
    rw [cancel,cancel,found]
    split
    · exact ih (eraseP_rel hy fun y y' => he x x' y y' h)
    · exact ⟨.cons h (ih hy).1,(ih hy).2⟩

theorem lacks_rel (hx : Forall₂ (Sum.LiftRel R₁ S₁) xs xs') (hy : Forall₂ (Sum.LiftRel R₂ S₂) ys ys')
    (h : ∀ a a' b b', R₁ a a' → R₂ b b' → apart a b → apart' a' b')
    (found : lacks apart xs ys) : lacks apart' xs' ys' := by
  obtain ⟨shut,found⟩ := Bool.and_eq_true_iff.mp found
  rw [closed_rel hy] at shut
  exact Bool.and_eq_true_iff.mpr ⟨shut,any_rel (listed_rel hx) (fun a a' ha far =>
    all_rel (listed_rel hy) (fun b b' hb => h a a' b b' ha hb) far) found⟩

theorem longer_rel (hx : Forall₂ (Sum.LiftRel R₁ S₁) xs xs')
    (hy : Forall₂ (Sum.LiftRel R₂ S₂) ys ys') : longer xs ys = longer xs' ys' := by
  rw [longer,longer,closed_rel hy,(listed_rel hx).length_eq,(listed_rel hy).length_eq]

theorem setApart_rel (hx : Forall₂ (Sum.LiftRel R₁ S₁) xs xs')
    (hy : Forall₂ (Sum.LiftRel R₂ S₂) ys ys')
    (h : ∀ a a' b b', R₁ a a' → R₂ b b' → apart a b → apart' a' b')
    (found : setApart apart xs ys) : setApart apart' xs' ys' := by
  rcases Bool.or_eq_true_iff.mp found with found | found
  · exact Bool.or_eq_true_iff.mpr (.inl (lacks_rel hx hy h found))
  · exact Bool.or_eq_true_iff.mpr (.inr
      (lacks_rel hy hx (fun b b' a a' hb ha => h a a' b b' ha hb) found))

theorem bagApart_rel (hx : Forall₂ (Sum.LiftRel R₁ S₁) xs xs')
    (hy : Forall₂ (Sum.LiftRel R₂ S₂) ys ys')
    (he : ∀ x x' y y', Sum.LiftRel R₁ S₁ x x' → Sum.LiftRel R₂ S₂ y y' → eq x y = eq' x' y')
    (h : ∀ a a' b b', R₁ a a' → R₂ b b' → apart a b → apart' a' b')
    (found : bagApart eq apart xs ys) : bagApart eq' apart' xs' ys' := by
  obtain ⟨left,right⟩ := cancel_rel he hx hy
  simp only [bagApart,Bool.or_eq_true] at found ⊢
  rw [← longer_rel left right,← longer_rel right left]
  exact found.imp_left (Or.imp_left (setApart_rel left right h))

theorem frontApart_rel
    (he : ∀ x x' y y', Sum.LiftRel R₁ S₁ x x' → Sum.LiftRel R₂ S₂ y y' → eq x y = eq' x' y')
    (h : ∀ a a' b b', R₁ a a' → R₂ b b' → apart a b → apart' a' b')
    (hx : Forall₂ (Sum.LiftRel R₁ S₁) xs xs') : ∀ {ys : Word α ι} {ys' : Word α' ι'},
      Forall₂ (Sum.LiftRel R₂ S₂) ys ys' →
      frontApart eq apart xs ys → frontApart eq' apart' xs' ys' := by
  induction hx with
  | nil =>
    intro ys ys' hy found
    have size := (listed_rel hy).length_eq
    simp only [frontApart,Bool.not_eq_true',List.isEmpty_eq_false_iff,ne_eq,
      ← List.length_eq_zero_iff] at found ⊢
    omega
  | @cons x x' xs xs' hx hs ih =>
    intro ys ys' hy found
    cases hy with
    | nil =>
      have size := (listed_rel (.cons hx hs)).length_eq
      have here (x : α ⊕ ι) xs : frontApart eq apart (x :: xs) [] =
        !(listed (x :: xs)).isEmpty := by cases x <;> rfl
      have there (x : α' ⊕ ι') xs : frontApart eq' apart' (x :: xs) [] =
        !(listed (x :: xs)).isEmpty := by cases x <;> rfl
      rw [here] at found
      rw [there]
      simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff,ne_eq,
        ← List.length_eq_zero_iff] at found ⊢
      omega
    | cons hy more =>
      cases hx with
      | inl ha =>
        cases hy with
        | inl hb =>
          exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp found).imp
            (h _ _ _ _ ha hb) (ih more))
        | inr => cases found
      | inr hr =>
        cases hy with
        | inl => cases found
        | inr hs =>
          obtain ⟨alike,found⟩ := Bool.and_eq_true_iff.mp found
          exact Bool.and_eq_true_iff.mpr ⟨(he _ _ _ _ (.inr hr) (.inr hs)) ▸ alike,ih more found⟩

theorem listApart_rel (hx : Forall₂ (Sum.LiftRel R₁ S₁) xs xs')
    (hy : Forall₂ (Sum.LiftRel R₂ S₂) ys ys')
    (he : ∀ x x' y y', Sum.LiftRel R₁ S₁ x x' → Sum.LiftRel R₂ S₂ y y' → eq x y = eq' x' y')
    (h : ∀ a a' b b', R₁ a a' → R₂ b b' → apart a b → apart' a' b')
    (found : listApart eq apart xs ys) : listApart eq' apart' xs' ys' := by
  simp only [listApart,Bool.or_eq_true] at found ⊢
  exact found.imp (Or.imp (bagApart_rel hx hy he h) (frontApart_rel he h hx hy))
    (frontApart_rel he h (List.forall₂_reverse_iff.mpr hx) (List.forall₂_reverse_iff.mpr hy))

end Relation

/-! ## Names

Names are apart as soon as they are not the same. -/

section Names

variable [DecidableEq α]

def unequal (a b : α) : Bool := decide (a ≠ b)

theorem lacks_names {xs ys : Word α ι} {apart : α → α → Bool} (h : ∀ a b, apart a b ↔ a ≠ b)
    (none : ¬ lacks apart xs ys) (shut : closed ys) : listed xs ⊆ listed ys := by
  intro a inside
  by_contra away
  exact none (Bool.and_eq_true_iff.mpr ⟨shut,List.any_eq_true.mpr ⟨a,inside,
    List.all_eq_true.mpr fun b here => (h a b).mpr fun same => away (same ▸ here)⟩⟩)

theorem setApart_names {xs ys : Word α ι} (none : ¬ setApart unequal xs ys) :
    (closed ys → listed xs ⊆ listed ys) ∧ (closed xs → listed ys ⊆ listed xs) := by
  simp only [setApart,Bool.or_eq_true,not_or] at none
  exact ⟨lacks_names (fun _ _ => decide_eq_true_iff) none.1,
    lacks_names (fun _ _ => decide_eq_true_iff.trans ne_comm) none.2⟩

omit [DecidableEq α] in
theorem mem_elements {g : ι → List α} {xs : Word α ι} {v : α} :
    v ∈ elements id g xs ↔ v ∈ listed xs ∨ ∃ r ∈ rests xs, v ∈ g r := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp [ih,or_assoc,or_left_comm]

/-- The test finds all pairs of sets of names that differ for all values of
their rests. -/
theorem setApart_iff (xs ys : Word α ι) : setApart unequal xs ys ↔
    ∀ g : ι → List α, ¬ ∀ v, v ∈ elements id g xs ↔ v ∈ elements id g ys := by
  refine ⟨fun found g => setApart_sound (fun _ _ _ _ => of_decide_eq_true) found,fun all => ?_⟩
  by_contra none
  obtain ⟨left,right⟩ := setApart_names none
  have go {xs ys : Word α ι} (sub : closed ys → listed xs ⊆ listed ys) {l : List α}
      (hl : ∀ v, v ∈ l ↔ v ∈ listed xs ∨ v ∈ listed ys) {v : α}
      (h : v ∈ elements id (fun _ => l) xs) : v ∈ elements id (fun _ => l) ys := by
    have both : v ∈ listed xs ∨ v ∈ listed ys := (mem_elements.mp h).elim .inl
      fun ⟨_,_,here⟩ => (hl v).mp here
    refine mem_elements.mpr ?_
    by_cases shut : closed ys
    · exact .inl (both.elim (fun here => sub shut here) id)
    · obtain ⟨r,here⟩ := List.exists_mem_of_ne_nil _ fun none => shut (rests_closed.mpr none)
      exact .inr ⟨r,here,(hl v).mpr both⟩
  exact all (fun _ => listed xs ++ listed ys) fun v =>
    ⟨go left fun _ => List.mem_append,go right fun _ => List.mem_append.trans or_comm⟩

omit [DecidableEq α] in
theorem elements_one {g : ι → List α} {l : List α} : ∀ {xs : Word α ι}, (rests xs).length ≤ 1 →
    (∀ r ∈ rests xs, g r = l) →
    (elements id g xs).Perm (listed xs ++ if closed xs then [] else l)
  | [], _, _ => .refl _
  | .inl a :: xs, one, all => (elements_one (xs := xs) one all).cons a
  | .inr r :: xs, one, all => by
    have shut : closed xs := rests_closed.mpr (List.length_eq_zero_iff.mp (by simpa using one))
    rw [elements_right,all r List.mem_cons_self,elements_closed shut,List.map_id]
    exact List.perm_append_comm

/-- The test finds all pairs of bags of names with at most one rest on each
side that differ for all values of their rests. -/
theorem bagApart_iff [DecidableEq ι] {xs ys : Word α ι} (hx : (rests xs).length ≤ 1)
    (hy : (rests ys).length ≤ 1) : bagApart (fun x y => decide (x = y)) unequal xs ys ↔
      ∀ g : ι → List α, ¬ (elements id g xs).Perm (elements id g ys) := by
  have same (g : ι → List α) : ∀ x ∈ xs, ∀ y ∈ ys, decide (x = y) →
      (Sum.elim (fun a => [id a]) g x).Perm (Sum.elim (fun a => [id a]) g y) :=
    fun x _ y _ h => of_decide_eq_true h ▸ .refl _
  refine ⟨fun found g => bagApart_sound (same g) (fun _ _ _ _ => of_decide_eq_true) found,
    fun all => ?_⟩
  by_contra none
  simp only [bagApart,Bool.or_eq_true,not_or] at none
  obtain ⟨left,right⟩ := setApart_names none.1.1
  have other := cancel_disjoint (xs := xs) (ys := ys)
  have one := ((cancel_sublist (eq := fun x y => decide (x = y)) (xs := xs) (ys := ys)).1.filterMap
    Sum.getRight?).length_le.trans hx
  have two := ((cancel_sublist (eq := fun x y => decide (x = y)) (xs := xs) (ys := ys)).2.filterMap
    Sum.getRight?).length_le.trans hy
  have back (g : ι → List α) := mt (cancel_perm_iff (Sum.elim (fun a => [id a]) g) (same g)).mpr
    (all g)
  generalize (cancel (fun x y => decide (x = y)) xs ys).1 = us at *
  generalize (cancel (fun x y => decide (x = y)) xs ys).2 = vs at *
  have mem_rests {zs : Word α ι} {r : ι} : r ∈ rests zs ↔ .inr r ∈ zs := by
    simp [rests,Sum.getRight?_eq_some_iff]
  refine back (fun r => if r ∈ rests us then listed vs else listed us) ?_
  refine (elements_one one fun r h => ite_eq_left h).trans (.trans ?_
    (elements_one two fun r h => ite_eq_right fun here =>
      other _ (mem_rests.mp here) (mem_rests.mp h)).symm)
  have empty {l l' : List α} (sub : l ⊆ l') (apart : ∀ a ∈ l, a ∉ l') : l = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun a h => apart a h (sub h)
  have apart (a) (ha : a ∈ listed us) (hb : a ∈ listed vs) : False :=
    other _ (mem_listed.mp ha) (mem_listed.mp hb)
  by_cases shut : closed us <;> by_cases shut' : closed vs
  · simp [empty (left shut') apart,empty (right shut) fun a h h' => apart a h' h]
  · simp [shut,shut',empty (right shut) fun a h h' => apart a h' h]
  · simp [shut,shut',empty (left shut') apart]
  · simpa [shut,shut'] using List.perm_append_comm

/-- The elements `as`, and then a rest if there is one. -/
def trailing (as : List α) (r : Option ι) : Word α ι := as.map .inl ++ r.toList.map .inr

omit [DecidableEq α] in
theorem elements_trailing {g : ι → List α} (as : List α) (r : Option ι) :
    elements id g (trailing as r) = as ++ (r.map g).getD [] := by
  induction as with
  | nil => cases r <;> simp [trailing]
  | cons a as ih => exact congrArg (a :: ·) ih

theorem front_names {eq : α ⊕ ι → α ⊕ ι → Bool} {r s : Option ι} : ∀ {as bs : List α},
    ¬ frontApart eq unequal (trailing as r) (trailing bs s) →
    (∃ cs, bs = as ++ cs ∧ (cs ≠ [] → r.isSome)) ∨ ∃ cs, as = bs ++ cs ∧ (cs ≠ [] → s.isSome)
  | [], bs, h => by
    refine .inl ⟨bs,rfl,fun more => ?_⟩
    obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil more
    cases r with
    | none => simp [trailing,frontApart] at h
    | some => rfl
  | a :: as, [], h => by
    refine .inr ⟨a :: as,rfl,fun _ => ?_⟩
    cases s with
    | none => simp [trailing,frontApart] at h
    | some => rfl
  | a :: as, b :: bs, h => by
    have whole : ¬ (unequal a b || frontApart eq unequal (trailing as r) (trailing bs s)) := h
    obtain ⟨same,rest⟩ := not_or.mp (mt Bool.or_eq_true_iff.mpr whole)
    obtain rfl : a = b := by simpa [unequal] using same
    exact (front_names rest).imp
      (fun ⟨cs,here,more⟩ => ⟨cs,by rw [here]; rfl,more⟩)
      fun ⟨cs,here,more⟩ => ⟨cs,by rw [here]; rfl,more⟩

/-- The test finds all pairs of lists of names with a rest at most at the end
that differ for all values of their rests. -/
theorem listApart_iff [DecidableEq ι] (as bs : List α) (r s : Option ι) :
    listApart (fun x y => decide (x = y)) unequal (trailing as r) (trailing bs s) ↔
      ∀ g : ι → List α, elements id g (trailing as r) ≠ elements id g (trailing bs s) := by
  refine ⟨fun found g => listApart_sound (eq := fun x y => decide (x = y))
    (fun x _ y _ h => of_decide_eq_true h ▸ rfl) (fun _ _ _ _ => of_decide_eq_true) found,
    fun all => ?_⟩
  by_contra missed
  simp only [listApart,Bool.or_eq_true,not_or] at missed
  have one (as : List α) (r : Option ι) : (rests (trailing as r)).length ≤ 1 := by
    induction as with
    | nil => cases r <;> simp [trailing]
    | cons a as ih => exact ih
  simp only [bagApart_iff (one as r) (one bs s),not_forall,not_not,elements_trailing] at missed all
  obtain ⟨⟨⟨g,bag⟩,front⟩,_⟩ := missed
  have size := bag.length_eq
  rcases front_names front with ⟨cs,rfl,more⟩ | ⟨cs,rfl,more⟩ <;> by_cases empty : cs = []
  · subst empty
    exact all (fun _ => []) (by cases r <;> cases s <;> simp)
  · obtain ⟨r,rfl⟩ := Option.isSome_iff_exists.mp (more empty)
    cases s with
    | none => exact all (fun _ => cs) (by simp)
    | some s =>
      by_cases same : r = s
      · subst same
        simp at size
        exact empty size
      · exact all (fun t => if t = r then cs else []) (by simp [Ne.symm same])
  · subst empty
    exact all (fun _ => []) (by cases r <;> cases s <;> simp)
  · obtain ⟨s,rfl⟩ := Option.isSome_iff_exists.mp (more empty)
    cases r with
    | none => exact all (fun _ => cs) (by simp)
    | some r =>
      by_cases same : r = s
      · subst same
        simp at size
        exact empty size
      · exact all (fun t => if t = s then cs else []) (by simp [same])

end Names

/-! ## Controls -/

namespace Controls

/-- A common rest of two sets cannot be taken away. -/
theorem sets_keep_a_common_rest :
    setApart unequal [.inl 1,.inr ()] [.inl 2,.inr ()] = false ∧
      ∀ v, v ∈ elements id (fun _ => [1,2]) [.inl 1,.inr ()] ↔
        v ∈ elements id (fun _ => [1,2]) [.inl 2,.inr ()] := by
  refine ⟨by decide,fun v => ?_⟩
  simp
  tauto

/-- A common rest of two bags can be taken away. -/
example : bagApart (fun x y => decide (x = y)) unequal [.inl 1,.inr ()] [.inl 2,.inr ()] := by
  decide

/-- A set without rests that has no such element. -/
example : setApart unequal [.inl 1,.inr ()] [.inl 2,.inl 3] := by decide

/-- The order decides for lists and not for bags: `{1} + {2} = {2} + {1}`. -/
theorem order_decides :
    listApart (fun x y => decide (x = y)) unequal [.inl 1,.inr 0] [.inl 2,.inr 1] ∧
      (elements id (fun r : ℕ => if r = 0 then [2] else [1]) [.inl 1,.inr 0]).Perm
        (elements id (fun r : ℕ => if r = 0 then [2] else [1]) [.inl 2,.inr 1]) := by
  exact ⟨by decide,.swap ..⟩

/-- The last elements decide as well. -/
example : listApart (fun x y => decide (x = y)) unequal [.inr 0,.inl 1] [.inr 1,.inl 2] := by
  decide

/-- With two rests on one side the test can miss a pair: two equal bags have
no single element. -/
theorem two_rests_can_be_missed :
    bagApart (fun x y => decide (x = y)) unequal [.inr (),.inr ()] [.inl 1] = false ∧
      ∀ g : Unit → List ℕ, ¬ (elements id g [.inr (),.inr ()]).Perm (elements id g [.inl 1]) := by
  refine ⟨by decide,fun g same => ?_⟩
  have := same.length_eq
  simp at this
  omega

theorem reversed_not_rotated : ∀ r : List ℕ, 1 :: 2 :: 3 :: r ≠ r ++ [3,2,1]
  | [] | [_] => by simp
  | [_,_] => by
    intro same
    simp only [List.cons_append,List.nil_append,List.cons.injEq] at same
    omega
  | a :: b :: c :: r => by
    intro same
    simp only [List.cons_append,List.cons.injEq] at same
    obtain ⟨rfl,rfl,rfl,same⟩ := same
    exact reversed_not_rotated r same

/-- If a rest does not come last, then the test can miss a pair of lists. -/
theorem inner_rest_can_be_missed :
    listApart (fun x y => decide (x = y)) unequal
      [.inl 1,.inl 2,.inl 3,.inr ()] [.inr (),.inl 3,.inl 2,.inl 1] = false ∧
      ∀ g : Unit → List ℕ, elements id g [.inl 1,.inl 2,.inl 3,.inr ()] ≠
        elements id g [.inr (),.inl 3,.inl 2,.inl 1] := by
  refine ⟨by decide,fun g => ?_⟩
  simpa using reversed_not_rotated (g ())

end Controls

end Mettapedia.Algebra.Collections.Apartness
