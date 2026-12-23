module

public import Mettapedia.Languages.MeTTa.Relay.MaterialOccurrence
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionReduction

/-!
# Spelling an address in a list

A position chooses a path through the original list. The term
of the path records skipped values and the actual suffixes.
In particular, changing an unvisited suffix need not change
the address but can change the evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.OccurrenceWords

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open MaterialSets.Hypersets MaterialOccurrence
open ProductRecursion (Plain)

universe u

variable {A : Type u} (a : Plain) (write : A → Plain)

def entries : List A → Plain
  | [] => .app (.const `nil) a
  | x::xs => .app (.app (.app (.const `cons) a) (write x)) (entries xs)

def claim (x : A) (xs : List A) : Plain :=
  .app (.app (.app (.const `Occurs) a) (write x)) (entries a write xs)

def frontTerm (x : A) (xs : List A) : Plain :=
  .app (.app (.app (.const `«first-at») a) (write x)) (entries a write xs)

def nextTerm (x y : A) (xs : List A) (p : Plain) : Plain :=
  .app (.app (.app (.app (.app (.const `«past-one») a) (write x)) (write y))
    (entries a write xs)) p

variable (x : A)

def word : (xs : List A) → Position x xs → Plain
  | [],⟨_,bad⟩ => by simp at bad
  | _::xs,⟨0,_⟩ => frontTerm a write x xs
  | y::xs,⟨k+1,h⟩ => nextTerm a write x y xs (word xs ⟨k,h⟩)

/-- Count skips. This alone establishes neither the presence of
the requested entry nor the correctness of any parameter. -/
def skips : Plain → ℕ
  | .app (.app (.app (.app (.app (.const `«past-one») _) _) _) _) p => skips p + 1
  | _ => 0

theorem skips_word (xs : List A) (p : Position x xs) :
    skips (word a write x xs p) = p.val := by
  induction xs with
  | nil => have := p.property; simp at this
  | cons y ys ih =>
    rcases p with ⟨_|k,h⟩
    · simp [word,frontTerm,skips]
    · rw [word,nextTerm,skips]
      exact congrArg Nat.succ (ih ⟨k,h⟩)

theorem word_injective (xs : List A) : Function.Injective (word a write x xs) :=
  fun i j h => Subtype.ext (by simpa only [skips_word] using congrArg skips h)

def locate [DecidableEq A] (xs : List A) (t : Plain) : Option (Position x xs) :=
  if h : xs[skips t]? = some x then
    let i : Position x xs := ⟨skips t,h⟩
    if word a write x xs i = t then some i else none
  else none

theorem locate_iff [DecidableEq A] (xs : List A) (t : Plain) (p : Position x xs) :
    locate a write x xs t = some p ↔ word a write x xs p = t := by
  constructor
  · intro yes
    unfold locate at yes
    split at yes
    · dsimp only at yes
      split at yes
      · cases Option.some.inj yes; assumption
      · contradiction
    · contradiction
  · rintro rfl
    simp [locate,skips_word,p.property]
    exact ⟨rfl,rfl⟩

section
variable (D : PresentedType A) (xs : List A)

noncomputable def term (w : Member D x xs) : Plain :=
  word a write x xs (positions D x xs w)

theorem term_injective : Function.Injective (term a write x D xs) :=
  fun _ _ e => (positions D x xs).injective (word_injective a write x xs e)

theorem term_address (w : Member D x xs) :
    skips (term a write x D xs w) = (graphPositions D x xs w).val :=
  skips_word a write x xs _

theorem at_iff [DecidableEq A] (t : Plain) :
    (locate a write x xs t).isSome ↔ ∃ w : Member D x xs, term a write x D xs w = t := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨(positions D x xs).symm p,?_⟩
    rw [term,Equiv.apply_symm_apply]
    exact (locate_iff a write x xs t p).mp h
  · rintro ⟨w,h⟩
    exact ⟨_,(locate_iff a write x xs t (positions D x xs w)).mpr h⟩
end

theorem entries_injective (distinct : Function.Injective write) :
    Function.Injective (entries a write) := by
  intro xs
  induction xs with
  | nil =>
    intro ys e
    cases ys <;> simp [entries] at e ⊢
  | cons x xs ih =>
    intro ys e
    cases ys with
    | nil => simp [entries] at e
    | cons y ys =>
      simp only [entries,Tm.app.injEq,true_and] at e
      exact congrArg₂ List.cons (distinct e.1) (ih e.2)

/-- The same path at a new list type?  Its arguments determine the
old list, even if the answer at the requested position did not change. -/
theorem word_faithful (distinct : Function.Injective write)
    {xs ys : List A} {y : A} (p : Position x xs) (q : Position y ys)
    (e : word a write x xs p = word a write y ys q) :
    x = y ∧ xs = ys ∧ p.val = q.val := by
  have rank := congrArg skips e
  rw [skips_word,skips_word] at rank
  rcases p with ⟨i,h⟩
  rcases q with ⟨j,g⟩
  change i = j at rank
  subst j
  cases xs with
  | nil => simp at h
  | cons u us =>
    cases ys with
    | nil => simp at g
    | cons v vs =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj (show some u = some x from h)
        obtain rfl := Option.some.inj (show some v = some y from g)
        simp only [word,frontTerm,Tm.app.injEq,true_and] at e
        exact ⟨distinct e.1,congrArg₂ List.cons (distinct e.1)
          (entries_injective a write distinct e.2),rfl⟩
      | succ k =>
        simp only [word,nextTerm,Tm.app.injEq,true_and] at e
        exact ⟨distinct e.1.1.1,congrArg₂ List.cons (distinct e.1.1.2)
          (entries_injective a write distinct e.1.2),rfl⟩

theorem reuse_iff [DecidableEq A] (distinct : Function.Injective write)
    {xs : List A} (p : Position x xs) (y : A) (ys : List A) :
    (locate a write y ys (word a write x xs p)).isSome ↔ x = y ∧ xs = ys := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨e,g,_⟩ := word_faithful a write x distinct p q ((locate_iff _ _ _ _ _ _).mp h).symm
    exact ⟨e,g⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨p,(locate_iff _ _ _ _ _ _).mpr rfl⟩

theorem reuse_material [DecidableEq A] (distinct : Function.Injective write)
    (D : PresentedType A) {xs : List A} (w : Member D x xs) (y : A) (ys : List A) :
    (locate a write y ys (term a write x D xs w)).isSome ↔
      w.val ∈ (model D y ys).carrier := by
  rw [term,reuse_iff a write x distinct,valid_at]

theorem same_address (y : A) :
    ∃ (i : Position x [x]) (j : Position x [x,y]),
      i.val = j.val ∧ word a write x [x] i ≠ word a write x [x,y] j := by
  refine ⟨⟨0,rfl⟩,⟨0,rfl⟩,rfl,?_⟩
  simp [word,frontTerm,entries]

end Mettapedia.Languages.MeTTa.Relay.OccurrenceWords
