module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchangeOrbit

/-! # Checking a supplied exchange path without enumerating its orbit
Each index selects two adjacent entries in the *current* word. Only
that index's forward prefix is sent to the existing exchange oracle. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange
variable {I : Type}

def swapAt (test : Oracle I) (pre : List I) : Nat → List I → Option (List I)
  | 0,a::b::xs => if test pre a b then some (b::a::xs) else none
  | i+1,a::xs => (swapAt test (pre++[a]) i xs).map (a::·)
  | _,_ => none

theorem swapAt_sound (test : Oracle I) (pre : List I) (i : Nat) (xs ys : List I)
    (ok : swapAt test pre i xs = some ys) : Edge test pre xs ys := by
  induction i generalizing pre xs ys with
  | zero =>
    cases xs with
    | nil => cases ok
    | cons a xs =>
      cases xs with
      | nil => cases ok
      | cons b rest =>
        cases h : test pre a b <;> simp [swapAt,h] at ok
        subst ys; exact .here _ _ _ _ h
  | succ i ih =>
    cases xs with
    | nil => cases ok
    | cons a xs =>
      obtain ⟨later,yes,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .next _ _ (ih _ _ _ yes)

theorem swapAt_exact (test : Oracle I) (pre xs ys : List I) :
    (∃ i, swapAt test pre i xs = some ys) ↔ Edge test pre xs ys := by
  constructor
  · rintro ⟨i,ok⟩; exact swapAt_sound test pre i xs ys ok
  · intro step
    induction step with
    | here pre a b tail yes => exact ⟨0,by simp [swapAt,yes]⟩
    | next pre a _ ih =>
      obtain ⟨i,yes⟩ := ih
      exact ⟨i+1,by simp [swapAt,yes]⟩

def certificate (test : Oracle I) (xs : List I) : List Nat → Option (List I)
  | [] => some xs
  | i::steps => (swapAt test [] i xs).bind (fun ys => certificate test ys steps)

theorem certificate_append (test : Oracle I) (xs : List I) (first rest : List Nat) :
    certificate test xs (first++rest) =
      (certificate test xs first).bind (fun ys => certificate test ys rest) := by
  induction first generalizing xs with
  | nil => rfl
  | cons i steps ih =>
    cases yes : swapAt test [] i xs <;> simp [certificate,yes,ih]

theorem certificate_exact (test : Oracle I) (xs ys : List I) :
    (∃ steps, certificate test xs steps = some ys) ↔ Reach test xs ys := by
  constructor
  · rintro ⟨steps,ok⟩
    induction steps generalizing xs with
    | nil => cases ok; exact .refl
    | cons i steps ih =>
      cases yes : swapAt test [] i xs with
      | none => simp [certificate,yes] at ok
      | some mid =>
        exact .head (swapAt_sound test [] i _ _ yes) (ih _ (by simpa [certificate,yes] using ok))
  · intro path
    induction path with
    | refl => exact ⟨[],rfl⟩
    | tail _ edge ih =>
      obtain ⟨steps,pre⟩ := ih
      obtain ⟨i,yes⟩ := (swapAt_exact ..).mpr edge
      exact ⟨steps++[i],by simp [certificate_append,pre,certificate,yes]⟩

/-- No first edge means that even an arbitrarily long certificate cannot
reach a different word. Equality of final observations does not add edges. -/
theorem isolated (test : Oracle I) (xs : List I) (no : neighbors test [] xs = []) {ys : List I}
    (path : Reach test xs ys) : ys = xs := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    subst_vars
    have mem := (neighbors_exact ..).mpr step
    rw [no] at mem
    cases mem

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PrefixExchange

