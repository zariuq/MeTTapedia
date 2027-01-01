module

public import Mettapedia.Machines.ReadOnlyAlternatives
public import Mathlib.Order.FixedPoints

/-!
# Equations that ask for the call that they are answering

The equations of a recursive function may ask for the very call that they are answering. What they do is a tree
(`Tree`): it has no answer, it gives one, it is two trees one after the other, or it asks for an answer of the call and
goes on with a tree for each of them. A path through the tree reads finitely many answers, one after the other, and
what comes next may depend on what has been read. The trees of several equations are one tree, their alternatives in
order (`Layer.choose`). These are the layers of `Machines.ReadOnlyAlternatives` with one question.

* `operator`: what the equations give if the call itself is answered by a set `S`. More answers in `S` give more.
* **`answers`**: the least set that the equations do not leave.
* `given`: the same with a list in the place of `S`. It gives a list, in the order of the tree and with all
  repetitions.
* `Direct`: trees that do not ask. What they give is always the same.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Tables

open ReadOnlyAlternatives (Layer)

universe u

variable {A : Type u}

/-- **What the equations do for a call**, if all their questions are for the answers of this call. -/
abbrev Tree (A : Type u) := Layer Unit A

/-- The tree gives `a` if its questions are answered from `S`. -/
abbrev Tree.Gives (S : Set A) (t : Tree A) (a : A) : Prop := Layer.Yields (fun _ b => b ∈ S) t a

/-! ## The answers -/

/-- **What the equations give if the call itself is answered by `S`.** More answers give more answers. -/
def operator (t : Tree A) : Set A →o Set A where
  toFun S := {a | t.Gives S a}
  monotone' _ _ less _ gives := Layer.monotone (fun _ _ inside => less inside) t gives

theorem mem_operator {t : Tree A} {S : Set A} {a : A} : a ∈ operator t S ↔ t.Gives S a := Iff.rfl

/-- **The answers of the call**: the least set that the equations do not leave. -/
def answers (t : Tree A) : Set A := OrderHom.lfp (operator t)

/-- An answer is what the equations give for answers. -/
theorem mem_answers {t : Tree A} {a : A} : a ∈ answers t ↔ t.Gives (answers t) a := by
  have fixed : operator t (answers t) = answers t := OrderHom.map_lfp (operator t)
  exact ⟨fun inside => by rw [← fixed] at inside; exact inside, fun gives => by rw [← fixed]; exact gives⟩

/-- The answers are in every set that the equations do not leave. -/
theorem answers_subset {t : Tree A} {S : Set A} (closed : ∀ a, t.Gives S a → a ∈ S) : answers t ⊆ S :=
  OrderHom.lfp_le (operator t) closed

/-- The tree gives only answers in `S` as long as it is answered from `S`. -/
def Within (S : Set A) : Tree A → Prop
  | .reject => True
  | .give a => a ∈ S
  | .either t u => Within S t ∧ Within S u
  | .ask _ next => ∀ a ∈ S, Within S (next a)

theorem within_iff {S : Set A} {t : Tree A} : Within S t ↔ ∀ a, t.Gives S a → a ∈ S := by
  induction t with
  | reject => exact ⟨fun _ _ gives => gives.elim, fun _ => trivial⟩
  | give b => exact ⟨fun inside _ gives => gives ▸ inside, fun all => all b rfl⟩
  | either t u iht ihu =>
      refine (and_congr iht ihu).trans ⟨fun ⟨first, second⟩ a gives => gives.elim (first a) (second a),
        fun all => ⟨fun a gives => all a (.inl gives), fun a gives => all a (.inr gives)⟩⟩
  | ask _ next ih =>
      exact ⟨fun inside a ⟨b, known, gives⟩ => (ih b).mp (inside b known) a gives,
        fun all b known => (ih b).mpr fun a gives => all a ⟨b, known, gives⟩⟩

theorem within_answers (t : Tree A) : Within (answers t) t :=
  within_iff.mpr fun _ gives => mem_answers.mpr gives

/-! ## Answers in order -/

/-- **What the tree gives, in order**, if each of its questions is answered from the list `table`, from the first to
the last. Repetitions are kept. -/
def given (table : List A) (t : Tree A) : List A := (ReadOnlyQuery.run (fun _ => table) t.lower).answer

@[simp] theorem given_reject (table : List A) : given table .reject = [] := rfl

@[simp] theorem given_give (table : List A) (a : A) : given table (.give a) = [a] := rfl

@[simp] theorem given_either (table : List A) (t u : Tree A) :
    given table (.either t u) = given table t ++ given table u := by
  simp [given, Layer.lower, ReadOnlyQuery.run_bind, ReadOnlyQuery.run_map]

@[simp] theorem given_ask (table : List A) (question : Unit) (next : A → Tree A) :
    given table (.ask question next) = table.flatMap fun a => given table (next a) :=
  ReadOnlyQuery.run_flatTraverse _ table _

theorem mem_given {table : List A} {t : Tree A} {a : A} : a ∈ given table t ↔ t.Gives {b | b ∈ table} a :=
  Layer.mem_lower (fun _ => table) t a

/-! ## Trees that do not ask -/

/-- The tree does not ask. -/
def Direct : Tree A → Prop
  | .reject | .give _ => True
  | .either t u => Direct t ∧ Direct u
  | .ask _ _ => False

/-- What it gives does not depend on the table. -/
theorem Direct.given_eq {t : Tree A} (direct : Direct t) (table : List A) : given table t = given [] t := by
  induction t with
  | reject | give => rfl
  | either t u iht ihu => rw [given_either, given_either, iht direct.1, ihu direct.2]
  | ask => exact direct.elim

end Mettapedia.Machines.Tables
