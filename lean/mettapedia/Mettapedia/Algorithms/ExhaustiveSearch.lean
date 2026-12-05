module

public import Mathlib.Data.List.Basic

/-!
# Executable covers of finite relations

A returned list enumerates the relation exactly by membership. Its order and
repeated entries are retained by the combinators. Failure to check a branch
is separate from a successfully checked branch with no answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.ExhaustiveSearch

structure Cover {A : Type*} (P : A → Prop) where
  values : List A
  exact : ∀ a, a ∈ values ↔ P a

namespace Cover

def transport {A : Type*} {P Q : A → Prop} (seen : Cover P) (law : ∀ a, P a ↔ Q a) : Cover Q :=
  ⟨seen.values, fun a => (seen.exact a).trans (law a)⟩

def singleton {A : Type*} {P : A → Prop} (value : A) (sound : P value)
    (unique : ∀ a, P a → a = value) : Cover P :=
  ⟨[value], fun a => List.mem_singleton.trans ⟨fun h => h.symm ▸ sound, unique a⟩⟩

def map {A B : Type*} {P : A → Prop} (seen : Cover P) (f : A → B) :
    Cover (fun b => ∃ a, P a ∧ f a = b) :=
  ⟨seen.values.map f, fun b => by simp only [List.mem_map, seen.exact]⟩

def collect {A B : Type*} {Q : A → B → Prop}
    (next : ∀ a, Option (Cover (Q a))) : (inputs : List A) →
      Option (Cover (fun b => ∃ a ∈ inputs, Q a b))
  | [] => some ⟨[], fun _ => by simp⟩
  | head :: tail =>
    match next head with
    | none => none
    | some here =>
      match collect next tail with
      | none => none
      | some rest => some ⟨here.values ++ rest.values, fun b => by
        rw [List.mem_append, here.exact, rest.exact]
        constructor
        · rintro (first | ⟨a, used, other⟩)
          · exact ⟨head, List.mem_cons_self, first⟩
          · exact ⟨a, List.mem_cons_of_mem _ used, other⟩
        · rintro ⟨a, used, yes⟩
          rcases List.mem_cons.mp used with rfl | after
          · exact Or.inl yes
          · exact Or.inr ⟨a, after, yes⟩⟩

/-- Each candidate occurrence gets its own continuation. Once a needed
branch declines, the whole result declines: the other successful branches
cannot serve as a complete list. -/
def bindChecked {A B : Type*} {P : A → Prop} {Q : A → B → Prop}
    (seen : Cover P) (next : ∀ a, Option (Cover (Q a))) :
    Option (Cover (fun b => ∃ a, P a ∧ Q a b)) :=
  (collect next seen.values).map (fun out => out.transport (fun _ => by simp only [seen.exact]))

/-- As above, supplying the certification of the chosen input when the
next computation needs it to build its own certificate. -/
def bindKnown {A B : Type*} {P : A → Prop} {Q : A → B → Prop}
    (seen : Cover P) (next : ∀ a, P a → Option (Cover (Q a))) :
    Option (Cover (fun b => ∃ a, P a ∧ Q a b)) :=
  (collect (fun item : {a // a ∈ seen.values} => next item.val
    ((seen.exact item.val).mp item.property)) seen.values.attach).map (fun out =>
      out.transport (fun _ => by
        constructor
        · rintro ⟨⟨a, present⟩, _, branch⟩
          exact ⟨a, (seen.exact a).mp present, branch⟩
        · rintro ⟨a, proof, branch⟩
          exact ⟨⟨a, (seen.exact a).mpr proof⟩, List.mem_attach _ _, branch⟩))

theorem collect_ready {A B : Type*} {Q : A → B → Prop}
    (next : ∀ a, Option (Cover (Q a))) (inputs : List A) :
    (collect next inputs).isSome = true ↔ ∀ a ∈ inputs, (next a).isSome = true := by
  induction inputs with
  | nil => simp [collect]
  | cons a as ih =>
    cases current : next a with
    | none =>
      simp only [collect, current, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro all
      have bad := all a List.mem_cons_self
      simp [current] at bad
    | some here =>
      have rest : (collect next (a :: as)).isSome = (collect next as).isSome := by
        cases tail : collect next as <;> simp only [collect, current, tail] <;> rfl
      rw [rest, ih]
      constructor
      · intro tail b used
        rcases List.mem_cons.mp used with rfl | later
        · simp [current]
        · exact tail _ later
      · exact fun all b used => all b (List.mem_cons_of_mem _ used)

theorem bindChecked_ready {A B : Type*} {P : A → Prop} {Q : A → B → Prop}
    (seen : Cover P) (next : ∀ a, Option (Cover (Q a))) :
    (seen.bindChecked next).isSome = true ↔ ∀ a, P a → (next a).isSome = true := by
  change (Option.map _ (collect next seen.values)).isSome = true ↔ _
  rw [Option.isSome_map, collect_ready]
  simp only [seen.exact]

end Cover

end Mettapedia.Algorithms.ExhaustiveSearch
