module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PartsOfLanguages

/-!
# A language with any other goals beside it

`PartsOfLanguages` says what holds if the goals of a small language are among those of a larger one.
This module makes the larger one. Take a small language, which may be another one at every moment, and
any goals of another kind beside it. The new goals may show something, leave goals of both kinds,
catch errors, commit to scopes and ask whether anything waits. What the goals of the small language do
may depend on everything that has been shown, so the new goals can change it.

**A goal that the small language does not know** raises an error there. In the larger language something
else may be done in its place (`OtherGoals.stands`). So the texts of the small language may contain any
goals: a clause may write, or add another clause, by a call of a procedure that the small language does
not have. An error that is to be an error raises the same error there.

## What is proved

* `OtherGoals.part`: the small language is a part of the larger one, by construction.
* `OtherGoals.natural`: scopes are only names to the larger language, if they are to both parts.
* `OtherGoals.related`, `OtherGoals.questions_related`: a relation that each kind of goals keeps by
  itself, all of them keep together. So whoever adds goals has to look at the new ones only.
* `OtherGoals.Nests.language`, `OtherGoals.Nests.questions`: if each kind keeps scopes nested, all of
  them do. Then the search may be run on a stack.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-- A relation of moves is kept if both are read in the same way. -/
theorem Move.Related.map {B B' : Type → Type} [Scoped B] [Scoped B'] {α α' ε S : Type}
    (r : Reading B B') (f : α → α') {A : α → α → Prop} {A' : α' → α' → Prop}
    {R : ∀ S : Type, B S → B S → Prop} {R' : ∀ S : Type, B' S → B' S → Prop}
    (answers : ∀ {a a'}, A a a' → A' (f a) (f a'))
    (branches : ∀ {S : Type} {b b' : B S}, R S b b' → R' S (r.read b) (r.read b'))
    {m m' : Move B α ε S} (same : m.Related A R m') :
    (m.map r f).Related A' R' (m'.map r f) := by
  cases same with
  | answer same => exact .answer (answers same)
  | next same => exact .next (branches same)
  | commit same => exact .commit (branches same)
  | fork first second => exact .fork (branches first) (branches second)
  | raise => exact .raise
  | split same =>
      refine .split (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (same.imp fun x x' same => ?_)))
      cases same with
      | inl same => exact .inl (answers same)
      | inr same => exact .inr (branches same)

/-- A move that keeps scopes nested does so read in another form. -/
theorem Move.Keeps.map {B B' : Type → Type} [Scoped B] [Scoped B'] {α α' ε : Type}
    (r : Reading B B') (f : α → α') {nested : ℕ → B Height → Prop} {nested' : ℕ → B' Height → Prop}
    (branches : ∀ {j : ℕ} {b : B Height}, nested j b → nested' j (r.read b))
    {m : Move B α ε Height} {j : ℕ} (keeps : m.Keeps nested j) : (m.map r f).Keeps nested' j := by
  cases m with
  | answer a => trivial
  | raise e => trivial
  | next b => exact branches keeps
  | commit s b => exact branches keeps
  | fork b b' =>
      have first := branches keeps.1
      rw [← r.rename_read] at first
      exact ⟨first, branches keeps.2⟩
  | split xs =>
      intro b member later
      obtain ⟨x, inside, shape⟩ := List.mem_map.mp member
      cases x with
      | inl a => cases shape
      | inr b₀ =>
          obtain rfl := Sum.inr.inj shape
          have here := branches (keeps b₀ inside later)
          rwa [← r.rename_read] at here

/-- **Goals of any other kind** beside those of a language: what they do, after what has been shown;
which errors they catch; and what they ask. They may leave goals of both kinds. `stands` says what is
done with a goal of the language for which the language raises an error. Scopes are only names to all of
this. -/
structure OtherGoals (G₀ O : Type → Type) [Scoped G₀] [Scoped O] (σ ω ε : Type) where
  act : List ω → ∀ S : Type, O S → σ → Move (Agenda (EitherForm G₀ O) σ) ω ε S
  stands : List ω → ∀ S : Type, G₀ S → ε → σ → Move (Agenda (EitherForm G₀ O) σ) ω ε S
  catches : ∀ S : Type, ε → O S → Option (S × Agenda (EitherForm G₀ O) σ S)
  ask : ∀ S : Type, O S → Option (S × List (EitherForm G₀ O S) × List (EitherForm G₀ O S))
  act_rename : ∀ (found : List ω) {S T : Type} (g : S → T) (a : O S) (τ : σ),
    act found T (rename g a) τ = (act found S a τ).rename g
  stands_rename : ∀ (found : List ω) {S T : Type} (g : S → T) (a : G₀ S) (e : ε) (τ : σ),
    stands found T (rename g a) e τ = (stands found S a e τ).rename g
  catches_rename : ∀ {S T : Type} (g : S → T) (e : ε) (a : O S),
    catches T e (rename g a) = (catches S e a).map (Prod.map g (rename g))
  ask_rename : ∀ {S T : Type} (g : S → T) (a : O S), ask T (rename g a) =
    (ask S a).map fun q => (g q.1, q.2.1.map (rename g), q.2.2.map (rename g))

namespace OtherGoals

variable {G₀ O : Type → Type} [Scoped G₀] [Scoped O] {σ ω₀ ω ε : Type}
  (others : OtherGoals G₀ O σ ω ε) (parts : List ω → GoalLanguage G₀ σ ω₀ ε) (f : ω₀ → ω)
  (answer : σ → ω)

/-- What a goal of the first kind does in the larger language, if `m` is its move in the small one. -/
def first (found : List ω) {S : Type} (a : G₀ S) (τ : σ) :
    Move (Agenda G₀ σ) ω₀ ε S → Move (Agenda (EitherForm G₀ O) σ) ω ε S
  | .raise e => others.stands found S a e τ
  | m => m.map (firstForm.agenda σ) f

variable {f} in
theorem first_of_calm {found : List ω} {S : Type} {a : G₀ S} {τ : σ}
    {m : Move (Agenda G₀ σ) ω₀ ε S} (calm : ∀ e, m ≠ .raise e) :
    others.first f found a τ m = m.map (firstForm.agenda σ) f := by
  cases m with
  | raise e => exact absurd rfl (calm e)
  | _ => rfl

/-- **Goals of both kinds together.** After `found` has been shown, the goals of the first kind do what
they do in `parts found`, or what the others do in their place where that is an error. `f` reads what
these show, and `answer` a store in which no goal is left. -/
def language : GoalLanguage (EitherForm G₀ O) σ ω ε where
  answer := answer
  act found S a τ :=
    match a with
    | .inl a => others.first f found a τ ((parts found).act [] S a τ)
    | .inr a => others.act found S a τ
  catches S e a :=
    match a with
    | .inl _ => none
    | .inr a => others.catches S e a

/-- What goals of both kinds ask: those of the first kind ask nothing. -/
def questions : GoalQuestions (EitherForm G₀ O) where
  ask S a :=
    match a with
    | .inl _ => none
    | .inr a => others.ask S a
  natural g a := by
    rcases a with a | a
    · rfl
    · exact others.ask_rename g a

variable {parts f answer}

/-- **The goals of the first kind are a part**, by construction. They must not catch errors. -/
theorem part (still : ∀ (found : List ω) (S : Type) (e : ε) (a : G₀ S),
      (parts found).catches S e a = none) (found : List ω) :
    (parts found).Part (others.language parts f answer) others.questions firstForm f found where
  act _ _ _ calm := others.first_of_calm calm
  catches _ _ _ := rfl
  still := still found
  silent _ _ := rfl

/-- Scopes are only names to all of them. -/
theorem natural (natural : ∀ found, (parts found).Natural) :
    (others.language parts f answer).Natural where
  act found S T g a τ := by
    rcases a with a | a
    · change others.first f found (rename g a) τ ((parts found).act [] T (rename g a) τ) =
        (others.first f found a τ ((parts found).act [] S a τ)).rename g
      rw [(natural found).act]
      cases (parts found).act [] S a τ with
      | raise e => exact others.stands_rename found g a e τ
      | answer o => exact Move.map_rename (firstForm.agenda σ) f g (.answer o)
      | next b => exact Move.map_rename (firstForm.agenda σ) f g (.next b)
      | split xs => exact Move.map_rename (firstForm.agenda σ) f g (.split xs)
      | fork b b' => exact Move.map_rename (firstForm.agenda σ) f g (.fork b b')
      | commit s b => exact Move.map_rename (firstForm.agenda σ) f g (.commit s b)
    · exact others.act_rename found g a τ
  catches g e a := by
    rcases a with a | a
    · rfl
    · exact others.catches_rename g e a

section Related

variable {I : Type*} [Preorder I] {A₀ : ω₀ → ω₀ → Prop} {A : ω → ω → Prop}
  {Stores : I → σ → σ → Prop} {Goals₀ : I → ∀ S : Type, G₀ S → G₀ S → Prop}
  {Goals₁ : I → ∀ S : Type, O S → O S → Prop}

variable (Goals₀ Goals₁) in
/-- Two goals are related if they are of the same kind, and related there. -/
def BothKinds (i : I) (S : Type) : EitherForm G₀ O S → EitherForm G₀ O S → Prop
  | .inl a, .inl a' => Goals₀ i S a a'
  | .inr a, .inr a' => Goals₁ i S a a'
  | _, _ => False

/-- **A relation that each kind of goals keeps by itself, all of them keep together.** -/
theorem related
    (renamed₀ : ∀ {i : I} {S T : Type} (g : S → T) {a a' : G₀ S}, Goals₀ i S a a' →
      Goals₀ i T (rename g a) (rename g a'))
    (renamed₁ : ∀ {i : I} {S T : Type} (g : S → T) {a a' : O S}, Goals₁ i S a a' →
      Goals₁ i T (rename g a) (rename g a'))
    (later₀ : ∀ {i j : I}, i ≤ j → ∀ {S : Type} {a a' : G₀ S}, Goals₀ i S a a' → Goals₀ j S a a')
    (later₁ : ∀ {i j : I}, i ≤ j → ∀ {S : Type} {a a' : O S}, Goals₁ i S a a' → Goals₁ j S a a')
    (answers : ∀ {i : I} {τ τ' : σ}, Stores i τ τ' → A (answer τ) (answer τ'))
    (shows : ∀ {o o' : ω₀}, A₀ o o' → A (f o) (f o'))
    (act₀ : ∀ {found found' : List ω} {i : I} {S : Type} {a a' : G₀ S} {τ τ' : σ},
      List.Forall₂ A found found' → Stores i τ τ' → Goals₀ i S a a' →
        ((parts found).act [] S a τ).Related A₀ (Agenda.RelatedFrom Stores Goals₀ i)
          ((parts found').act [] S a' τ'))
    (stands₀ : ∀ {found found' : List ω} {i : I} {S : Type} {a a' : G₀ S} {τ τ' : σ} (e : ε),
      List.Forall₂ A found found' → Stores i τ τ' → Goals₀ i S a a' →
        (others.stands found S a e τ).Related A
          (Agenda.RelatedFrom Stores (BothKinds Goals₀ Goals₁) i) (others.stands found' S a' e τ'))
    (act₁ : ∀ {found found' : List ω} {i : I} {S : Type} {a a' : O S} {τ τ' : σ},
      List.Forall₂ A found found' → Stores i τ τ' → Goals₁ i S a a' →
        (others.act found S a τ).Related A
          (Agenda.RelatedFrom Stores (BothKinds Goals₀ Goals₁) i) (others.act found' S a' τ'))
    (catches₁ : ∀ {i : I} {S : Type} {a a' : O S} (e : ε), Goals₁ i S a a' →
      Option.Rel (fun r r' => r.1 = r'.1 ∧
          Agenda.RelatedFrom Stores (BothKinds Goals₀ Goals₁) i S r.2 r'.2)
        (others.catches S e a) (others.catches S e a')) :
    (others.language parts f answer).Related A Stores (BothKinds Goals₀ Goals₁)
      (others.language parts f answer) where
  renamed := by
    rintro i S T g (a | a) (a' | a') same
    · exact renamed₀ g same
    · exact same.elim
    · exact same.elim
    · exact renamed₁ g same
  later := by
    rintro i j more S (a | a) (a' | a') same
    · exact later₀ more same
    · exact same.elim
    · exact same.elim
    · exact later₁ more same
  answer := answers
  act := by
    rintro found found' i S (a | a) (a' | a') τ τ' before stores same
    · have moves := act₀ before stores same
      have read : ∀ {m m' : Move (Agenda G₀ σ) ω₀ ε S}, m.Related A₀
          (Agenda.RelatedFrom Stores Goals₀ i) m' →
            (m.map (firstForm.agenda σ) f).Related A
              (Agenda.RelatedFrom Stores (BothKinds Goals₀ Goals₁) i)
                (m'.map (firstForm.agenda σ) f) := fun moves => by
        refine moves.map (firstForm.agenda σ) f shows ?_
        rintro T b b' ⟨j, more, stores, goals⟩
        exact ⟨j, more, stores, List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
          (goals.imp fun _ _ same => same))⟩
      change (others.first f found a τ ((parts found).act [] S a τ)).Related A _
        (others.first f found' a' τ' ((parts found').act [] S a' τ'))
      generalize (parts found).act [] S a τ = m at moves
      generalize (parts found').act [] S a' τ' = m' at moves
      cases moves with
      | @raise e => exact stands₀ e before stores same
      | answer here => exact read (.answer here)
      | next here => exact read (.next here)
      | split here => exact read (.split here)
      | fork here there => exact read (.fork here there)
      | commit here => exact read (.commit here)
    · exact same.elim
    · exact same.elim
    · exact act₁ before stores same
  catches := by
    rintro i S (a | a) (a' | a') e same
    · exact .none
    · exact same.elim
    · exact same.elim
    · exact catches₁ e same

omit [Preorder I] in
/-- And they ask related questions, if the goals of the second kind do. -/
theorem questions_related
    (ask₁ : ∀ {i : I} {τ τ' : σ} {a a' : O Cover}, Stores i τ τ' → Goals₁ i Cover a a' →
      Option.Rel (fun q q' => q.1 = q'.1 ∧
          List.Forall₂ (BothKinds Goals₀ Goals₁ i Cover) q.2.1 q'.2.1 ∧
            List.Forall₂ (BothKinds Goals₀ Goals₁ i Cover) q.2.2 q'.2.2)
        (others.ask Cover a) (others.ask Cover a')) :
    others.questions.Related Stores (BothKinds Goals₀ Goals₁) := by
  intro i τ τ' a a' stores same
  rcases a with a | a <;> rcases a' with a' | a'
  · exact .none
  · exact same.elim
  · exact same.elim
  · exact ask₁ stores same

end Related

/-! ### Scopes stay nested -/

section Nesting

variable {uses₀ : ∀ S : Type, G₀ S → List (Use S)} {uses₁ : ∀ S : Type, O S → List (Use S)}

variable (uses₀ uses₁) in
/-- What goals of both kinds may still commit to. -/
def usesOfBoth (S : Type) : EitherForm G₀ O S → List (Use S)
  | .inl a => uses₀ S a
  | .inr a => uses₁ S a

variable (uses₀ uses₁) in
/-- **The goals of the second kind keep scopes nested**, when they stand beside goals that do. `uses₁`
says what they may still commit to, in the order in which they come to it (`GoalLanguage.Nests`). -/
structure Nests : Prop where
  renamed : ∀ {S T : Type} (g : S → T) (a : O S),
    uses₁ T (rename g a) = (uses₁ S a).map (Use.map g)
  mentions : ∀ {S : Type} {a : O S} {s : S}, Mentions a s →
    .cut s ∈ uses₁ S a ∨ .arrow s ∈ uses₁ S a
  act : ∀ (found : List ω) (τ : σ) {j : ℕ} {a : O Height} {rest : List (Use Height)},
    Nested j (uses₁ Height a ++ rest) → (others.act found Height a τ).Keeps
      (fun j b => Nested j (b.goals.flatMap (usesOfBoth uses₀ uses₁ Height) ++ rest)) j
  stands : ∀ (found : List ω) (e : ε) (τ : σ) {j : ℕ} {a : G₀ Height} {rest : List (Use Height)},
    Nested j (uses₀ Height a ++ rest) → (others.stands found Height a e τ).Keeps
      (fun j b => Nested j (b.goals.flatMap (usesOfBoth uses₀ uses₁ Height) ++ rest)) j
  catches : ∀ {e : ε} {j : ℕ} {a : O Height} {s : Height} {b : Agenda (EitherForm G₀ O) σ Height}
    {rest : List (Use Height)}, others.catches Height e a = some (s, b) →
      Nested j (uses₁ Height a ++ rest) →
        Nested (heights.kept j s) (b.goals.flatMap (usesOfBoth uses₀ uses₁ Height) ++ rest)
  ask : ∀ {j : ℕ} {a : O Height} {s : Height} {yes no : List (EitherForm G₀ O Height)}
    {rest : List (Use Height)}, others.ask Height a = some (s, yes, no) →
      Nested j (uses₁ Height a ++ rest) →
        Nested j (yes.flatMap (usesOfBoth uses₀ uses₁ Height) ++ rest) ∧
          Nested j (no.flatMap (usesOfBoth uses₀ uses₁ Height) ++ rest)

/-- What goals of the first kind may commit to is the same with the others beside them. -/
theorem uses_first {S : Type} (goals : List (G₀ S)) :
    (goals.map (firstForm (B₂ := O)).read).flatMap (usesOfBoth uses₀ uses₁ S) =
      goals.flatMap (uses₀ S) := by
  induction goals with
  | nil => rfl
  | cons a goals ih => exact congrArg (uses₀ S a ++ ·) ih

variable {others}

/-- **If each kind of goals keeps scopes nested, all of them together do.** -/
theorem Nests.language (nests : others.Nests uses₀ uses₁)
    (first : ∀ found, (parts found).Nests uses₀) :
    (others.language parts f answer).Nests (usesOfBoth uses₀ uses₁) where
  renamed := by
    rintro S T g (a | a)
    · exact (first []).renamed g a
    · exact nests.renamed g a
  mentions := by
    rintro S (a | a) s mentioned
    · exact (first []).mentions mentioned
    · exact nests.mentions mentioned
  act := by
    rintro found τ j (a | a) rest nested
    · have keeps := (first found).act [] τ nested
      have read : ∀ {m : Move (Agenda G₀ σ) ω₀ ε Height},
          m.Keeps (fun j b => Nested j (b.goals.flatMap (uses₀ Height) ++ rest)) j →
            (m.map (firstForm.agenda σ) f).Keeps
              (fun j b => Nested j (b.goals.flatMap (usesOfBoth uses₀ uses₁ Height) ++ rest)) j :=
        fun keeps => keeps.map (firstForm.agenda σ) f fun {j b} here => by
          change Nested j ((b.goals.map (firstForm (B₂ := O)).read).flatMap
            (usesOfBoth uses₀ uses₁ Height) ++ rest)
          rw [uses_first]
          exact here
      change (others.first f found a τ ((parts found).act [] Height a τ)).Keeps _ j
      generalize (parts found).act [] Height a τ = m at keeps
      cases m with
      | raise e => exact nests.stands found e τ nested
      | answer o => exact read keeps
      | next b => exact read keeps
      | split xs => exact read keeps
      | fork b b' => exact read keeps
      | commit s b => exact read keeps
    · exact nests.act found τ nested
  catches := by
    rintro e j (a | a) s b rest caught nested
    · cases caught
    · exact nests.catches caught nested

theorem Nests.questions (nests : others.Nests uses₀ uses₁) :
    others.questions.Nests (usesOfBoth uses₀ uses₁) := by
  rintro j (a | a) s yes no rest asked nested
  · cases asked
  · exact nests.ask asked nested

end Nesting

end OtherGoals

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms OtherGoals.part
#print axioms OtherGoals.natural
#print axioms OtherGoals.related
#print axioms OtherGoals.questions_related
#print axioms OtherGoals.Nests.language
#print axioms OtherGoals.Nests.questions

end Axioms
