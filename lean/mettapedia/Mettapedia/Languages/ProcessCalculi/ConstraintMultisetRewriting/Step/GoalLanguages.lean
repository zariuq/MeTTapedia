module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchCommitment

/-!
# Languages of goals

Prolog, and every other evaluator that keeps a list of what is still to be done, goes on like this:
the first goal makes its move, and the others come after whatever it leaves. This module says it
once, for any goals and any stores. A language is given by what one goal does when it stands alone
(`GoalLanguage.act`). The search over lists of goals follows from that (`GoalLanguage.rules`), and
so do the two things that every way to run it needs: that scopes are only names, and that they stay
nested.

Two things that seem to need more fit in as they are:

* **Errors that are caught.** A goal that waits may catch an error (`GoalLanguage.catches`). To
  catch it is to commit to a scope and to go on with other goals. So a goal that guards another
  leaves a mark after it in the list. An error of the guarded goal finds the mark, and when the
  guarded goal is done the mark is only passed.
* **Effects that last.** What a goal does may depend on all that has been shown so far. This is more
  than the answers: a goal may show something and go on. A goal that changes the program, prints, or
  sets a variable that no alternative sets back, shows that it does so, and the goals that come
  later, also those of other branches, see what has been shown.

## What is proved

* `GoalLanguage.rules_append`: what a branch does next does not depend on the goals after its first,
  and these take over where the others end.
* `GoalLanguage.rules_natural`: if the goals use the names of scopes only as names, the search does.
* `GoalLanguage.Nests.rules_nesting`: if each goal, whatever comes after it, keeps scopes nested
  (`Nested`), the search does, so that it can run on a stack where scopes are heights.

## What is not covered

What a goal does is a function (`act`). A goal that runs others, and may never be done with them, is
in the language only if it leaves them as goals.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Lists of states under other names -/

section Lists

variable {B : Type → Type} [Scoped B] {S T U : Type}

theorem map_rename_rename (g : T → U) (f : S → T) (l : List (B S)) :
    (l.map (rename f)).map (rename g) = l.map (rename (g ∘ f)) := by
  rw [List.map_map]
  exact List.map_congr_left fun s _ => Scoped.rename_rename g f s

theorem map_some_rename (f : S → T) (l : List (B S)) :
    (l.map (rename f)).map (rename some) = (l.map (rename some)).map (rename (Option.map f)) := by
  rw [map_rename_rename, map_rename_rename]
  rfl

theorem map_outer_rename (f : S → T) (l : List (B S)) :
    (l.map (rename f)).map (rename Inside.outer) =
      (l.map (rename Inside.outer)).map (rename (Inside.map f)) := by
  rw [map_rename_rename, map_rename_rename]
  rfl

/-- What a split names `some s` is what its parent named `s`. -/
theorem inSplit_some (j : ℕ) (l : List (B Height)) :
    (l.map (rename some)).map (rename (heights.inSplit j)) = l := by
  rw [map_rename_rename]
  exact map_rename_id l

theorem inFork_outer (j : ℕ) (l : List (B Height)) :
    (l.map (rename Inside.outer)).map (rename (heights.inFork j)) = l := by
  rw [map_rename_rename]
  exact map_rename_id l

end Lists

/-! ## Scopes that are nested -/

/-- What a branch may still commit to. A cut may be done any number of times, or never; the arrow
after a condition is passed once. -/
inductive Use (T : Type) : Type where
  | cut (scope : T)
  | arrow (scope : T)

/-- The same uses under other names. -/
def Use.map {S T : Type} (f : S → T) : Use S → Use T
  | .cut s => .cut (f s)
  | .arrow s => .arrow (f s)

/-- **Nested uses.** With `j` places in the stack below a branch, each part of the stack that the
branch may commit to is there, and is still there after what the branch may commit to before it.
What a cut commits to reaches to the top. -/
def Nested : ℕ → List (Use Height) → Prop
  | _, [] => True
  | j, .cut s :: uses => ∃ x ≤ j, s = .upFrom x ∧ Nested x uses
  | j, .arrow s :: uses => s.Below j ∧ Nested (heights.kept j s) uses

theorem Nested.mono {j j' : ℕ} (le : j ≤ j') {uses : List (Use Height)} (nested : Nested j uses) :
    Nested j' uses := by
  induction uses generalizing j j' with
  | nil => exact nested
  | cons use uses ih =>
      cases use with
      | cut s =>
          obtain ⟨x, inside, rfl, later⟩ := nested
          exact ⟨x, inside.trans le, rfl, later⟩
      | arrow s => exact ⟨nested.1.mono le, ih (kept_mono le nested.1) nested.2⟩

/-- A cut that is not done leaves more in the stack. -/
theorem Nested.tail {j : ℕ} {s : Height} {uses : List (Use Height)}
    (nested : Nested j (.cut s :: uses)) : Nested j uses := by
  obtain ⟨x, inside, rfl, later⟩ := nested
  exact later.mono inside

/-- A cut that is done can be done again. -/
theorem Nested.again {j : ℕ} {s : Height} {uses : List (Use Height)}
    (nested : Nested j (.cut s :: uses)) : Nested j (.cut s :: .cut s :: uses) := by
  obtain ⟨x, inside, rfl, later⟩ := nested
  exact ⟨x, inside, rfl, x, le_rfl, rfl, later⟩

theorem Nested.after_cut {j : ℕ} {s : Height} {uses : List (Use Height)}
    (nested : Nested j (.cut s :: uses)) : Nested (heights.kept j s) (.cut s :: uses) := by
  obtain ⟨x, inside, rfl, later⟩ := nested
  exact ⟨x, by simp only [heights]; omega, rfl, later⟩

theorem Nested.below {j : ℕ} {uses : List (Use Height)} (nested : Nested j uses) {s : Height}
    (used : .cut s ∈ uses ∨ .arrow s ∈ uses) : s.Below j := by
  induction uses generalizing j with
  | nil => simp at used
  | cons use uses ih =>
      cases use with
      | cut s' =>
          obtain ⟨x, inside, rfl, later⟩ := nested
          rcases used with used | used
          · rcases List.mem_cons.mp used with same | used
            · cases same
              exact inside
            · exact (ih later (.inl used)).mono inside
          · rcases List.mem_cons.mp used with same | used
            · cases same
            · exact (ih later (.inr used)).mono inside
      | arrow s' =>
          obtain ⟨here, later⟩ := nested
          rcases used with used | used
          · rcases List.mem_cons.mp used with same | used
            · cases same
            · exact (ih later (.inl used)).mono (kept_le j s')
          · rcases List.mem_cons.mp used with same | used
            · cases same
              exact here
            · exact (ih later (.inr used)).mono (kept_le j s')

/-- What comes later is nested as well when nothing before it is done. -/
theorem Nested.later {j : ℕ} {uses rest : List (Use Height)} (nested : Nested j (uses ++ rest)) :
    Nested j rest := by
  induction uses generalizing j with
  | nil => exact nested
  | cons use uses ih =>
      cases use with
      | cut s => exact ih nested.tail
      | arrow s => exact ih (nested.2.mono (kept_le j s))

/-- **Goals that know one scope only**, which reaches to the top, may commit to it as they like. -/
theorem Nested.inside {j : ℕ} {s : Height} {rest : List (Use Height)}
    (nested : Nested j (.cut s :: rest)) (uses : List (Use Unit)) :
    Nested j (uses.map (Use.map fun _ => s) ++ rest) := by
  induction uses generalizing j with
  | nil => exact nested.tail
  | cons use uses ih =>
      cases use with
      | cut _ =>
          obtain ⟨x, inside, rfl, later⟩ := nested
          exact ⟨x, inside, rfl, ih ⟨x, le_rfl, rfl, later⟩⟩
      | arrow _ =>
          have after := ih nested.after_cut
          obtain ⟨x, inside, rfl, -⟩ := nested
          exact ⟨inside, after⟩

/-! ## Branches that are lists of goals -/

/-- **A branch that is a list of goals**, the first goal first, with a store. -/
structure Agenda (G : Type → Type) (σ S : Type) : Type where
  goals : List (G S)
  store : σ

section Agendas

variable {G : Type → Type} [Scoped G] {σ ω ε S T : Type}

instance (G : Type → Type) [Scoped G] (σ : Type) : Scoped (Agenda G σ) where
  rename f b := ⟨b.goals.map (rename f), b.store⟩
  Mentions b s := ∃ a ∈ b.goals, Mentions a s
  rename_id b := by rw [map_rename_id]
  rename_rename g f b := by rw [map_rename_rename]
  mentions_rename := by
    rintro _ _ f b t ⟨a, member, mentioned⟩
    obtain ⟨a', inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨s, named, rfl⟩ := Scoped.mentions_rename mentioned
    exact ⟨s, ⟨a', inside, named⟩, rfl⟩
  restrict b P inside := by
    obtain ⟨goals, same⟩ := restrict_list b.goals fun a member s mentioned =>
      inside s ⟨a, member, mentioned⟩
    exact ⟨⟨goals, b.store⟩, by rw [same]⟩

theorem rename_agenda (f : S → T) (b : Agenda G σ S) :
    rename f b = ⟨b.goals.map (rename f), b.store⟩ := rfl

omit [Scoped G] in
/-- The branch, if the goals `K` come after it. -/
def Agenda.andThen (b : Agenda G σ S) (K : List (G S)) : Agenda G σ S := ⟨b.goals ++ K, b.store⟩

theorem Agenda.rename_andThen (f : S → T) (b : Agenda G σ S) (K : List (G S)) :
    rename f (b.andThen K) = (rename f b).andThen (K.map (rename f)) := by
  simp only [Agenda.andThen, rename_agenda, List.map_append]

omit [Scoped G] in
theorem Agenda.andThen_andThen (b : Agenda G σ S) (K K' : List (G S)) :
    (b.andThen K).andThen K' = b.andThen (K ++ K') := by
  simp only [Agenda.andThen, List.append_assoc]

omit [Scoped G] in
theorem Agenda.andThen_nil (b : Agenda G σ S) : b.andThen [] = b := by
  simp only [Agenda.andThen, List.append_nil]

end Agendas

/-! ## A language -/

/-- **A language of goals** `G`, with stores `σ`, errors `ε`, and `ω` for what the search shows.

* `answer`: what is shown of the store when no goal is left.
* `act found S a τ`: what the goal `a` does in the store `τ` when it stands alone, after `found` has
  been shown. A branch without goals is done with it.
* `catches S e a`: does the goal `a`, which waits, catch the error `e`? Then the branch commits to
  this scope and goes on with these goals in this store. -/
structure GoalLanguage (G : Type → Type) (σ ω ε : Type) where
  answer : σ → ω
  act : List ω → ∀ S : Type, G S → σ → Move (Agenda G σ) ω ε S
  catches : ∀ S : Type, ε → G S → Option (S × Agenda G σ S)

section Languages

variable {G : Type → Type} {σ ω ε S T : Type} (L : GoalLanguage G σ ω ε)

/-- The first of the goals that catches the error, and what goes on then: the goals after it stay. -/
def GoalLanguage.unwind (e : ε) : List (G S) → Option (S × Agenda G σ S)
  | [] => none
  | a :: K =>
      match L.catches S e a with
      | some (s, b) => some (s, b.andThen K)
      | none => GoalLanguage.unwind e K

theorem GoalLanguage.unwind_append (e : ε) (K K' : List (G S)) :
    L.unwind e (K ++ K') =
      (L.unwind e K).elim (L.unwind e K') fun r => some (r.1, r.2.andThen K') := by
  induction K with
  | nil => rfl
  | cons a K ih =>
      simp only [List.cons_append, GoalLanguage.unwind]
      cases L.catches S e a with
      | some r => simp only [Option.elim_some, Agenda.andThen_andThen]
      | none => exact ih

variable [Scoped G]

/-- **What a goal does when the goals `K` come after it.** They come after everything that it
leaves, and the first of them that catches its error goes on. -/
def GoalLanguage.andThen (K : List (G S)) : Move (Agenda G σ) ω ε S → Move (Agenda G σ) ω ε S
  | .answer o => .answer o
  | .next b => .next (b.andThen K)
  | .split xs => .split (xs.map (Sum.map id fun b => b.andThen (K.map (rename some))))
  | .fork b b' => .fork (b.andThen (K.map (rename Inside.outer))) (b'.andThen K)
  | .commit s b => .commit s (b.andThen K)
  | .raise e =>
      match L.unwind e K with
      | some (s, b) => .commit s b
      | none => .raise e

/-- **The search over lists of goals.** The first goal makes its move. When no goal is left, the
branch has an answer. -/
def GoalLanguage.rules (found : List ω) : Rules (Agenda G σ) ω ε := fun S b =>
  match b.goals with
  | [] => .split [.inl (L.answer b.store)]
  | a :: K => L.andThen K (L.act found S a b.store)

theorem GoalLanguage.andThen_andThen (K K' : List (G S)) (m : Move (Agenda G σ) ω ε S) :
    L.andThen K' (L.andThen K m) = L.andThen (K ++ K') m := by
  cases m with
  | answer o => rfl
  | next b => simp only [GoalLanguage.andThen, Agenda.andThen_andThen]
  | commit s b => simp only [GoalLanguage.andThen, Agenda.andThen_andThen]
  | fork b b' => simp only [GoalLanguage.andThen, Agenda.andThen_andThen, List.map_append]
  | split xs =>
      simp only [GoalLanguage.andThen, List.map_map, Move.split.injEq]
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | inl o => rfl
      | inr b => simp only [Function.comp_apply, Sum.map_inr, Agenda.andThen_andThen, List.map_append]
  | raise e =>
      simp only [GoalLanguage.andThen, L.unwind_append]
      cases caught : L.unwind e K with
      | some r => rfl
      | none => simp only [Option.elim_none]

/-- A goal that stands alone does what it does. -/
theorem GoalLanguage.andThen_nil (m : Move (Agenda G σ) ω ε S) : L.andThen [] m = m := by
  cases m with
  | answer o => rfl
  | next b => exact congrArg Move.next b.andThen_nil
  | commit s b => exact congrArg (Move.commit s) b.andThen_nil
  | fork b b' => exact congrArg₂ Move.fork b.andThen_nil b'.andThen_nil
  | raise e => rfl
  | split xs =>
      refine congrArg Move.split ((List.map_congr_left fun x _ => ?_).trans (List.map_id xs))
      cases x with
      | inl o => rfl
      | inr b => exact congrArg Sum.inr b.andThen_nil

/-- **What a branch does next does not depend on the goals after its first.** -/
theorem GoalLanguage.rules_append (found : List ω) (a : G S) (K K' : List (G S)) (τ : σ) :
    L.rules found S ⟨a :: (K ++ K'), τ⟩ = L.andThen K' (L.rules found S ⟨a :: K, τ⟩) :=
  (L.andThen_andThen K K' _).symm

/-! ### Scopes are only names -/

/-- The goals use the names of scopes only as names. -/
structure GoalLanguage.Natural : Prop where
  act : ∀ (found : List ω) {S T : Type} (f : S → T) (a : G S) (τ : σ),
    L.act found T (rename f a) τ = (L.act found S a τ).rename f
  catches : ∀ {S T : Type} (f : S → T) (e : ε) (a : G S),
    L.catches T e (rename f a) = (L.catches S e a).map (Prod.map f (rename f))

variable {L}

theorem GoalLanguage.Natural.unwind (natural : L.Natural) (f : S → T) (e : ε) (K : List (G S)) :
    L.unwind e (K.map (rename f)) = (L.unwind e K).map (Prod.map f (rename f)) := by
  induction K with
  | nil => rfl
  | cons a K ih =>
      simp only [List.map_cons, GoalLanguage.unwind, natural.catches]
      cases L.catches S e a with
      | some r => simp only [Option.map_some, Prod.map, Agenda.rename_andThen]
      | none => exact ih

theorem GoalLanguage.Natural.andThen (natural : L.Natural) (f : S → T) (K : List (G S))
    (m : Move (Agenda G σ) ω ε S) :
    L.andThen (K.map (rename f)) (m.rename f) = (L.andThen K m).rename f := by
  cases m with
  | answer o => rfl
  | next b => simp only [GoalLanguage.andThen, Move.rename, Agenda.rename_andThen]
  | commit s b => simp only [GoalLanguage.andThen, Move.rename, Agenda.rename_andThen]
  | fork b b' =>
      simp only [GoalLanguage.andThen, Move.rename, Agenda.rename_andThen, map_outer_rename]
  | split xs =>
      simp only [GoalLanguage.andThen, Move.rename, List.map_map, Move.split.injEq]
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | inl o => rfl
      | inr b =>
          simp only [Function.comp_apply, renameItem_inr, Sum.map_inr, Agenda.rename_andThen]
          rw [← map_some_rename, List.map_map]
  | raise e =>
      simp only [Move.rename, GoalLanguage.andThen, natural.unwind]
      cases L.unwind e K with
      | some r => rfl
      | none => rfl

/-- **The search uses the names of scopes only as names.** -/
theorem GoalLanguage.Natural.rules (natural : L.Natural) (found : List ω) :
    (L.rules found).Natural := by
  rintro S T f ⟨_ | ⟨a, K⟩, τ⟩
  · rfl
  · simp only [GoalLanguage.rules, rename_agenda, List.map_cons, natural.act, natural.andThen]

/-! ### Scopes stay nested -/

variable (L) in
/-- **The goals keep scopes nested.** `uses` says what a goal may still commit to, in the order in
which it comes to it. What a goal leaves, or what goes on when a goal catches an error, may commit
to what comes after the goal, `rest`, as the goal itself might have. -/
structure GoalLanguage.Nests (uses : ∀ S : Type, G S → List (Use S)) : Prop where
  renamed : ∀ {S T : Type} (f : S → T) (a : G S), uses T (rename f a) = (uses S a).map (Use.map f)
  mentions : ∀ {S : Type} {a : G S} {s : S}, Mentions a s → .cut s ∈ uses S a ∨ .arrow s ∈ uses S a
  act : ∀ (found : List ω) (τ : σ) {j : ℕ} {a : G Height} {rest : List (Use Height)},
    Nested j (uses Height a ++ rest) →
      (L.act found Height a τ).Keeps
        (fun j b => Nested j (b.goals.flatMap (uses Height) ++ rest)) j
  catches : ∀ {e : ε} {j : ℕ} {a : G Height} {s : Height} {b : Agenda G σ Height}
    {rest : List (Use Height)}, L.catches Height e a = some (s, b) →
      Nested j (uses Height a ++ rest) →
        Nested (heights.kept j s) (b.goals.flatMap (uses Height) ++ rest)

variable {uses : ∀ S : Type, G S → List (Use S)}

theorem GoalLanguage.Nests.unwind (nests : L.Nests uses) {e : ε} {j : ℕ} {K : List (G Height)}
    {s : Height} {b : Agenda G σ Height} {rest : List (Use Height)}
    (caught : L.unwind e K = some (s, b)) (nested : Nested j (K.flatMap (uses Height) ++ rest)) :
    Nested (heights.kept j s) (b.goals.flatMap (uses Height) ++ rest) := by
  induction K with
  | nil => simp [GoalLanguage.unwind] at caught
  | cons a K ih =>
      simp only [GoalLanguage.unwind] at caught
      rw [List.flatMap_cons, List.append_assoc] at nested
      cases here : L.catches Height e a with
      | none =>
          rw [here] at caught
          exact ih caught nested.later
      | some r =>
          rw [here] at caught
          simp only [Option.some.injEq, Prod.mk.injEq] at caught
          obtain ⟨rfl, rfl⟩ := caught
          have after := nests.catches here nested
          rwa [Agenda.andThen, List.flatMap_append, List.append_assoc]

theorem GoalLanguage.Nests.andThen (nests : L.Nests uses) {j : ℕ} {K : List (G Height)}
    {rest : List (Use Height)} {m : Move (Agenda G σ) ω ε Height}
    (later : Nested j (K.flatMap (uses Height) ++ rest))
    (keeps : m.Keeps (fun j b => Nested j
      (b.goals.flatMap (uses Height) ++ (K.flatMap (uses Height) ++ rest))) j) :
    (L.andThen K m).Keeps (fun j b => Nested j (b.goals.flatMap (uses Height) ++ rest)) j := by
  have put : ∀ {j : ℕ} {b : Agenda G σ Height}, Nested j
      (b.goals.flatMap (uses Height) ++ (K.flatMap (uses Height) ++ rest)) →
        Nested j ((b.andThen K).goals.flatMap (uses Height) ++ rest) := by
    intro j b nested
    rwa [Agenda.andThen, List.flatMap_append, List.append_assoc]
  cases m with
  | answer o => trivial
  | next b => exact put keeps
  | commit s b => exact put keeps
  | fork b b' =>
      refine ⟨?_, put keeps.2⟩
      have first := put keeps.1
      rwa [← inFork_outer j K, ← Agenda.rename_andThen] at first
  | split xs =>
      intro b member after
      obtain ⟨x, inside, shape⟩ := List.mem_map.mp member
      cases x with
      | inl o => cases shape
      | inr b₀ =>
          have here := put (keeps b₀ inside after)
          rw [← inSplit_some j K, ← Agenda.rename_andThen] at here
          rw [← Sum.inr.inj shape]
          exact here
  | raise e =>
      simp only [GoalLanguage.andThen]
      cases caught : L.unwind e K with
      | none => trivial
      | some r => exact nests.unwind caught later

/-- **The search keeps scopes nested.** -/
theorem GoalLanguage.Nests.rules_nesting (nests : L.Nests uses) (found : List ω) :
    Nesting (L.rules found) fun j b => Nested j (b.goals.flatMap (uses Height)) where
  below nested s mentioned := by
    obtain ⟨a, member, mentioned⟩ := mentioned
    exact nested.below ((nests.mentions mentioned).imp
      (fun h => List.mem_flatMap.mpr ⟨a, member, h⟩) fun h => List.mem_flatMap.mpr ⟨a, member, h⟩)
  move := by
    rintro j ⟨_ | ⟨a, K⟩, τ⟩ nested
    · intro b member
      simp at member
    · replace nested : Nested j (uses Height a ++ (K.flatMap (uses Height) ++ [])) := by
        simpa only [List.flatMap_cons, List.append_nil] using nested
      have keeps := nests.andThen nested.later (nests.act found τ nested)
      simp only [List.append_nil] at keeps
      exact keeps

end Languages

/-! ## Axioms -/

#print axioms Nested.inside
#print axioms GoalLanguage.rules_append
#print axioms GoalLanguage.Natural.rules
#print axioms GoalLanguage.Nests.rules_nesting

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment
