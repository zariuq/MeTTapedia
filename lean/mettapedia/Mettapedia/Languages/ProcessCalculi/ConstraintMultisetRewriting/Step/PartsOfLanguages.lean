module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalsByReference
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchesThatAsk
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.WorthOfGoals

/-!
# A language inside another one

What is known of the goals of a small language is of little use if programs have other goals besides.
These print, change the program, set variables that no alternative sets back, catch errors, or ask
whether anything waits. This module says how the small language lies in the larger one, and carries
over what the search of its goals by themselves comes to.

`GoalLanguage.Part`: the goals of `L₀` are goals of `L`. After `found` has been shown, they do there
what they do in `L₀`, they catch no error, and they ask nothing. `L₀` may be another language at
another moment: a goal that changes the program changes what the calls after it do. **Nothing at all is
assumed of the other goals.** A goal with an effect shows it, and the goals that come later see what
has been shown (`GoalLanguages`). A goal of `L₀` for which `L₀` raises an error may be one of these, too:
in this way a clause of the small language may contain goals that only the larger one knows.

## What is proved

* `InnerSteps.asked`: steps that some goals of the part make by themselves, they make in every
  search of the larger language, whatever comes after them and whatever else waits.
* **`answer_among_others`**: suppose a goal of the part comes to one answer by steps of its own, and
  leaves branches waiting of which nothing comes, whatever has been shown when their turn comes. Then
  the search of the larger language may go on with the answer, and with one branch that fails at once,
  if the goal has left anything, and with none if it has not. Whatever the other goals do, and
  whatever they ask, the search shows the same in the same order and number, and has the same end. The
  answer may be written in another way, if no goal sees the difference.
* `nothing_among_others`: a goal of the part that comes to nothing may be left out.
* `GoalLanguage.on_a_stack`: every query may be run on a stack. There a goal asks whether the stack is
  higher than it was at some moment.
* **`GoalLanguage.answer_on_a_stack`**: what is saved in the search over the tree by an answer in the
  place of a goal is saved on a stack, too. The branch that fails takes the place of the goal, and the
  answer goes on above it.

## What is assumed

That the goals after the answer see no difference between the two ways in which the answer may be
written (`GoalLanguage.Related`), and ask the same (`GoalQuestions.Related`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## Goals that ask -/

/-- **Questions of goals.** `ask S a = some (s, yes, no)`: the goal `a` asks whether anything waits in
the scope `s`, and leaves the goals `yes` if something does, and `no` if nothing does. -/
structure GoalQuestions (G : Type → Type) [Scoped G] where
  ask : ∀ S : Type, G S → Option (S × List (G S) × List (G S))
  natural : ∀ {S T : Type} (f : S → T) (a : G S), ask T (rename f a) =
    (ask S a).map fun q => (f q.1, q.2.1.map (rename f), q.2.2.map (rename f))

section Asking

variable {G : Type → Type} [Scoped G] {σ : Type}

/-- The first goal of a branch asks. The others come after what it leaves. -/
def GoalQuestions.agenda (asks : GoalQuestions G) (σ : Type) : Questions (Agenda G σ) where
  ask S b :=
    match b.goals with
    | [] => none
    | a :: K => (asks.ask S a).map fun q => (q.1, ⟨q.2.1 ++ K, b.store⟩, ⟨q.2.2 ++ K, b.store⟩)
  natural f b := by
    obtain ⟨_ | ⟨a, K⟩, τ⟩ := b
    · rfl
    · simp only [rename_agenda, List.map_cons, asks.natural, Option.map_map]
      refine congrArg (Option.map · _) (funext fun q => ?_)
      simp only [Function.comp_apply, List.map_append]

/-- Related goals ask related questions. -/
def GoalQuestions.Related {σ' I : Type*} (Stores : I → σ → σ' → Prop)
    (Goals : I → ∀ S : Type, G S → G S → Prop) (asks : GoalQuestions G) : Prop :=
  ∀ {i : I} {τ : σ} {τ' : σ'} {a a' : G Cover}, Stores i τ τ' → Goals i Cover a a' →
    Option.Rel (fun q q' => q.1 = q'.1 ∧ List.Forall₂ (Goals i Cover) q.2.1 q'.2.1 ∧
      List.Forall₂ (Goals i Cover) q.2.2 q'.2.2) (asks.ask Cover a) (asks.ask Cover a')

theorem GoalQuestions.Related.agenda {I : Type*} {Stores : I → σ → σ → Prop}
    {Goals : I → ∀ S : Type, G S → G S → Prop} {asks : GoalQuestions G}
    (rel : asks.Related Stores Goals) :
    RelatedQuestions (Agenda.Related Stores Goals) (asks.agenda σ) (asks.agenda σ) := by
  rintro ⟨goals, τ⟩ ⟨goals', τ'⟩ ⟨i, stores, same⟩
  dsimp only at stores same
  cases same with
  | nil => exact .none
  | @cons a a' K K' first rest =>
      have asked := rel stores first
      simp only [GoalQuestions.agenda]
      cases mine : asks.ask Cover a with
      | none =>
          rw [mine] at asked
          cases other : asks.ask Cover a' with
          | none => exact .none
          | some q' =>
              rw [other] at asked
              cases asked
      | some q =>
          rw [mine] at asked
          cases other : asks.ask Cover a' with
          | none =>
              rw [other] at asked
              cases asked
          | some q' =>
              rw [other] at asked
              obtain ⟨scope, yess, nos⟩ := Option.rel_some_some.mp asked
              exact .some ⟨scope, ⟨i, stores, List.rel_append yess rest⟩,
                ⟨i, stores, List.rel_append nos rest⟩⟩

end Asking

/-! ## A part of a language -/

section Parts

variable {G₀ G : Type → Type} [Scoped G₀] [Scoped G] {σ ω₀ ω ε : Type}

/-- **The goals of `L₀` are among the goals of `L`**, read by `r`, after `found` has been shown. They
do there what they do in `L₀`; neither here nor there do they catch an error; and they ask nothing.
`f` reads what `L₀` shows. The other goals of `L` may do whatever they like.

**Where `L₀` raises an error, nothing is said of `L`.** It may raise the same error. Or it may know what
to do where `L₀` does not: a call of a procedure that writes or adds a clause is an error in `L₀`, which
has no such procedure. -/
structure GoalLanguage.Part (L₀ : GoalLanguage G₀ σ ω₀ ε) (L : GoalLanguage G σ ω ε)
    (asks : GoalQuestions G) (r : Reading G₀ G) (f : ω₀ → ω) (found : List ω) : Prop where
  act : ∀ (S : Type) (a : G₀ S) (τ : σ), (∀ e, L₀.act [] S a τ ≠ .raise e) →
    L.act found S (r.read a) τ = (L₀.act [] S a τ).map (r.agenda σ) f
  catches : ∀ (S : Type) (e : ε) (a : G₀ S), L.catches S e (r.read a) = none
  still : ∀ (S : Type) (e : ε) (a : G₀ S), L₀.catches S e a = none
  silent : ∀ (S : Type) (a : G₀ S), asks.ask S (r.read a) = none

variable {L₀ : GoalLanguage G₀ σ ω₀ ε} {L : GoalLanguage G σ ω ε} {asks : GoalQuestions G}
  {r : Reading G₀ G} {f : ω₀ → ω} {found : List ω}

theorem GoalLanguage.Part.unwind (part : L₀.Part L asks r f found) {S : Type} (e : ε)
    (goals : List (G₀ S)) :
    L.unwind e (goals.map r.read) = none ∧ L₀.unwind e goals = none := by
  induction goals with
  | nil => exact ⟨rfl, rfl⟩
  | cons a goals ih =>
      simp only [List.map_cons, GoalLanguage.unwind, part.catches, part.still]
      exact ih

/-- Goals of the part make the moves in the larger language that they make by themselves, if these are
no errors. -/
theorem GoalLanguage.Part.rules (part : L₀.Part L asks r f found) {S : Type} (a : G₀ S)
    (goals : List (G₀ S)) (τ : σ) (calm : ∀ e, L₀.act [] S a τ ≠ .raise e) :
    L.rules found S ⟨r.read a :: goals.map r.read, τ⟩ =
      (L₀.rules [] S ⟨a :: goals, τ⟩).map (r.agenda σ) f := by
  change L.andThen (goals.map r.read) (L.act found S (r.read a) τ) =
    (L₀.andThen goals (L₀.act [] S a τ)).map (r.agenda σ) f
  rw [part.act S a τ calm]
  clear calm
  cases L₀.act [] S a τ with
  | answer o => rfl
  | next b => simp only [Move.map, GoalLanguage.andThen, Agenda.andThen, Reading.agenda,
      List.map_append]
  | commit s b => simp only [Move.map, GoalLanguage.andThen, Agenda.andThen, Reading.agenda,
      List.map_append]
  | fork b b' =>
      simp only [Move.map, GoalLanguage.andThen, Agenda.andThen, Reading.agenda, List.map_append,
        List.map_map, Function.comp_def, r.rename_read]
  | split xs =>
      simp only [Move.map, GoalLanguage.andThen, List.map_map, Move.split.injEq]
      refine List.map_congr_left fun x _ => ?_
      cases x with
      | inl o => rfl
      | inr b =>
          simp only [Function.comp_apply, Reading.item_inr, Sum.map_inr, Agenda.andThen,
            Reading.agenda, List.map_append, List.map_map, Function.comp_def, r.rename_read]
  | raise e =>
      obtain ⟨here, there⟩ := part.unwind e goals
      simp only [Move.map, GoalLanguage.andThen, here, there]

variable (σ r f) in
/-- What waits, read as something that waits in the larger search. -/
def readIn (e : List ℕ × (ω₀ ⊕ Agenda G₀ σ (List ℕ))) : List ℕ × (ω ⊕ Agenda G σ (List ℕ)) :=
  (e.1, (r.agenda σ).item f e.2)

theorem place_readIn (w : List ℕ) (xs : List (ω₀ ⊕ Agenda G₀ σ (Option (List ℕ)))) (i : ℕ) :
    addresses.place w i (xs.map ((r.agenda σ).item f)) =
      (addresses.place w i xs).map (readIn σ r f) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, Naming.place, ih, List.length_map, readIn, Reading.rename_item]

variable {u : List ℕ} {n : ℕ} {c c' d : Waiting (Agenda G₀ σ) ω₀}

/-- A step that goals of the part make by themselves, they make by themselves in the larger
language. -/
theorem InnerStep.part (part : L₀.Part L asks r f found) (inner : InnerStep L₀ u [] c c') :
    InnerStep L u found (c.map (readIn σ r f)) (c'.map (readIn σ r f)) := by
  cases inner with
  | @intro w a goals τ others c' within did =>
      change addresses.act [] none w others (L₀.rules [] (List ℕ) ⟨a :: goals, τ⟩) = _ at did
      have calm : ∀ e, L₀.act [] (List ℕ) a τ ≠ .raise e := by
        intro e raises
        have move : L₀.rules [] (List ℕ) ⟨a :: goals, τ⟩ = .raise e := by
          change L₀.andThen goals (L₀.act [] (List ℕ) a τ) = _
          rw [raises]
          simp only [GoalLanguage.andThen, (part.unwind e goals).2]
        rw [move] at did
        simp [Naming.act] at did
      have rules := part.rules a goals τ calm
      change InnerStep L u found ((w, .inr ⟨r.read a :: goals.map r.read, τ⟩) ::
        others.map (readIn σ r f)) _
      refine .intro (fun s b move => ?_) ?_
      · rw [rules] at move
        cases shape : L₀.rules [] (List ℕ) ⟨a :: goals, τ⟩ with
        | commit s' b' =>
            rw [shape] at move
            obtain ⟨rfl, -⟩ := Move.commit.inj move
            exact within _ _ shape
        | _ =>
            rw [shape] at move
            cases move
      · change addresses.act found none w (others.map (readIn σ r f))
          (L.rules found (List ℕ) ⟨r.read a :: goals.map r.read, τ⟩) = _
        rw [rules]
        cases shape : L₀.rules [] (List ℕ) ⟨a :: goals, τ⟩ with
        | answer o =>
            rw [shape] at did
            simp [Naming.act] at did
        | raise e =>
            rw [shape] at did
            simp [Naming.act] at did
        | next b =>
            rw [shape] at did
            obtain ⟨-, rfl, -⟩ := Progress.mk.inj did
            rfl
        | split xs =>
            rw [shape] at did
            obtain ⟨-, rfl, -⟩ := Progress.mk.inj did
            simp only [Move.map, Naming.act, place_readIn, List.map_append]
        | fork b b' =>
            rw [shape] at did
            obtain ⟨-, rfl, -⟩ := Progress.mk.inj did
            simp only [Move.map, Naming.act, List.map_cons, readIn, Reading.item_inr,
              Reading.rename_read]
        | commit s b =>
            rw [shape] at did
            obtain ⟨-, rfl, -⟩ := Progress.mk.inj did
            simp only [Move.map, Naming.act, List.map_cons, List.filter_map, readIn,
              Reading.item_inr]
            rfl

/-- **Steps that goals of the part make by themselves, they make in every search of the larger
language**, whatever comes after them and whatever else waits, and whatever is asked by others. -/
theorem InnerSteps.asked (part : L₀.Part L asks r f found) (steps : InnerSteps L₀ u [] n c d)
    (K : List (G (List ℕ))) {rest : Waiting (Agenda G σ) ω} (outside : ∀ e ∈ rest, ¬ u <+: e.1)
    (raised : Option ε) :
    (askingTree (asks.agenda σ) L.rules).run n
        ⟨found, (c.map (readIn σ r f)).map (continuedBy K) ++ rest, raised⟩ =
      some ⟨found, (d.map (readIn σ r f)).map (continuedBy K) ++ rest, raised⟩ := by
  induction steps with
  | same c => rfl
  | @step n c c' d inner _ ih =>
      have one := (inner.part part).next K outside raised
      have asked : (askingTree (asks.agenda σ) L.rules).next
          ⟨found, (c.map (readIn σ r f)).map (continuedBy K) ++ rest, raised⟩ =
            (treeMachine L.rules).next
              ⟨found, (c.map (readIn σ r f)).map (continuedBy K) ++ rest, raised⟩ := by
        cases inner with
        | @intro w a goals τ others _ _ _ =>
            refine asking_move
              (b := (⟨r.read a :: (goals.map r.read ++ K), τ⟩ : Agenda G σ (List ℕ))) ?_
            simp only [GoalQuestions.agenda, part.silent, Option.map_none]
      rw [Machine.run_succ, asked, one, Option.bind_some, ih]

/-! ## A goal that is replaced by its answer -/

/-- A scope that a branch at the node `u` may name covers all that waits below `u`, or nothing. -/
theorem covers_all_or_none {s : List ℕ} (above : u <+: s → s = u) {X : Type*}
    {l : List (List ℕ × X)} (inside : ∀ e ∈ l, u <+: e.1) :
    (∀ e ∈ l, s <+: e.1) ∨ ∀ e ∈ l, ¬ s <+: e.1 := by
  by_cases holds : s <+: u
  · exact .inl fun e member => holds.trans (inside e member)
  · refine .inr fun e member covers => holds ?_
    rcases List.prefix_or_prefix_of_prefix covers (inside e member) with here | here
    · exact here
    · exact (above here) ▸ List.prefix_rfl

/-- **An answer, and a branch that fails if something is left.** After a goal at the node `u` the
branch goes on with the goals `K` in the store `τ`. If `waits`, one more branch waits after it, `b`,
which is to fail. -/
def answerWith {B : Type → Type} {α : Type} (u : List ℕ) (waits : Bool) (goes fails : B (List ℕ)) :
    Waiting B α :=
  cond waits [(u ++ [0], .inr goes), (u ++ [1], .inr fails)] [(u, .inr goes)]

variable {I : Type*} [Preorder I] {A : ω → ω → Prop} {Stores : I → σ → σ → Prop}
  {Goals : I → ∀ S : Type, G S → G S → Prop} {ω' : Type} {look : ω → ω'}
  {parts : {found' // found <+: found'} → GoalLanguage G₀ σ ω₀ ε}

/-- What the goals after an answer see of the scopes that they name does not depend on where below the
node `u` their branch goes on, nor on which of two stores it goes on in, if the goals cannot tell the
stores apart. -/
theorem view_answer (rel : L.Related A Stores Goals L) {K : List (G (List ℕ))} {τ' τ₁ : σ}
    (scopes : ∀ s, (∃ a ∈ K, Mentions a s) → u <+: s → s = u)
    (alike : ∃ i, Stores i τ' τ₁ ∧ ∀ a ∈ K, Goals i (List ℕ) a a) {v v' : List ℕ}
    {below below' : List (List ℕ)} (inside : u <+: v) (inside' : u <+: v')
    (marks : ∀ s, (∃ a ∈ K, Mentions a s) →
      below.map (addresses.covers s) = below'.map (addresses.covers s)) :
    Agenda.Related Stores Goals Cover
      (rename (addresses.cover v below) (⟨K, τ'⟩ : Agenda G σ (List ℕ)))
      (rename (addresses.cover v' below') (⟨K, τ₁⟩ : Agenda G σ (List ℕ))) := by
  obtain ⟨i, stores, goals⟩ := alike
  refine ⟨i, stores, ?_⟩
  have equal : K.map (rename (addresses.cover v' below')) =
      K.map (rename (addresses.cover v below)) := List.map_congr_left fun a member =>
    rename_congr fun s named => by
      simp only [Naming.cover, covers_below inside (scopes s ⟨a, member, named⟩),
        covers_below inside' (scopes s ⟨a, member, named⟩), marks s ⟨a, member, named⟩]
  simp only [rename_agenda, equal]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun a member => rel.renamed _ (goals a member)))

/-- Branches that are related to themselves look so. -/
theorem view_others (rel : L.Related A Stores Goals L) (same : ∀ o, A o o)
    {rest : Waiting (Agenda G σ) ω}
    (others : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related Stores Goals (List ℕ) b b) :
    List.Forall₂ (Sum.LiftRel A (Agenda.Related Stores Goals Cover)) (addresses.viewPending rest)
      (addresses.viewPending rest) := by
  refine (viewPending_related rel.rules.renamed addresses (List.forall₂_same.mpr
    fun e member => ⟨rfl, ?_⟩)).2
  obtain ⟨v, o | b⟩ := e
  · exact .inl (same o)
  · exact .inr (others v b member)

/-- **An answer may be written in another way**, and the branch may go on at another node, if the goals
after it cannot tell the two stores apart. -/
theorem written_another_way (natural : L.Natural) (rel : L.Related A Stores Goals L)
    (questions : asks.Related Stores Goals) (agree : ∀ o o', A o o' → look o = look o')
    (same : ∀ o, A o o) {K : List (G (List ℕ))} {τ' τ₁ : σ} {w : List ℕ}
    {rest : Waiting (Agenda G σ) ω} (apart : Apart ((u, .inr ⟨K, τ'⟩) :: rest)) (below : u <+: w)
    (alike : ∃ i, Stores i τ' τ₁ ∧ ∀ a ∈ K, Goals i (List ℕ) a a)
    (others : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related Stores Goals (List ℕ) b b)
    (raised : Option ε) :
    GoesOnFor ((askingTree (asks.agenda σ) L.rules).watch (shownAs look))
      ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)) 1 0
      ⟨found, (u, .inr ⟨K, τ'⟩) :: rest, raised⟩ ⟨found, (w, .inr ⟨K, τ₁⟩) :: rest, raised⟩ :=
  rel.rules.asked_goesOnFor questions.agenda agree natural.rules natural.rules apart
    (apart.below below fun _ named => named)
    ⟨List.forall₂_same.mpr fun o _ => same o, .cons (.inr (view_answer rel
      ((apart_cons.mp apart).2.1 _ rfl) alike List.prefix_rfl below fun _ _ => rfl))
        (view_others rel same others), rfl⟩

/-- **A goal among others may be replaced by its answer**, with one branch that fails beside it if the
goal has left something.

By `n` steps of its own the goal `a` comes to one answer, in the store `τ₁`. What it leaves waiting is
`left`, and nothing comes of it whenever its turn comes, whatever has been shown by then
(`nothing`). `waits` says whether `left` is anything at all. `K` are the goals after `a`, `rest` waits
besides, and `fails` is a branch that fails at once and asks nothing. Then the search may go on with
`K` in any store `τ'` that the goals of `K` cannot tell from `τ₁` (`alike`). At least `n` steps are
saved, and nobody can tell the difference: not from what is shown, not from the end, and not by asking
whether anything waits. -/
theorem answer_among_others (natural : L.Natural) (rel : L.Related A Stores Goals L)
    (questions : asks.Related Stores Goals) (agree : ∀ o o', A o o' → look o = look o')
    (same : ∀ o, A o o) (part : ∀ later, (parts later).Part L asks r f later) {a : G₀ (List ℕ)}
    {τ τ₁ τ' : σ} {w : List ℕ} {left : Waiting (Agenda G₀ σ) ω₀}
    (steps : InnerSteps (parts ⟨found, List.prefix_rfl⟩) u [] n [(u, .inr ⟨[a], τ⟩)]
      ((w, .inr ⟨[], τ₁⟩) :: left)) (beside : Beside u w left)
    (nothing : Whenever parts u left []) {waits : Bool} (mark : waits = true ↔ left ≠ [])
    {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω}
    (apart : Apart ((u, .inr ⟨r.read a :: K, τ⟩) :: rest))
    (alike : ∃ i, Stores i τ' τ₁ ∧ ∀ a ∈ K, Goals i (List ℕ) a a)
    (others : ∀ v b, (v, .inr b) ∈ rest → Agenda.Related Stores Goals (List ℕ) b b)
    {fails : Agenda G σ (List ℕ)}
    (failed : ∀ found', found <+: found' → L.rules found' (List ℕ) fails = .split [])
    (quiet : (asks.agenda σ).ask (List ℕ) fails = none)
    (names : ∀ s, Mentions fails s → ∃ a ∈ K, Mentions a s)
    (orderly : Agenda.Related Stores Goals (List ℕ) fails fails) (raised : Option ε) :
    ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)).Saves n
      ⟨found, (u, .inr ⟨r.read a :: K, τ⟩) :: rest, raised⟩
      ⟨found, answerWith u waits ⟨K, τ'⟩ fails ++ rest, raised⟩ := by
  obtain ⟨outside, above, restApart⟩ := apart_cons.mp apart
  have scopes : ∀ s, (∃ a ∈ K, Mentions a s) → u <+: s → s = u := fun s ⟨a, member, named⟩ =>
    above _ rfl s ⟨a, List.mem_cons_of_mem _ member, named⟩
  -- the goal comes to its answer
  have ran := steps.asked (part ⟨found, List.prefix_rfl⟩) K outside raised
  have first : (askingTree (asks.agenda σ) L.rules).Saves n
      ⟨found, (u, .inr ⟨r.read a :: K, τ⟩) :: rest, raised⟩
      ⟨found, [(w, .inr ⟨K, τ₁⟩)] ++ ((left.map (readIn σ r f)).map (continuedBy K) ++ rest),
        raised⟩ := .of_run ran rfl
  -- the goals after it see the same of all that waits below `u`
  have covers : ∀ {v : List ℕ}, u <+: v → ∀ s, (∃ a ∈ K, Mentions a s) →
      addresses.covers s v = addresses.covers s u := fun below s named =>
    covers_below below (scopes s named)
  cases waits with
  | false =>
      obtain rfl : left = [] := by
        by_contra some_
        exact absurd (mark.mpr some_) nofun
      exact (first.watch _).trans (.of_goesOnFor (written_another_way natural rel questions agree
        same (apart.below List.prefix_rfl fun s ⟨a, member, named⟩ =>
          ⟨a, List.mem_cons_of_mem _ member, named⟩) beside.above alike others raised))
  | true =>
      have some_ : left ≠ [] := mark.mp rfl
      obtain ⟨⟨v, x⟩, more, rfl⟩ := List.exists_cons_of_ne_nil some_
      have insideV : u <+: v := beside.inside _ (List.mem_cons_self ..)
      have apartV := beside.apart _ (List.mem_cons_self ..)
      -- one branch for all that is left
      have replaced := one_for_all (asks := asks.agenda σ) natural.rules (v := v) (b := fails)
        (old := (((v, x) :: more).map (readIn σ r f)).map (continuedBy K)) (rest := rest)
        (found₀ := found) (raised := raised) (top := [(w, .inr ⟨K, τ₁⟩)]) (by simp)
        (fun found' rest' later fewer => ?_) (fun found' rest' later fewer => ?_) ?_
      · -- which may wait beside the answer, wherever that is written
        have moved : GoesOnFor ((askingTree (asks.agenda σ) L.rules).watch (shownAs look))
            ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)) 1 0
            ⟨found, (u ++ [0], .inr ⟨K, τ'⟩) :: (u ++ [1], .inr fails) :: rest, raised⟩
            ⟨found, (w, .inr ⟨K, τ₁⟩) :: (v, .inr fails) :: rest, raised⟩ := by
          refine rel.rules.asked_goesOnFor questions.agenda agree natural.rules natural.rules ?_ ?_
            ⟨List.forall₂_same.mpr fun o _ => same o, .cons (.inr ?_)
              (.cons (.inr ?_) (view_others rel same others)), rfl⟩
          · -- the two new nodes are apart
            refine apart_cons.mpr ⟨fun e member => ?_, ?_, apart_cons.mpr
              ⟨fun e member inside => outside e member ((List.prefix_append ..).trans inside), ?_,
                restApart⟩⟩
            · rcases List.mem_cons.mp member with rfl | member
              · exact (children_separate u (by decide)).1
              · exact fun inside => outside e member ((List.prefix_append ..).trans inside)
            · rintro _ ⟨rfl⟩ s named inside
              obtain rfl := scopes s named ((List.prefix_append ..).trans inside)
              have := inside.length_le
              simp at this
            · rintro _ ⟨rfl⟩ s named inside
              obtain rfl := scopes s (names s named) ((List.prefix_append ..).trans inside)
              have := inside.length_le
              simp at this
          · -- and so are the nodes where the goal has come to
            refine apart_cons.mpr ⟨fun e member => ?_, ?_, apart_cons.mpr
              ⟨fun e member inside => outside e member (insideV.trans inside), ?_, restApart⟩⟩
            · rcases List.mem_cons.mp member with rfl | member
              · exact apartV.1
              · exact fun inside => outside e member (beside.above.trans inside)
            · rintro _ ⟨rfl⟩ s named inside
              obtain rfl := scopes s named (beside.above.trans inside)
              exact beside.above.eq_of_length (le_antisymm beside.above.length_le inside.length_le)
            · rintro _ ⟨rfl⟩ s named inside
              obtain rfl := scopes s (names s named) (insideV.trans inside)
              exact insideV.eq_of_length (le_antisymm insideV.length_le inside.length_le)
          · refine view_answer rel scopes alike (List.prefix_append ..) beside.above
              fun s named => ?_
            simp only [List.map_cons, covers (List.prefix_append u [1]) s named,
              covers insideV s named]
          · have equal : rename (addresses.cover v (rest.map Prod.fst)) fails =
                rename (addresses.cover (u ++ [1]) (rest.map Prod.fst)) fails :=
              rename_congr fun s named => by
                simp only [Naming.cover, covers insideV s (names s named),
                  covers (List.prefix_append u [1]) s (names s named)]
            rw [equal]
            exact rel.rules.renamed _ orderly
        exact ((first.trans (.of_goesOnFor replaced)).watch _).trans (.of_goesOnFor moved)
      · obtain ⟨m, dies⟩ := nothing ⟨found', later⟩
        exact ⟨m, dies.asked (part ⟨found', later⟩) K
          (fun e member => outside e (fewer.subset member)) raised⟩
      · rw [asking_move quiet]
        simp only [progressMachine, step, failed found' later]
        rfl
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        have inside : ∀ e' ∈ (((v, x) :: more).map (readIn σ r f)).map (continuedBy K) ++
            [(v, .inr fails)], u <+: e'.1 ∧ ¬ w <+: e'.1 := by
          intro e' member
          rcases List.mem_append.mp member with member | member
          · obtain ⟨e₁, there₁, rfl⟩ := List.mem_map.mp member
            obtain ⟨e₂, there₂, rfl⟩ := List.mem_map.mp there₁
            exact ⟨beside.inside e₂ there₂, (beside.apart e₂ there₂).1⟩
          · obtain rfl := List.mem_singleton.mp member
            exact ⟨insideV, apartV.1⟩
        refine ⟨fun e' member => (inside e' member).2, ?_⟩
        rintro _ ⟨rfl⟩ s named
        exact covers_all_or_none (scopes s named) fun e' member => (inside e' member).1

/-- **A goal of the part that comes to nothing may be left out.** The search is then in the very state
in which it is without the goal and its branch, so nobody can tell anything. -/
theorem nothing_among_others (part : L₀.Part L asks r f found) {a : G₀ (List ℕ)} {τ : σ}
    (steps : InnerSteps L₀ u [] n [(u, .inr ⟨[a], τ⟩)] []) {K : List (G (List ℕ))}
    {rest : Waiting (Agenda G σ) ω} (outside : ∀ e ∈ rest, ¬ u <+: e.1) (raised : Option ε) :
    (askingTree (asks.agenda σ) L.rules).run n
        ⟨found, (u, .inr ⟨r.read a :: K, τ⟩) :: rest, raised⟩ = some ⟨found, rest, raised⟩ :=
  steps.asked part K outside raised

end Parts

/-! ## On a stack -/

section Stacks

variable {G : Type → Type} [Scoped G] {σ ω ω' ε : Type} {L : GoalLanguage G σ ω ε}
  {asks : GoalQuestions G} {uses : ∀ S : Type, G S → List (Use S)}

variable (asks uses) in
/-- **Questions keep scopes nested**: what a goal leaves after its question may commit to no more than
the goal itself, whatever comes after it. -/
def GoalQuestions.Nests : Prop :=
  ∀ {j : ℕ} {a : G Height} {s : Height} {yes no : List (G Height)} {rest : List (Use Height)},
    asks.ask Height a = some (s, yes, no) → Nested j (uses Height a ++ rest) →
      Nested j (yes.flatMap (uses Height) ++ rest) ∧ Nested j (no.flatMap (uses Height) ++ rest)

theorem GoalQuestions.Nests.agenda (questions : asks.Nests uses) {j : ℕ} {s : Height}
    {b yes no : Agenda G σ Height} (nested : Nested j (b.goals.flatMap (uses Height)))
    (asked : (asks.agenda σ).ask Height b = some (s, yes, no)) :
    Nested j (yes.goals.flatMap (uses Height)) ∧ Nested j (no.goals.flatMap (uses Height)) := by
  obtain ⟨_ | ⟨a, K⟩, τ⟩ := b
  · cases asked
  · obtain ⟨⟨s', yes', no'⟩, here, same⟩ := Option.map_eq_some_iff.mp asked
    cases same
    simp only [List.flatMap_append]
    exact questions here (by simpa only [List.flatMap_cons] using nested)

/-- **Goals that ask, on a stack.** There a goal asks whether the stack is higher than the scope that it
asks about. The search over the tree and the search on the stack go on for each other from states that
look the same, whatever the goals ask. -/
theorem GoalLanguage.asking_on_heights (natural : L.Natural) (nests : L.Nests uses)
    (questions : asks.Nests uses) (look : ω → ω')
    {x : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε} {y : Progress ℕ ω (Agenda G σ Height) ε}
    (apart : Apart x.pending)
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height))) y.pending)
    (same : addresses.view x = heights.view y) :
    GoesOnFor ((askingMachine heights (asks.agenda σ) L.rules).watch (shownAs look))
        ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)) 1 0 y x ∧
      GoesOnFor ((askingTree (asks.agenda σ) L.rules).watch (shownAs look))
        ((askingMachine heights (asks.agenda σ) L.rules).watch (shownAs look)) 1 0 x y :=
  Commitment.asking_on_heights natural.rules nests.rules_nesting
    (fun nested asked => questions.agenda nested asked) look apart stacked same

/-- **A query**, as the search over the tree begins with it. Its goals know one scope, which holds
everything. -/
def fromRoot (b : Agenda G σ Unit) : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε :=
  ⟨[], [([], .inr (rename (fun _ => []) b))], none⟩

/-- The same query at the bottom of a stack. -/
def fromBottom (b : Agenda G σ Unit) : Progress ℕ ω (Agenda G σ Height) ε :=
  ⟨[], [(0, .inr (rename (fun _ => .upFrom 0) b))], none⟩

theorem fromRoot_apart (b : Agenda G σ Unit) :
    Apart (fromRoot (ω := ω) (ε := ε) b).pending := by
  refine apart_cons.mpr ⟨fun _ member => (List.not_mem_nil member).elim, ?_,
    ⟨.nil, fun _ _ member => (List.not_mem_nil member).elim⟩⟩
  rintro _ ⟨rfl⟩ s named -
  obtain ⟨-, -, rfl⟩ := Scoped.mentions_rename named
  rfl

theorem fromBottom_stacked (nests : L.Nests uses) (b : Agenda G σ Unit) :
    Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
      (fromBottom (ω := ω) (ε := ε) b).pending := by
  refine stacked_cons.mpr ⟨fun _ member => (List.not_mem_nil member).elim, ?_,
    ⟨.nil, fun _ _ member => (List.not_mem_nil member).elim⟩⟩
  rintro _ ⟨rfl⟩
  have one : (rename (fun _ => Height.upFrom 0) b).goals.flatMap (uses Height) =
      (b.goals.flatMap (uses Unit)).map (Use.map fun _ => .upFrom 0) := by
    rw [rename_agenda, List.flatMap_map, List.map_flatMap]
    exact congrArg (fun g => b.goals.flatMap g) (funext fun a => nests.renamed _ a)
  have nested := Nested.inside (j := 0) (s := .upFrom 0) (rest := []) ⟨0, le_rfl, rfl, trivial⟩
    (b.goals.flatMap (uses Unit))
  rw [List.append_nil, ← one] at nested
  exact nested

theorem fromRoot_view (b : Agenda G σ Unit) :
    addresses.view (fromRoot (ω := ω) (ε := ε) b) = heights.view (fromBottom b) := by
  simp only [fromRoot, fromBottom, Naming.view, Naming.viewPending, renameItem_inr,
    Scoped.rename_rename]
  refine congrArg (fun f => (⟨[], [.inr (rename f b)], none⟩ : Seen (Agenda G σ) ω ε))
    (funext fun _ => ?_)
  simp [Naming.cover, addresses, heights]

/-- **Every query may be run on a stack**, whatever its goals ask: the same is shown in the same order
and number, and the end is the same. -/
theorem GoalLanguage.on_a_stack (natural : L.Natural) (nests : L.Nests uses)
    (questions : asks.Nests uses) (look : ω → ω') (b : Agenda G σ Unit) :
    GoesOnFor ((askingMachine heights (asks.agenda σ) L.rules).watch (shownAs look))
        ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)) 1 0 (fromBottom b)
          (fromRoot b) ∧
      GoesOnFor ((askingTree (asks.agenda σ) L.rules).watch (shownAs look))
        ((askingMachine heights (asks.agenda σ) L.rules).watch (shownAs look)) 1 0 (fromRoot b)
          (fromBottom b) :=
  L.asking_on_heights natural nests questions look (fromRoot_apart b) (fromBottom_stacked nests b)
    (fromRoot_view b)

/-! ### An answer in the place of a goal, on a stack -/

/-- **An answer on a stack, and a branch that fails if something is left.** The branch that fails
takes the place of the goal, with `j` places below it, and the answer goes on above it. If nothing is
left, the answer takes the place of the goal. -/
def answerOn {B : Type → Type} {α : Type} (j : ℕ) (waits : Bool) (goes fails : B Height) :
    List (ℕ × (α ⊕ B Height)) :=
  cond waits [(j + 1, .inr goes), (j, .inr fails)] [(j, .inr goes)]

/-- What comes in the place of a goal, as a move: its answer in the store `τ'`, and beside it a branch
that begins with the goal `f`, if something is left. -/
def answering (f : ∀ S : Type, G S) (waits : Bool) (τ' : σ) : Rules (Agenda G σ) ω ε := fun S b =>
  match b.goals with
  | [] => .split []
  | _ :: K => cond waits (.split [.inr ⟨K.map (rename some), τ'⟩,
      .inr ⟨f (Option S) :: K.map (rename some), b.store⟩]) (.next ⟨K, τ'⟩)

variable {f : ∀ S : Type, G S} (closed : ∀ {S T : Type} (g : S → T), rename g (f S) = f T)

include closed

theorem answering_natural (waits : Bool) (τ' : σ) :
    (answering (ω := ω) (ε := ε) f waits τ').Natural := by
  rintro S T g ⟨_ | ⟨a, K⟩, τ⟩
  · rfl
  · cases waits with
    | false => rfl
    | true =>
        simp only [answering, rename_agenda, List.map_cons, Bool.cond_true, Move.rename,
          List.map_nil, renameItem_inr, closed, map_some_rename]

theorem answering_nesting (nests : L.Nests uses) (free : ∀ S, uses S (f S) = []) (waits : Bool)
    (τ' : σ) : Nesting (answering (ω := ω) (ε := ε) f waits τ')
      fun j b => Nested j (b.goals.flatMap (uses Height)) where
  below := (nests.rules_nesting []).below
  move := by
    rintro j ⟨_ | ⟨a, K⟩, τ⟩ nested
    · intro b member
      simp at member
    · have later : Nested j (K.flatMap (uses Height)) := by
        rw [List.flatMap_cons] at nested
        exact nested.later
      cases waits with
      | false => exact later
      | true =>
          intro b member after
          rcases List.mem_cons.mp member with same | member
          · obtain rfl := Sum.inr.inj same
            change Nested (j + after)
              (((K.map (rename some)).map (rename (heights.inSplit j))).flatMap (uses Height))
            rw [inSplit_some]
            exact later.mono (Nat.le_add_right ..)
          · obtain rfl := Sum.inr.inj (List.mem_singleton.mp member)
            change Nested (j + after) ((rename (heights.inSplit j) (f (Option Height)) ::
              (K.map (rename some)).map (rename (heights.inSplit j))).flatMap (uses Height))
            rw [inSplit_some, closed, List.flatMap_cons, free, List.nil_append]
            exact later.mono (Nat.le_add_right ..)

/-- This move, wherever the goal is. -/
theorem step_answering {T S : Type} (N : Naming T S) (waits : Bool) (τ τ' : σ) (t : T) (a : G S)
    (K : List (G S)) (rest : List (T × (ω ⊕ Agenda G σ S))) (found : List ω) (raised : Option ε) :
    step N (fun _ => answering f waits τ') ⟨found, (t, .inr ⟨a :: K, τ⟩) :: rest, raised⟩ =
      ⟨found, cond waits [(N.child t 0 1, .inr ⟨K, τ'⟩), (N.child t 1 0, .inr ⟨f S :: K, τ⟩)]
        [(t, .inr ⟨K, τ'⟩)] ++ rest, raised⟩ := by
  have back : ∀ l : List (G S), (l.map (rename some)).map (rename (N.inSplit t)) = l := fun l => by
    rw [map_rename_rename]
    exact map_rename_id l
  cases waits with
  | false => rfl
  | true =>
      have first : rename (N.inSplit t) (⟨K.map (rename some), τ'⟩ : Agenda G σ (Option S)) =
          ⟨K, τ'⟩ := by
        rw [rename_agenda, back]
      have second : rename (N.inSplit t)
          (⟨f (Option S) :: K.map (rename some), τ⟩ : Agenda G σ (Option S)) = ⟨f S :: K, τ⟩ := by
        rw [rename_agenda, List.map_cons, back, closed]
      exact congrArg₂ (fun b b' => (⟨found, (N.child t 0 1, .inr b) :: (N.child t 1 0, .inr b') ::
        rest, raised⟩ : Progress T ω (Agenda G σ S) ε)) first second

/-- **An answer in the place of a goal looks the same over the tree and on a stack**, if the goal did. -/
theorem answer_looks (nests : L.Nests uses) (free : ∀ S, uses S (f S) = []) (waits : Bool)
    {τ : σ} (τ' : σ) {found : List ω} {raised : Option ε} {u : List ℕ} {a : G (List ℕ)}
    {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω} {j : ℕ} {a' : G Height}
    {K' : List (G Height)} {rest' : List (ℕ × (ω ⊕ Agenda G σ Height))}
    (apart : Apart ((u, .inr ⟨a :: K, τ⟩) :: rest))
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
      ((j, .inr ⟨a' :: K', τ⟩) :: rest'))
    (looks : addresses.view ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩ =
      heights.view ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩) :
    Apart (answerWith u waits ⟨K, τ'⟩ ⟨f _ :: K, τ⟩ ++ rest) ∧
      Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
        (answerOn j waits ⟨K', τ'⟩ ⟨f _ :: K', τ⟩ ++ rest') ∧
        addresses.view ⟨found, answerWith u waits ⟨K, τ'⟩ ⟨f _ :: K, τ⟩ ++ rest, raised⟩ =
          heights.view ⟨found, answerOn j waits ⟨K', τ'⟩ ⟨f _ :: K', τ⟩ ++ rest', raised⟩ := by
  have all := step_looks (other := fun _ => answering f waits τ')
    (fun _ => answering_natural closed waits τ')
    (fun _ => answering_nesting closed nests free waits τ')
    (x := ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩)
    (y := ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩) apart stacked looks
  rw [step_answering closed addresses waits τ τ' u a K rest found raised,
    step_answering closed heights waits τ τ' j a' K' rest' found raised] at all
  exact all

/-- **On a stack, too, an answer may come in the place of a goal.** A state of the search over the tree
and a state of the search on a stack look the same (`looks`), and the same goal comes next. If over
the tree `n` steps are saved by the answer, and the branch that fails beside it if `waits`, then so it
is on the stack, where that branch takes the place of the goal and the answer goes on above it. There
the other goals ask whether the stack is higher than it was at some moment. -/
theorem GoalLanguage.answer_on_a_stack (natural : L.Natural) (nests : L.Nests uses)
    (questions : asks.Nests uses) (free : ∀ S, uses S (f S) = []) (look : ω → ω') {n : ℕ}
    {waits : Bool} {τ τ' : σ} {found : List ω} {raised : Option ε} {u : List ℕ} {a : G (List ℕ)}
    {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω} {j : ℕ} {a' : G Height}
    {K' : List (G Height)} {rest' : List (ℕ × (ω ⊕ Agenda G σ Height))}
    (apart : Apart ((u, .inr ⟨a :: K, τ⟩) :: rest))
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
      ((j, .inr ⟨a' :: K', τ⟩) :: rest'))
    (looks : addresses.view ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩ =
      heights.view ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩)
    (saves : ((askingTree (asks.agenda σ) L.rules).watch (shownAs look)).Saves n
      ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩
      ⟨found, answerWith u waits ⟨K, τ'⟩ ⟨f _ :: K, τ⟩ ++ rest, raised⟩) :
    ((askingMachine heights (asks.agenda σ) L.rules).watch (shownAs look)).Saves n
      ⟨found, (j, .inr ⟨a' :: K', τ⟩) :: rest', raised⟩
      ⟨found, answerOn j waits ⟨K', τ'⟩ ⟨f _ :: K', τ⟩ ++ rest', raised⟩ :=
  let ⟨apart', stacked', looks'⟩ := answer_looks closed nests free waits τ' apart stacked looks
  saves_on_heights natural.rules nests.rules_nesting
    (fun nested asked => questions.agenda nested asked) look apart apart' stacked stacked' looks
      looks' saves

omit closed

/-! ### An answer before a commitment -/

/-- The answer `τ'` of a goal, and the commitment that comes after the goal, made at once, as one move.
`scope` says to which scope a goal commits. -/
def committing (scope : ∀ S : Type, G S → Option S) (τ' : σ) : Rules (Agenda G σ) ω ε := fun S b =>
  match b.goals with
  | _ :: c :: K =>
      match scope S c with
      | some s => .commit s ⟨K, τ'⟩
      | none => .split []
  | _ => .split []

variable {scope : ∀ S : Type, G S → Option S}
  (scopes : ∀ {S T : Type} (g : S → T) (a : G S), scope T (rename g a) = (scope S a).map g)

include scopes

theorem committing_natural (τ' : σ) :
    (committing (ω := ω) (ε := ε) scope τ').Natural := by
  rintro S T g ⟨_ | ⟨a, _ | ⟨c, K⟩⟩, τ⟩
  · rfl
  · rfl
  · simp only [committing, rename_agenda, List.map_cons, scopes]
    cases scope S c with
    | none => rfl
    | some s => rfl

omit scopes in
theorem committing_nesting (nests : L.Nests uses)
    (arrows : ∀ {j : ℕ} {a : G Height} {s : Height} {rest : List (Use Height)},
      scope Height a = some s → Nested j (uses Height a ++ rest) → Nested (heights.kept j s) rest)
    (τ' : σ) : Nesting (committing (ω := ω) (ε := ε) scope τ')
      fun j b => Nested j (b.goals.flatMap (uses Height)) where
  below := (nests.rules_nesting []).below
  move := by
    rintro j ⟨_ | ⟨a, _ | ⟨c, K⟩⟩, τ⟩ nested
    · intro b member
      simp at member
    · intro b member
      simp at member
    · simp only [committing]
      cases here : scope Height c with
      | none =>
          intro b member
          simp at member
      | some s =>
          rw [List.flatMap_cons, List.flatMap_cons] at nested
          exact arrows here nested.later

/-- **A commitment made at once looks the same over the tree and on a stack**, if the goals did. -/
theorem commitment_looks (nests : L.Nests uses)
    (arrows : ∀ {j : ℕ} {a : G Height} {s : Height} {rest : List (Use Height)},
      scope Height a = some s → Nested j (uses Height a ++ rest) → Nested (heights.kept j s) rest)
    {τ : σ} (τ' : σ) {found : List ω} {raised : Option ε} {u s : List ℕ} {a c : G (List ℕ)}
    {K : List (G (List ℕ))} {rest : Waiting (Agenda G σ) ω} {j : ℕ} {s' : Height} {a' c' : G Height}
    {K' : List (G Height)} {rest' : List (ℕ × (ω ⊕ Agenda G σ Height))}
    (here : scope _ c = some s) (there : scope _ c' = some s')
    (apart : Apart ((u, .inr ⟨a :: c :: K, τ⟩) :: rest))
    (stacked : Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
      ((j, .inr ⟨a' :: c' :: K', τ⟩) :: rest'))
    (looks : addresses.view ⟨found, (u, .inr ⟨a :: c :: K, τ⟩) :: rest, raised⟩ =
      heights.view ⟨found, (j, .inr ⟨a' :: c' :: K', τ⟩) :: rest', raised⟩) :
    Apart ((u, .inr ⟨K, τ'⟩) :: rest.filter fun e => !addresses.covers s e.1) ∧
      Stacked (fun j b => Nested j (b.goals.flatMap (uses Height)))
        ((heights.kept j s', .inr ⟨K', τ'⟩) :: rest'.filter fun e => !heights.covers s' e.1) ∧
        addresses.view ⟨found, (u, .inr ⟨K, τ'⟩) :: rest.filter fun e => !addresses.covers s e.1,
            raised⟩ =
          heights.view ⟨found, (heights.kept j s', .inr ⟨K', τ'⟩) ::
            rest'.filter fun e => !heights.covers s' e.1, raised⟩ := by
  have all := step_looks (other := fun _ => committing scope τ')
    (fun _ => committing_natural scopes τ') (fun _ => committing_nesting nests arrows τ')
    (x := ⟨found, (u, .inr ⟨a :: c :: K, τ⟩) :: rest, raised⟩)
    (y := ⟨found, (j, .inr ⟨a' :: c' :: K', τ⟩) :: rest', raised⟩) apart stacked looks
  simp only [step, committing, here, there, Naming.act] at all
  exact all

end Stacks

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms InnerSteps.asked
#print axioms answer_among_others
#print axioms nothing_among_others
#print axioms GoalLanguage.on_a_stack
#print axioms GoalLanguage.answer_on_a_stack
#print axioms commitment_looks

end Axioms
