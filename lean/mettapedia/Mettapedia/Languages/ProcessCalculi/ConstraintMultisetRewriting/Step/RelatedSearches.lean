module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalLanguages
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchCongruence

/-!
# Searches that differ only in how they hold their data

Two searches may hold their data in different ways. The variables of the one are bound the other way
round, its numbers have no cell, or it has the plain result of a call where the other has everything
that the call has left behind. If this makes no difference to any goal that stands alone, it makes
none to the search. This module says so once, for any relation between the data of the two.

## The idea

A search does three things with the branches that wait: it puts them in order, it gives their scopes
other names, and it forgets some of them. It looks into none. So whatever relation there is between
the branches of two searches, if each move keeps it, each step of the search keeps it.

A list of goals does nothing with a goal either, but to do it when its turn comes. So if each goal
keeps the relation when it stands alone, each move keeps it.

What two goals have to do with each other depends on the stores: two terms stand for each other as
long as the two stores give them the same values. The stores have more and more in common while the
search goes on, with every new variable and every result; so the relation of goals has an index that
says what the stores have in common, and may only grow (`GoalLanguage.Related`). What is related
stays related.

## What is proved

* `RelatedRules.step`: related searches make related steps.
* `RelatedRules.goesOnFor`: so each goes on for the other, step for step, for everybody who sees no
  difference between related answers: the same answers in the same order and number, the same end,
  the same time.
* `RelatedRules.run`: they look the same at every step also to somebody who sees more than the
  answers, such as which branches wait, and in which scopes.
* `GoalLanguage.Related.rules`: goals that keep a relation when they stand alone, keep it in every
  list of goals, whatever comes after them, also where a goal that waits catches an error.
* `RelatedRules.kept`: branches that are related to themselves stay so. This is how a search keeps
  its terms in order, too: a relation that holds only between things that are well made says of a
  thing that is related to itself that it is well made.

## What is not covered

Branches that stand for several others, or for none, and moves that take several steps: these are
simulations (`BranchSimulation`). A relation is their special case in which one branch stands for
one, and one step for one; but it goes both ways, and the answers may differ.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## Related searches -/

section Searches

variable {B B' : Type → Type} {α α' ω ε S T : Type}

/-- **Two moves are related** if they are of one kind and what they go on with is related. `A`
relates answers, and `R` branches, whatever the names of their scopes are. -/
inductive Move.Related (A : α → α' → Prop) (R : ∀ S : Type, B S → B' S → Prop) {S : Type} :
    Move B α ε S → Move B' α' ε S → Prop
  | answer {a : α} {a' : α'} : A a a' → Move.Related A R (.answer a) (.answer a')
  | next {b : B S} {b' : B' S} : R S b b' → Move.Related A R (.next b) (.next b')
  | split {xs : List (α ⊕ B (Option S))} {xs' : List (α' ⊕ B' (Option S))} :
      List.Forall₂ (Sum.LiftRel A (R (Option S))) xs xs' →
        Move.Related A R (.split xs) (.split xs')
  | fork {b₁ : B (Inside S)} {b₂ : B S} {b₁' : B' (Inside S)} {b₂' : B' S} :
      R (Inside S) b₁ b₁' → R S b₂ b₂' → Move.Related A R (.fork b₁ b₂) (.fork b₁' b₂')
  | commit {s : S} {b : B S} {b' : B' S} :
      R S b b' → Move.Related A R (.commit s b) (.commit s b')
  | raise {e : ε} : Move.Related A R (.raise e) (.raise e)

/-- **Two searches are related** if they have found related answers, and what waits is related one
by one, where each branch sees the same of what waits below it. -/
structure Seen.Related (A : α → α' → Prop) (R : ∀ S : Type, B S → B' S → Prop) (v : Seen B α ε)
    (v' : Seen B' α' ε) : Prop where
  found : List.Forall₂ A v.found v'.found
  waiting : List.Forall₂ (Sum.LiftRel A (R Cover)) v.waiting v'.waiting
  raised : v.raised = v'.raised

variable [Scoped B] [Scoped B']

/-- **A relation between the branches of two searches that every move keeps**, and that does not
depend on the names of scopes. It is enough to look at scopes as what they cover. -/
structure RelatedRules (A : α → α' → Prop) (R : ∀ S : Type, B S → B' S → Prop)
    (rules : List α → Rules B α ε) (rules' : List α' → Rules B' α' ε) : Prop where
  renamed : ∀ {S T : Type} (f : S → T) {b : B S} {b' : B' S}, R S b b' →
    R T (rename f b) (rename f b')
  move : ∀ {found : List α} {found' : List α'} {b : B Cover} {b' : B' Cover},
    List.Forall₂ A found found' → R Cover b b' →
      (rules found Cover b).Related A R (rules' found' Cover b')

variable {A : α → α' → Prop} {R : ∀ S : Type, B S → B' S → Prop} {rules : List α → Rules B α ε}
  {rules' : List α' → Rules B' α' ε}

section Steps

variable (renamed : ∀ {S T : Type} (f : S → T) {b : B S} {b' : B' S}, R S b b' →
  R T (rename f b) (rename f b'))

include renamed

theorem renameItem_related (f : S → T) {x : α ⊕ B S} {x' : α' ⊕ B' S}
    (same : Sum.LiftRel A (R S) x x') :
    Sum.LiftRel A (R T) (renameItem f x) (renameItem f x') := by
  cases same with
  | inl same => exact .inl same
  | inr same => exact .inr (renamed f same)

theorem splitSeen_related (n : ℕ) {xs : List (α ⊕ B (Option Cover))}
    {xs' : List (α' ⊕ B' (Option Cover))}
    (same : List.Forall₂ (Sum.LiftRel A (R (Option Cover))) xs xs') :
    List.Forall₂ (Sum.LiftRel A (R Cover)) (splitSeen n xs) (splitSeen n xs') := by
  induction same with
  | nil => exact .nil
  | cons first rest ih =>
      simp only [splitSeen, rest.length_eq]
      exact .cons (renameItem_related renamed _ first) ih

theorem strikeWaiting_related {xs : List (α ⊕ B Cover)} {xs' : List (α' ⊕ B' Cover)}
    (same : List.Forall₂ (Sum.LiftRel A (R Cover)) xs xs') (marks : List Bool) :
    List.Forall₂ (Sum.LiftRel A (R Cover)) (strikeWaiting marks xs) (strikeWaiting marks xs') := by
  induction same generalizing marks with
  | nil => rcases marks with _ | ⟨_ | _, _⟩ <;> exact .nil
  | cons first rest ih =>
      rcases marks with _ | ⟨_ | _, marks⟩
      · exact .cons first rest
      · exact .cons (renameItem_related renamed _ first) (ih marks)
      · exact ih marks

/-- What related moves make of related searches is related. -/
theorem act_related {found : List α} {found' : List α'} {raised : Option ε}
    {rest : List (α ⊕ B Cover)} {rest' : List (α' ⊕ B' Cover)}
    (answers : List.Forall₂ A found found')
    (waiting : List.Forall₂ (Sum.LiftRel A (R Cover)) rest rest') {m : Move B α ε Cover}
    {m' : Move B' α' ε Cover} (moves : m.Related A R m') :
    (Seen.act found raised rest m).Related A R (Seen.act found' raised rest' m') := by
  cases moves with
  | answer same => exact ⟨List.rel_append answers (.cons same .nil), waiting, rfl⟩
  | next same => exact ⟨answers, .cons (.inr same) waiting, rfl⟩
  | split same =>
      refine ⟨answers, ?_, rfl⟩
      simp only [Seen.act, waiting.length_eq]
      exact List.rel_append (splitSeen_related renamed _ same) waiting
  | fork first second =>
      refine ⟨answers, ?_, rfl⟩
      simp only [Seen.act, waiting.length_eq]
      exact .cons (.inr (renamed _ first)) (.cons (.inr second) waiting)
  | commit same =>
      exact ⟨answers, .cons (.inr (renamed _ same)) (strikeWaiting_related renamed waiting _), rfl⟩
  | raise => exact ⟨answers, .nil, rfl⟩

/-- Branches that wait at the same places and are related there, are related in the view. -/
theorem viewPending_related (N : Naming T S) {l : List (T × (α ⊕ B S))}
    {l' : List (T × (α' ⊕ B' S))}
    (same : List.Forall₂ (fun e e' => e.1 = e'.1 ∧ Sum.LiftRel A (R S) e.2 e'.2) l l') :
    l.map Prod.fst = l'.map Prod.fst ∧
      List.Forall₂ (Sum.LiftRel A (R Cover)) (N.viewPending l) (N.viewPending l') := by
  induction same with
  | nil => exact ⟨rfl, .nil⟩
  | @cons e e' l l' first _ ih =>
      obtain ⟨t, x⟩ := e
      obtain ⟨t', x'⟩ := e'
      obtain ⟨place, same⟩ := first
      dsimp only at place same
      subst place
      refine ⟨by rw [List.map_cons, List.map_cons, ih.1], ?_⟩
      simp only [Naming.viewPending, ih.1]
      exact .cons (renameItem_related renamed _ same) ih.2

end Steps

/-- **Related searches make related steps.** -/
theorem RelatedRules.step (rel : RelatedRules A R rules rules') {v : Seen B α ε} {v' : Seen B' α' ε}
    (same : v.Related A R v') : (viewStep rules v).Related A R (viewStep rules' v') := by
  obtain ⟨found, waiting, raised⟩ := v
  obtain ⟨found', waiting', raised'⟩ := v'
  obtain ⟨answers, waits, errors⟩ := same
  dsimp only at answers waits errors
  subst errors
  cases waits with
  | nil => exact ⟨answers, .nil, rfl⟩
  | cons first rest =>
      cases first with
      | inl same => exact ⟨List.rel_append answers (.cons same .nil), rest, rfl⟩
      | inr same => exact act_related rel.renamed answers rest (rel.move answers same)

/-! ### What can be seen of the answers -/

/-- What somebody sees who sees only `f` of each answer. -/
abbrev shownAs (f : α → ω) (shown : List α × Option ε) : List ω × Option ε :=
  (shown.1.map f, shown.2)

theorem map_eq_of_related {f : α → ω} {f' : α' → ω} (agree : ∀ a a', A a a' → f a = f' a')
    {l : List α} {l' : List α'} (same : List.Forall₂ A l l') : l.map f = l'.map f' := by
  induction same with
  | nil => rfl
  | cons first _ ih => rw [List.map_cons, List.map_cons, agree _ _ first, ih]

/-- **A relation is a simulation**, step for step, for everybody who sees no difference between
related answers. -/
theorem RelatedRules.simulates (rel : RelatedRules A R rules rules') {f : α → ω} {f' : α' → ω}
    (agree : ∀ a a', A a a' → f a = f' a') :
    Simulates ((searchMachine rules).watch (shownAs f)) ((searchMachine rules').watch (shownAs f'))
      1 fun _ v v' => v.Related A R v' where
  seen := fun same => Prod.ext (map_eq_of_related agree same.found) same.raised
  next := by
    rintro k ⟨found, _ | ⟨x, rest⟩, raised⟩ ⟨found', waiting', raised'⟩ v₁ same one
    · cases one
    · obtain rfl : viewStep rules ⟨found, x :: rest, raised⟩ = v₁ := Option.some.inj one
      have waits := same.waiting
      dsimp only at waits
      cases waits with
      | cons first others =>
          exact ⟨1, _, k, (Machine.run_one ..).trans rfl, rel.step same, by omega⟩
  stop := by
    rintro k ⟨found, _ | ⟨x, rest⟩, raised⟩ ⟨found', waiting', raised'⟩ same stopped
    · have waits := same.waiting
      dsimp only at waits
      cases waits
      exact ⟨0, _, rfl, rfl, rfl⟩
    · cases stopped

/-- **Related searches go on for each other**, wherever in the tree their branches wait. -/
theorem RelatedRules.goesOnFor (rel : RelatedRules A R rules rules') {f : α → ω} {f' : α' → ω}
    (agree : ∀ a a', A a a' → f a = f' a') (natural : ∀ found, (rules found).Natural)
    (natural' : ∀ found, (rules' found).Natural) {x : Progress (List ℕ) α (B (List ℕ)) ε}
    {y : Progress (List ℕ) α' (B' (List ℕ)) ε} (apart : Apart x.pending) (apart' : Apart y.pending)
    (same : (addresses.view x).Related A R (addresses.view y)) :
    GoesOnFor ((treeMachine rules).watch (shownAs f)) ((treeMachine rules').watch (shownAs f')) 1 0
      x y :=
  (((progress_simulates_search addresses_lawful natural (addresses_keep natural)).goesOnFor
    (k := 0) ⟨apart, rfl⟩).watch _).trans
      (((rel.simulates agree).goesOnFor (k := 0) same).trans
        (((search_simulates_progress addresses_lawful natural' (addresses_keep natural')).goesOnFor
          (k := 0) ⟨apart', rfl⟩).watch _))

/-- **Related searches stay related at every step**, in all that there is but names and data: they
have found answers that stand for each other, branches wait in the same order that stand for each
other, and each scope covers the same of them. -/
theorem RelatedRules.run (rel : RelatedRules A R rules rules')
    (natural : ∀ found, (rules found).Natural) (natural' : ∀ found, (rules' found).Natural) {n : ℕ}
    {x x₁ : Progress (List ℕ) α (B (List ℕ)) ε} {y : Progress (List ℕ) α' (B' (List ℕ)) ε}
    (apart : Apart x.pending) (apart' : Apart y.pending)
    (same : (addresses.view x).Related A R (addresses.view y))
    (ran : (treeMachine rules).run n x = some x₁) :
    ∃ y₁, (treeMachine rules').run n y = some y₁ ∧
      (addresses.view x₁).Related A R (addresses.view y₁) := by
  induction n generalizing x y with
  | zero =>
      obtain rfl := Option.some.inj ran
      exact ⟨y, rfl, same⟩
  | succ n ih =>
      obtain ⟨x₂, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨found, pending, raised⟩ := x
      obtain ⟨found', pending', raised'⟩ := y
      rcases pending with _ | ⟨e, pending⟩
      · cases one
      · rcases pending' with _ | ⟨e', pending'⟩
        · have waits := same.waiting.length_eq
          simp [Naming.view, Naming.viewPending] at waits
        · obtain rfl := Option.some.inj one
          have keep := addresses_keep natural
          have keep' := addresses_keep natural'
          have stepped := rel.step same
          rw [← view_step addresses_lawful natural _ (keep.fits _ apart),
            ← view_step addresses_lawful natural' _ (keep'.fits _ apart')] at stepped
          exact ih (keep.step _ apart) (keep'.step _ apart') stepped rest

/-! ### What is related to itself -/

omit [Scoped B] in
/-- If a move is related to itself, it goes on only with branches that are. -/
theorem Move.Related.all {A : α → α → Prop} {R : ∀ S : Type, B S → B S → Prop}
    {P : ∀ {S : Type}, B S → Prop} (holds : ∀ {S : Type} {b : B S}, R S b b → P b)
    {m : Move B α ε S} (same : m.Related A R m) : m.All P := by
  cases m with
  | answer a => exact trivial
  | raise e => exact trivial
  | next b =>
      cases same with
      | next same => exact holds same
  | commit s b =>
      cases same with
      | commit same => exact holds same
  | fork b₁ b₂ =>
      cases same with
      | fork first second => exact ⟨holds first, holds second⟩
  | split xs =>
      cases same with
      | split same =>
          intro b member
          cases List.forall₂_same.mp same _ member with
          | inr same => exact holds same

/-- **A property that every move keeps, and that is blind to the names of scopes, is kept by every
step of a search**, whatever the naming is. -/
theorem all_step {P : ∀ {S : Type}, B S → Prop}
    (rename_iff : ∀ {S T : Type} (f : S → T) (b : B S), P (rename f b) ↔ P b) (N : Naming T S)
    (c : Progress T α (B S) ε) (move : ∀ b, P b → (rules c.found S b).All P)
    (all : ∀ t b, (t, .inr b) ∈ c.pending → P b) :
    ∀ t b, (t, .inr b) ∈ (Commitment.step N rules c).pending → P b := by
  obtain ⟨found, pending, raised⟩ := c
  rcases pending with _ | ⟨⟨t, a | b⟩, rest⟩
  · exact all
  · exact fun u b member => all u b (List.mem_cons_of_mem _ member)
  · have others : ∀ u b, (u, .inr b) ∈ rest → P b := fun u b member =>
      all u b (List.mem_cons_of_mem _ member)
    have kept := move b (all t b (List.mem_cons_self ..))
    dsimp only at kept
    simp only [Commitment.step]
    cases shape : rules found S b with
    | answer a => exact others
    | raise e => simp [Naming.act]
    | next b' =>
        rw [shape] at kept
        intro u c member
        rcases List.mem_cons.mp member with same | member
        · obtain ⟨-, same⟩ := Prod.mk.inj same
          exact Sum.inr.inj same ▸ kept
        · exact others u c member
    | split xs =>
        rw [shape] at kept
        intro u c member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨_, _, x, inside, _, _, same⟩ := mem_place member
          obtain ⟨-, same⟩ := Prod.mk.inj same
          cases x with
          | inl a => cases same
          | inr b' =>
              obtain rfl := Sum.inr.inj same
              exact (rename_iff _ _).mpr (kept b' inside)
        · exact others u c member
    | fork b₁ b₂ =>
        rw [shape] at kept
        intro u c member
        rcases List.mem_cons.mp member with same | member
        · obtain ⟨-, same⟩ := Prod.mk.inj same
          obtain rfl := Sum.inr.inj same
          exact (rename_iff _ _).mpr kept.1
        · rcases List.mem_cons.mp member with same | member
          · obtain ⟨-, same⟩ := Prod.mk.inj same
            exact Sum.inr.inj same ▸ kept.2
          · exact others u c member
    | commit s b' =>
        rw [shape] at kept
        intro u c member
        rcases List.mem_cons.mp member with same | member
        · obtain ⟨-, same⟩ := Prod.mk.inj same
          exact Sum.inr.inj same ▸ kept
        · exact others u c (List.mem_filter.mp member).1

omit [Scoped B'] in
/-- **A branch that is related to itself goes on only with branches that are**, under any names of
scopes. The answers have to be related to themselves, and names must not count (`rename_iff`). -/
theorem RelatedRules.goes_on_with {A : α → α → Prop} {R : ∀ S : Type, B S → B S → Prop}
    (rel : RelatedRules A R rules rules) (answers : ∀ a, A a a)
    (rename_iff : ∀ {S T : Type} (f : S → T) (b : B S),
      R T (rename f b) (rename f b) ↔ R S b b)
    (natural : ∀ found, (rules found).Natural) (found : List α) {b : B S} (holds : R S b b) :
    (rules found S b).All fun {S} b => R S b b := by
  have cover : (rules found Cover (rename (fun _ => (true, [])) b)).Related A R
      (rules found Cover (rename (fun _ => (true, [])) b)) :=
    rel.move (List.forall₂_same.mpr fun a _ => answers a) ((rename_iff _ b).mpr holds)
  have all := cover.all (P := fun {S} b => R S b b) fun same => same
  rw [natural found _ _ _ b] at all
  cases shape : rules found S b with
  | answer a => exact trivial
  | raise e => exact trivial
  | next b' =>
      rw [shape] at all
      exact (rename_iff _ _).mp all
  | commit s b' =>
      rw [shape] at all
      exact (rename_iff _ _).mp all
  | fork b₁ b₂ =>
      rw [shape] at all
      exact ⟨(rename_iff _ _).mp all.1, (rename_iff _ _).mp all.2⟩
  | split xs =>
      rw [shape] at all
      exact fun b' member => (rename_iff _ _).mp (all _ (List.mem_map_of_mem member))

omit [Scoped B'] in
/-- **What is related to itself stays so**, in every branch that waits. -/
theorem RelatedRules.kept {A : α → α → Prop} {R : ∀ S : Type, B S → B S → Prop}
    (rel : RelatedRules A R rules rules) (answers : ∀ a, A a a)
    (rename_iff : ∀ {S T : Type} (f : S → T) (b : B S),
      R T (rename f b) (rename f b) ↔ R S b b)
    (natural : ∀ found, (rules found).Natural) :
    (treeMachine rules).Keeps fun c =>
      Apart c.pending ∧ ∀ u b, (u, .inr b) ∈ c.pending → R (List ℕ) b b := by
  rintro c c' ⟨apart, all⟩ one
  obtain rfl := progressMachine_next one
  exact ⟨(addresses_keep natural).step c apart, all_step (P := fun {S} b => R S b b) rename_iff
    addresses c (fun _ holds => rel.goes_on_with answers rename_iff natural c.found holds) all⟩

end Searches

/-! ## Goals that keep a relation -/

section Goals

variable {G G' : Type → Type} {σ σ' ω ω' ε : Type} {I : Type*} [Preorder I]

/-- **Two lists of goals are related**, with the stores in which they run, if the stores have
something in common, and by this the goals are related one by one. -/
def Agenda.Related (Stores : I → σ → σ' → Prop) (Goals : I → ∀ S : Type, G S → G' S → Prop)
    (S : Type) (b : Agenda G σ S) (b' : Agenda G' σ' S) : Prop :=
  ∃ i, Stores i b.store b'.store ∧ List.Forall₂ (Goals i S) b.goals b'.goals

/-- The same, where the stores have not less in common than `i`. -/
def Agenda.RelatedFrom (Stores : I → σ → σ' → Prop) (Goals : I → ∀ S : Type, G S → G' S → Prop)
    (i : I) (S : Type) (b : Agenda G σ S) (b' : Agenda G' σ' S) : Prop :=
  ∃ j, i ≤ j ∧ Stores j b.store b'.store ∧ List.Forall₂ (Goals j S) b.goals b'.goals

variable [Scoped G] [Scoped G']

/-- **A relation that every goal keeps when it stands alone.** `Stores i τ τ'`: the two stores have
`i` in common. `Goals i S a a'`: with this in common, the two goals stand for each other. `A`
relates what is shown.

* `later`: goals that are related stay so when the stores have more in common.
* `act`: related goals, in related stores, and after related answers, make related moves, and the
  stores have not less in common then.
* `catches`: two related goals catch the same errors, and go on in the same way. -/
structure GoalLanguage.Related (A : ω → ω' → Prop) (Stores : I → σ → σ' → Prop)
    (Goals : I → ∀ S : Type, G S → G' S → Prop) (L : GoalLanguage G σ ω ε)
    (L' : GoalLanguage G' σ' ω' ε) : Prop where
  renamed : ∀ {i : I} {S T : Type} (f : S → T) {a : G S} {a' : G' S}, Goals i S a a' →
    Goals i T (rename f a) (rename f a')
  later : ∀ {i j : I}, i ≤ j → ∀ {S : Type} {a : G S} {a' : G' S}, Goals i S a a' → Goals j S a a'
  answer : ∀ {i : I} {τ : σ} {τ' : σ'}, Stores i τ τ' → A (L.answer τ) (L'.answer τ')
  act : ∀ {found : List ω} {found' : List ω'} {i : I} {S : Type} {a : G S} {a' : G' S} {τ : σ}
    {τ' : σ'}, List.Forall₂ A found found' → Stores i τ τ' → Goals i S a a' →
      (L.act found S a τ).Related A (Agenda.RelatedFrom Stores Goals i) (L'.act found' S a' τ')
  catches : ∀ {i : I} {S : Type} {a : G S} {a' : G' S} (e : ε), Goals i S a a' →
    Option.Rel (fun r r' => r.1 = r'.1 ∧ Agenda.RelatedFrom Stores Goals i S r.2 r'.2)
      (L.catches S e a) (L'.catches S e a')

namespace GoalLanguage.Related

variable {A : ω → ω' → Prop} {Stores : I → σ → σ' → Prop}
  {Goals : I → ∀ S : Type, G S → G' S → Prop} {L : GoalLanguage G σ ω ε}
  {L' : GoalLanguage G' σ' ω' ε} {i : I} {S : Type} {K : List (G S)} {K' : List (G' S)}

theorem andThen (rel : Related A Stores Goals L L') {b : Agenda G σ S} {b' : Agenda G' σ' S}
    (same : Agenda.RelatedFrom Stores Goals i S b b') (goals : List.Forall₂ (Goals i S) K K') :
    Agenda.RelatedFrom Stores Goals i S (b.andThen K) (b'.andThen K') :=
  let ⟨j, more, stores, first⟩ := same
  ⟨j, more, stores, List.rel_append first (goals.imp fun _ _ => rel.later more)⟩

theorem unwind (rel : Related A Stores Goals L L') (goals : List.Forall₂ (Goals i S) K K')
    (e : ε) :
    Option.Rel (fun r r' => r.1 = r'.1 ∧ Agenda.RelatedFrom Stores Goals i S r.2 r'.2)
      (L.unwind e K) (L'.unwind e K') := by
  induction goals with
  | nil => exact .none
  | @cons a a' K K' first rest ih =>
      have here := rel.catches e first
      simp only [GoalLanguage.unwind]
      generalize L.catches S e a = c at here ⊢
      generalize L'.catches S e a' = c' at here ⊢
      cases here with
      | none => exact ih
      | @some r r' same =>
          obtain ⟨s, b⟩ := r
          obtain ⟨s', b'⟩ := r'
          exact .some ⟨same.1, rel.andThen same.2 rest⟩

/-- Related moves stay related when related goals come after them. -/
theorem moves (rel : Related A Stores Goals L L') (goals : List.Forall₂ (Goals i S) K K')
    {m : Move (Agenda G σ) ω ε S} {m' : Move (Agenda G' σ') ω' ε S}
    (same : m.Related A (Agenda.RelatedFrom Stores Goals i) m') :
    (L.andThen K m).Related A (Agenda.Related Stores Goals) (L'.andThen K' m') := by
  have forget : ∀ {T : Type} {b : Agenda G σ T} {b' : Agenda G' σ' T},
      Agenda.RelatedFrom Stores Goals i T b b' → Agenda.Related Stores Goals T b b' :=
    fun ⟨j, _, both⟩ => ⟨j, both⟩
  have under : ∀ {T : Type} (f : S → T),
      List.Forall₂ (Goals i T) (K.map (rename f)) (K'.map (rename f)) := fun f =>
    List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (goals.imp fun _ _ => rel.renamed f))
  cases same with
  | answer same => exact .answer same
  | next same => exact .next (forget (rel.andThen same goals))
  | commit same => exact .commit (forget (rel.andThen same goals))
  | fork first second =>
      exact .fork (forget (rel.andThen first (under _))) (forget (rel.andThen second goals))
  | split same =>
      refine .split (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (same.imp fun x x' same => ?_)))
      cases same with
      | inl same => exact .inl same
      | inr same => exact .inr (forget (rel.andThen same (under _)))
  | @raise e =>
      have here := rel.unwind goals e
      simp only [GoalLanguage.andThen]
      generalize L.unwind e K = c at here ⊢
      generalize L'.unwind e K' = c' at here ⊢
      cases here with
      | none => exact .raise
      | @some r r' same =>
          obtain ⟨s, b⟩ := r
          obtain ⟨s', b'⟩ := r'
          obtain ⟨scope, same⟩ := same
          dsimp only at scope same
          subst scope
          exact .commit (forget same)

/-- **What every goal keeps when it stands alone, the search keeps.** -/
theorem rules (rel : Related A Stores Goals L L') :
    RelatedRules A (Agenda.Related Stores Goals) L.rules L'.rules where
  renamed := by
    rintro S T f b b' ⟨i, stores, goals⟩
    exact ⟨i, stores, List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (goals.imp fun _ _ => rel.renamed f))⟩
  move := by
    rintro found found' ⟨goals, τ⟩ ⟨goals', τ'⟩ answers ⟨i, stores, same⟩
    dsimp only at stores same
    cases same with
    | nil => exact .split (.cons (.inl (rel.answer stores)) .nil)
    | cons first rest => exact rel.moves rest (rel.act answers stores first)

end GoalLanguage.Related

end Goals

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms RelatedRules.step
#print axioms RelatedRules.goesOnFor
#print axioms RelatedRules.kept
#print axioms GoalLanguage.Related.rules

end Axioms
