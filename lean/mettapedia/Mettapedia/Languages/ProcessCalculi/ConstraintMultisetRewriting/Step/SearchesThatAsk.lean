module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.RelatedSearches

/-!
# Searches that ask whether anything waits

Some goals ask whether anything waits. `call_cleanup(G, C)` runs `C` at once if `G` has left no
alternative, and otherwise later. A test for determinism answers yes or no. A prompt offers to look
for more answers. What such a goal does next may change all that comes after it.

This module adds these questions to depth-first search with commitment. A branch asks about a scope
that it names, and goes on in one of two ways (`Questions`). The answer is about the branches that
wait at this moment, besides the one that asks. Where scopes are heights of a stack, the question is
whether the stack is higher than a given height.

## What can be found out by asking

Whether anything waits, and nothing more. Nobody can ask how many branches wait, or what they will
do. So **branches of which nothing will come may be replaced by a single one that fails at once**
(`one_for_all`): from then on the two searches show the same in the same order and number, and have
the same end, whatever the goals ask, and whatever they do with the answers. Branches of which
nothing will come may not be left out altogether, as they may be in a search in which nobody asks
(`Worth.behind`): then the answer to a question may be another one.

## What is proved

* `replace_waiting_asked`: branches that wait may be replaced by others that go on for them whenever
  their turn comes, **if there are some where there were some, and none where there were none**. The
  branches above have to see what is replaced as one, as in a search in which nobody asks
  (`replace_waiting`).
* `one_for_all`: the case above.
* `RelatedRules.asked`: related searches stay related, whatever is asked, if related branches ask
  related questions. So where in the tree the branches wait, and how their data are written, makes no
  difference.
* `asking_on_heights`: a search over the tree and a search on a stack, where scopes are heights, go on
  for each other, whatever is asked. So all of this holds of questions about the height of the stack.
  `saves_on_heights`: what is saved in the one is saved in the other.
* `asking_alike`: the two look the same at every step. `RelatedRules.asking_kept`: what is related to
  itself stays so, whatever is asked.

## What is not covered

Questions about anything but the presence of branches: how many wait, of what kind, or how many
steps were made.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## Questions -/

/-- **Questions.** `ask S b = some (s, yes, no)`: the branch `b` asks whether anything waits in the
scope `s`, besides itself. It goes on as `yes` if something does, and as `no` if nothing does. If
`ask S b = none`, the branch asks nothing and makes its move. Names of scopes are only names. -/
structure Questions (B : Type → Type) [Scoped B] where
  ask : ∀ S : Type, B S → Option (S × B S × B S)
  natural : ∀ {S T : Type} (f : S → T) (b : B S),
    ask T (rename f b) = (ask S b).map fun q => (f q.1, rename f q.2.1, rename f q.2.2)

section Machine

variable {B : Type → Type} [Scoped B] {α ε T S : Type}

/-- Nobody asks. -/
def Questions.none (B : Type → Type) [Scoped B] : Questions B := ⟨fun _ _ => .none, fun _ _ => rfl⟩

/-- A branch asks about a scope that it names, and goes on with scopes that it has named. -/
theorem Questions.names (asks : Questions B) {b yes no : B S} {s : S}
    (asked : asks.ask S b = some (s, yes, no)) :
    Mentions b s ∧ (∀ s', Mentions yes s' → Mentions b s') ∧
      ∀ s', Mentions no s' → Mentions b s' := by
  obtain ⟨c, same⟩ := Scoped.restrict b (Mentions b) fun _ h => h
  have there := asks.natural Subtype.val c
  rw [same, asked] at there
  obtain ⟨⟨u, yes', no'⟩, -, parts⟩ := Option.map_eq_some_iff.mp there.symm
  obtain ⟨rfl, rest⟩ := Prod.mk.inj parts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
  refine ⟨u.2, fun s' named => ?_, fun s' named => ?_⟩
  · obtain ⟨u', -, rfl⟩ := Scoped.mentions_rename named
    exact u'.2
  · obtain ⟨u', -, rfl⟩ := Scoped.mentions_rename named
    exact u'.2

/-- Whichever way the branch goes on. -/
theorem Questions.goes_on (asks : Questions B) {b yes no : B S} {s s' : S} {waits : Bool}
    (asked : asks.ask S b = some (s, yes, no)) (named : Mentions (cond waits yes no) s') :
    Mentions b s' := by
  obtain ⟨-, some_, none_⟩ := asks.names asked
  cases waits with
  | true => exact some_ s' named
  | false => exact none_ s' named

variable (N : Naming T S) (asks : Questions B) (rules : List α → Rules B α ε)

/-- **One step of a search that asks.** The first branch asks, if it has a question, and otherwise
makes its move. -/
def askingStep (c : Progress T α (B S) ε) : Progress T α (B S) ε :=
  match c.pending with
  | (t, .inr b) :: rest =>
      match asks.ask S b with
      | some (s, yes, no) =>
          ⟨c.found, (t, .inr (cond (rest.any fun e => N.covers s e.1) yes no)) :: rest, c.raised⟩
      | .none => step N rules c
  | _ => step N rules c

/-- A search that asks, as a machine. -/
def askingMachine : Machine (Progress T α (B S) ε) (List α × Option ε) where
  next c :=
    match c.pending with
    | [] => .none
    | _ :: _ => some (askingStep N asks rules c)
  seen c := (c.found, c.raised)

variable {N asks rules} {found : List α} {t : T} {b yes no : B S} {s : S}
  {rest : List (T × (α ⊕ B S))} {raised : Option ε}

/-- If nobody asks, this is the search. -/
theorem askingMachine_none : askingMachine N (Questions.none B) rules = progressMachine N rules := by
  refine congrArg (Machine.mk · _) (funext fun c => ?_)
  rcases c with ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩ <;> rfl

theorem asking_question (asked : asks.ask S b = some (s, yes, no)) :
    (askingMachine N asks rules).next ⟨found, (t, .inr b) :: rest, raised⟩ =
      some ⟨found, (t, .inr (cond (rest.any fun e => N.covers s e.1) yes no)) :: rest, raised⟩ := by
  simp only [askingMachine, askingStep, asked]

theorem asking_move (silent : asks.ask S b = .none) :
    (askingMachine N asks rules).next ⟨found, (t, .inr b) :: rest, raised⟩ =
      (progressMachine N rules).next ⟨found, (t, .inr b) :: rest, raised⟩ := by
  simp only [askingMachine, askingStep, silent, progressMachine]

/-- An answer that is found stays found. -/
theorem asking_answers_last (xs : List α) :
    (askingMachine N asks rules).Lasting fun shown => xs <+: shown.1 := by
  rintro ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩ c' one before
  · cases one
  · exact answers_last N rules xs (show (progressMachine N rules).next
      ⟨found, (t, .inl a) :: rest, raised⟩ = some c' from one) before
  · cases asked : asks.ask S b with
    | none => exact answers_last N rules xs ((asking_move asked).symm.trans one) before
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        obtain rfl := Option.some.inj ((asking_question asked).symm.trans one)
        exact before

/-- So it does for somebody who does not see all of an answer. -/
theorem asking_answers_last_map {α' : Type} (look : α → α') (xs : List α') :
    ((askingMachine N asks rules).watch (shownAs look)).Lasting fun shown => xs <+: shown.1 :=
  fun x _ one before =>
    List.IsPrefix.trans before ((asking_answers_last x.found one List.prefix_rfl).map look)

/-- A question shows nothing, and only an error changes the error that is shown. Then nothing waits any
more. -/
theorem askingStep_shown (c : Progress T α (B S) ε) :
    c.found <+: (askingStep N asks rules c).found ∧
      ((askingStep N asks rules c).pending = [] ∨ (askingStep N asks rules c).raised = c.raised) := by
  have moved := And.intro (step_grows N rules c) (step_raised N rules c)
  rcases c with ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩
  · exact moved
  · exact moved
  · cases asked : asks.ask S b with
    | none =>
        simp only [askingStep, asked]
        exact moved
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        simp only [askingStep, asked]
        exact ⟨List.prefix_rfl, .inr trivial⟩

theorem asking_run_shown {n : ℕ} {x y : Progress T α (B S) ε}
    (ran : (askingMachine N asks rules).run n x = some y) :
    x.found <+: y.found ∧ (y.pending = [] ∨ y.raised = x.raised) := by
  induction n generalizing x with
  | zero =>
      obtain rfl := Option.some.inj ran
      exact ⟨List.prefix_rfl, .inr rfl⟩
  | succ n ih =>
      obtain ⟨x₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨found, pending, raised⟩ := x
      rcases pending with _ | ⟨e, pending⟩
      · cases one
      · obtain rfl := Option.some.inj one
        obtain ⟨more, last⟩ := ih rest
        obtain ⟨here, now⟩ := askingStep_shown (N := N) (asks := asks) (rules := rules)
          ⟨found, e :: pending, raised⟩
        refine ⟨here.trans more, ?_⟩
        rcases now with empty | same
        · rcases n with _ | n
          · obtain rfl := Option.some.inj rest
            exact .inl empty
          · have stopped : (askingMachine N asks rules).next
                (askingStep N asks rules ⟨found, e :: pending, raised⟩) = none := by
              simp only [askingMachine, empty]
            rw [Machine.run_stopped stopped] at rest
            cases rest
        · exact last.imp_right fun now => now.trans same

/-- **A search that asks takes nothing back that it has shown**, for anybody who sees something of the
answers. -/
theorem asking_onward_map {α' : Type} (look : α → α') :
    ((askingMachine N asks rules).watch (shownAs look)).Onward := by
  intro m n x y z first rest same
  rw [Machine.watch_run] at first rest
  obtain ⟨sameFound, sameRaised⟩ := Prod.mk.inj same
  obtain ⟨before, last⟩ := asking_run_shown first
  obtain ⟨later, -⟩ := asking_run_shown rest
  have lengths := congrArg List.length sameFound
  simp only [List.length_map] at lengths
  have found : y.found = x.found :=
    (before.eq_of_length (le_antisymm before.length_le (later.length_le.trans lengths.le))).symm
  refine Prod.ext (congrArg (List.map look) found) ?_
  rcases last with empty | now
  · rcases n with _ | n
    · obtain rfl := Option.some.inj rest
      exact sameRaised
    · have stopped : (askingMachine N asks rules).next y = none := by
        simp only [askingMachine, empty]
      rw [Machine.run_stopped stopped] at rest
      cases rest
  · exact now

end Machine

/-! ## Branches that wait may be replaced -/

section Replacing

variable {B : Type → Type} [Scoped B] {α ε : Type} {asks : Questions B}
  {rules : List α → Rules B α ε}

/-- The search over the tree, with questions. -/
abbrev askingTree (asks : Questions B) (rules : List α → Rules B α ε) :
    Machine (Progress (List ℕ) α (B (List ℕ)) ε) (List α × Option ε) :=
  askingMachine addresses asks rules

/-- A search that asks confuses no scopes either. -/
theorem askingStep_apart (natural : ∀ found, (rules found).Natural)
    {c : Progress (List ℕ) α (B (List ℕ)) ε} (apart : Apart c.pending) :
    Apart (askingStep addresses asks rules c).pending := by
  have moved := (addresses_keep natural).step c apart
  rcases c with ⟨found, _ | ⟨⟨w, a | b⟩, rest⟩, raised⟩
  · exact moved
  · exact moved
  · cases asked : asks.ask (List ℕ) b with
    | none =>
        simp only [askingStep, asked]
        exact moved
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        obtain ⟨first, above, others⟩ := apart_cons.mp apart
        simp only [askingStep, asked]
        refine apart_cons.mpr ⟨first, ?_, others⟩
        rintro _ ⟨rfl⟩ s' named
        exact above b rfl s' (asks.goes_on asked named)

theorem askingTree_apart (natural : ∀ found, (rules found).Natural) :
    (askingTree asks rules).Keeps fun c => Apart c.pending := by
  rintro ⟨found, _ | ⟨e, rest⟩, raised⟩ c' apart one
  · cases one
  · obtain rfl := Option.some.inj one
    exact askingStep_apart natural apart

/-- **Branches that wait may be replaced by others** that go on for them whenever their turn comes,
over whatever is left of `rest`, if the branches above see what is replaced as one, and **if there
are some where there were some, and none where there were none**. Then every question has the same
answer. -/
theorem replace_waiting_asked (natural : ∀ found, (rules found).Natural)
    {old new rest : Waiting B α} {found₀ : List α} {raised : Option ε} {k : ℕ}
    (stands : ∀ found rest', found₀ <+: found → rest'.Sublist rest →
      GoesOnFor (askingTree asks rules) (askingTree asks rules) 1 k
        ⟨found, new ++ rest', raised⟩ ⟨found, old ++ rest', raised⟩)
    (both : old = [] ↔ new = []) {top : Waiting B α} (one : SeesAsOne (old ++ new) top) :
    GoesOnFor (askingTree asks rules) (askingTree asks rules) 1 k
      ⟨found₀, top ++ (new ++ rest), raised⟩ ⟨found₀, top ++ (old ++ rest), raised⟩ := by
  refine GoesOnFor.of_steps (R := fun k' x y => k' = k ∧ ∃ found top rest', found₀ <+: found ∧
      rest'.Sublist rest ∧ SeesAsOne (old ++ new) top ∧ x = ⟨found, top ++ (new ++ rest'), raised⟩ ∧
        y = ⟨found, top ++ (old ++ rest'), raised⟩) ?_ ?_ ?_
    ⟨rfl, found₀, top, rest, List.prefix_rfl, List.Sublist.refl _, one, rfl, rfl⟩
  · rintro _ _ _ ⟨-, found, top, rest', -, -, -, rfl, rfl⟩
    rfl
  · rintro k₁ _ _ x' ⟨rfl, found, top, rest', later, fewer, one, rfl, rfl⟩ moved
    cases top with
    | nil =>
        obtain ⟨m, y', k', ran, goes, paid⟩ := (stands found rest' later fewer).after
          (n := 1) ((Machine.run_one _ _).trans moved)
        exact ⟨m, y', k', ran, .inr goes, by omega⟩
    | cons e top =>
        -- the first branch makes its move, or records its answer
        have moves : ((askingTree asks rules).next ⟨found, e :: (top ++ (new ++ rest')), raised⟩ =
              (treeMachine rules).next ⟨found, e :: (top ++ (new ++ rest')), raised⟩) →
            ((askingTree asks rules).next ⟨found, e :: (top ++ (old ++ rest')), raised⟩ =
              (treeMachine rules).next ⟨found, e :: (top ++ (old ++ rest')), raised⟩) →
            ∃ c y' k'', (askingTree asks rules).run c ⟨found, (e :: top) ++ (old ++ rest'),
                raised⟩ = some y' ∧
              ((k'' = k₁ ∧ ∃ found top rest', found₀ <+: found ∧ rest'.Sublist rest ∧
                  SeesAsOne (old ++ new) top ∧ x' = ⟨found, top ++ (new ++ rest'), raised⟩ ∧
                    y' = ⟨found, top ++ (old ++ rest'), raised⟩) ∨
                GoesOnFor (askingTree asks rules) (askingTree asks rules) 1 k'' x' y') ∧
              k'' + 1 ≤ k₁ + 1 * c := by
          intro first second
          obtain rfl : step addresses rules ⟨found, e :: (top ++ (new ++ rest')), raised⟩ = x' :=
            Option.some.inj (first.symm.trans moved)
          obtain ⟨found', top', rest'', raised', more, less, ⟨one', rfl, both'⟩ | both'⟩ :=
            step_above natural one rest' found raised
          · exact ⟨1, _, _, (Machine.run_one _ _).trans second, .inl ⟨rfl, found', top', rest'',
              later.trans more, less.trans fewer, one', both' new (List.subset_append_right _ _),
                both' old (List.subset_append_left _ _)⟩, by omega⟩
          · refine ⟨1, _, _, (Machine.run_one _ _).trans second, .inr ?_, le_rfl⟩
            rw [(both' new (List.subset_append_right _ _)).trans
              (both' old (List.subset_append_left _ _)).symm]
            exact (GoesOnFor.refl _ _).mono le_rfl (Nat.zero_le _)
        obtain ⟨w, a | b⟩ := e
        · exact moves rfl rfl
        · cases asked : asks.ask (List ℕ) b with
          | none => exact moves (asking_move asked) (asking_move asked)
          | some q =>
              obtain ⟨s, yes, no⟩ := q
              -- the question has the same answer
              have same : ((top ++ (new ++ rest')).any fun e => addresses.covers s e.1) =
                  (top ++ (old ++ rest')).any fun e => addresses.covers s e.1 := by
                have part : (new.any fun e => addresses.covers s e.1) =
                    old.any fun e => addresses.covers s e.1 := by
                  rcases (one _ (List.mem_cons_self ..)).2 b rfl s (asks.names asked).1 with
                    all | none_
                  · have all' : ∀ part : Waiting B α, part ⊆ old ++ new →
                        (part.any fun e => addresses.covers s e.1) = !part.isEmpty := by
                      intro part inside
                      cases part with
                      | nil => rfl
                      | cons e part =>
                          have here := all e (inside (List.mem_cons_self ..))
                          simp [addresses, here]
                    rw [all' new (List.subset_append_right _ _),
                      all' old (List.subset_append_left _ _)]
                    cases old with
                    | nil => rw [both.mp rfl]
                    | cons e old =>
                        cases new with
                        | nil => exact absurd (both.mpr rfl) (List.cons_ne_nil _ _)
                        | cons e' new => rfl
                  · have none' : ∀ part : Waiting B α, part ⊆ old ++ new →
                        (part.any fun e => addresses.covers s e.1) = false := fun part inside =>
                      List.any_eq_false.mpr fun e member => by
                        simp [addresses, none_ e (inside member)]
                    rw [none' new (List.subset_append_right _ _),
                      none' old (List.subset_append_left _ _)]
                simp only [List.any_append, part]
              obtain rfl : (⟨found, (w, .inr (cond ((top ++ (new ++ rest')).any fun e =>
                  addresses.covers s e.1) yes no)) :: (top ++ (new ++ rest')), raised⟩ :
                    Progress (List ℕ) α (B (List ℕ)) ε) = x' :=
                Option.some.inj ((asking_question asked).symm.trans moved)
              refine ⟨1, _, _, (Machine.run_one _ _).trans (asking_question asked), .inl ⟨rfl, found,
                (w, .inr (cond ((top ++ (old ++ rest')).any fun e => addresses.covers s e.1)
                  yes no)) :: top, rest', later, fewer, fun e member => ?_, ?_, rfl⟩, by omega⟩
              · rcases List.mem_cons.mp member with rfl | member
                · refine ⟨(one _ (List.mem_cons_self ..)).1, ?_⟩
                  rintro _ ⟨rfl⟩ s' named
                  exact (one _ (List.mem_cons_self ..)).2 b rfl s' (asks.goes_on asked named)
                · exact one e (List.mem_cons_of_mem _ member)
              · rw [same]
                rfl
  · rintro _ _ _ ⟨rfl, found, top, rest', later, fewer, one, rfl, rfl⟩ stopped
    cases top with
    | nil => exact (stands found rest' later fewer).stop stopped
    | cons e top => cases stopped

/-- **One branch that fails stands for all branches of which nothing will come.** Some branches `old`
wait, and whenever their turn comes, whatever has been shown by then, nothing comes of them. Then
one branch `(v, .inr b)` that fails at once may wait in their place. The branches `top` above, and
all that comes from them, may ask as often as they like whether anything waits; they get the same
answers, and the search shows the same and has the same end. -/
theorem one_for_all (natural : ∀ found, (rules found).Natural) {old rest : Waiting B α}
    {found₀ : List α} {raised : Option ε} {v : List ℕ} {b : B (List ℕ)} (some_ : old ≠ [])
    (nothing : ∀ found rest', found₀ <+: found → rest'.Sublist rest →
      ∃ m, (askingTree asks rules).run m ⟨found, old ++ rest', raised⟩ =
        some ⟨found, rest', raised⟩)
    (fails : ∀ found rest', found₀ <+: found → rest'.Sublist rest →
      (askingTree asks rules).next ⟨found, (v, .inr b) :: rest', raised⟩ =
        some ⟨found, rest', raised⟩)
    {top : Waiting B α} (one : SeesAsOne (old ++ [(v, .inr b)]) top) :
    GoesOnFor (askingTree asks rules) (askingTree asks rules) 1 0
      ⟨found₀, top ++ ([(v, .inr b)] ++ rest), raised⟩ ⟨found₀, top ++ (old ++ rest), raised⟩ := by
  refine replace_waiting_asked natural (fun found rest' later fewer => ?_)
    ⟨fun none_ => absurd none_ some_, fun none_ => absurd none_ (List.cons_ne_nil _ _)⟩ one
  obtain ⟨m, ran⟩ := nothing found rest' later fewer
  have positive : 0 < m := by
    refine Nat.pos_of_ne_zero fun zero => some_ ?_
    subst zero
    have same := congrArg (fun x => x.pending.length) (Option.some.inj ran)
    simp only [List.length_append] at same
    exact List.length_eq_zero_iff.mp (by omega)
  refine GoesOnFor.of_steps (R := fun k x y => k = 0 ∧
      x = ⟨found, (v, .inr b) :: rest', raised⟩ ∧ y = ⟨found, old ++ rest', raised⟩) ?_ ?_ ?_
    ⟨rfl, rfl, rfl⟩
  · rintro _ _ _ ⟨-, rfl, rfl⟩
    rfl
  · rintro _ _ _ x' ⟨rfl, rfl, rfl⟩ moved
    obtain rfl := Option.some.inj ((fails found rest' later fewer).symm.trans moved)
    exact ⟨m, _, 0, ran, .inr (.refl _ _), by omega⟩
  · rintro _ _ _ ⟨-, rfl, rfl⟩ stopped
    cases stopped

end Replacing

/-! ## Related searches that ask -/

section Related

variable {B B' : Type → Type} [Scoped B] [Scoped B'] {α α' ω ε T T' S S' : Type}

/-- **Related branches ask related questions**: about scopes that cover the same, and they go on with
related branches. -/
def RelatedQuestions (R : ∀ S : Type, B S → B' S → Prop) (asks : Questions B)
    (asks' : Questions B') : Prop :=
  ∀ {b : B Cover} {b' : B' Cover}, R Cover b b' →
    Option.Rel (fun q q' => q.1 = q'.1 ∧ R Cover q.2.1 q'.2.1 ∧ R Cover q.2.2 q'.2.2)
      (asks.ask Cover b) (asks'.ask Cover b')

variable {A : α → α' → Prop} {R : ∀ S : Type, B S → B' S → Prop} {rules : List α → Rules B α ε}
  {rules' : List α' → Rules B' α' ε} {asks : Questions B} {asks' : Questions B'}

/-- **Whatever they ask, related searches go on for each other**, for everybody who sees no
difference between related answers. `Good` and `Good'` are conditions under which the two namings
confuse no scopes; they may be different: nodes of the tree in the one, heights of a stack in the
other. -/
theorem RelatedRules.asked (rel : RelatedRules A R rules rules')
    (questions : RelatedQuestions R asks asks') {f : α → ω} {f' : α' → ω}
    (agree : ∀ a a', A a a' → f a = f' a') (natural : ∀ found, (rules found).Natural)
    (natural' : ∀ found, (rules' found).Natural) {N : Naming T S} {N' : Naming T' S'}
    (lawful : N.Lawful) (lawful' : N'.Lawful) {Good : Progress T α (B S) ε → Prop}
    {Good' : Progress T' α' (B' S') ε → Prop} (keeps : N.Keeps rules Good)
    (keeps' : N'.Keeps rules' Good') (good : ∀ c, Good c → Good (askingStep N asks rules c))
    (good' : ∀ c, Good' c → Good' (askingStep N' asks' rules' c)) :
    Simulates ((askingMachine N asks rules).watch (shownAs f))
      ((askingMachine N' asks' rules').watch (shownAs f')) 1
        fun _ x y => Good x ∧ Good' y ∧ (N.view x).Related A R (N'.view y) where
  seen := fun ⟨_, _, same⟩ => Prod.ext (map_eq_of_related agree same.found) same.raised
  next := by
    rintro k ⟨found, pending, raised⟩ ⟨found', pending', raised'⟩ x₁ ⟨here, there, same⟩ one
    rcases pending with _ | ⟨⟨t, x⟩, rest⟩
    · cases one
    · rcases pending' with _ | ⟨⟨t', x'⟩, rest'⟩
      · have waits := same.waiting.length_eq
        simp [Naming.view, Naming.viewPending] at waits
      · obtain rfl : askingStep N asks rules ⟨found, (t, x) :: rest, raised⟩ = x₁ :=
          Option.some.inj one
        refine ⟨1, askingStep N' asks' rules' ⟨found', (t', x') :: rest', raised'⟩, k,
          (Machine.run_one ..).trans rfl, ⟨good _ here, good' _ there, ?_⟩, by omega⟩
        have stepped := rel.step same
        rw [← view_step lawful natural _ (keeps.fits _ here),
          ← view_step lawful' natural' _ (keeps'.fits _ there)] at stepped
        have waits := same.waiting
        simp only [Naming.view, Naming.viewPending] at waits
        obtain ⟨first, others⟩ := List.forall₂_cons.mp waits
        rcases x with a | b
        · rcases x' with a' | b'
          · exact stepped
          · cases first
        · rcases x' with a' | b'
          · cases first
          · simp only [renameItem_inr, Sum.liftRel_inr_inr] at first
            have asked := questions first
            rw [asks.natural, asks'.natural] at asked
            cases mine : asks.ask S b with
            | none =>
                cases other : asks'.ask S' b' with
                | none =>
                    simp only [askingStep, mine, other]
                    exact stepped
                | some q' =>
                    rw [mine, other] at asked
                    cases asked
            | some q =>
                cases other : asks'.ask S' b' with
                | none =>
                    rw [mine, other] at asked
                    cases asked
                | some q' =>
                    rw [mine, other] at asked
                    obtain ⟨s, yes, no⟩ := q
                    obtain ⟨s', yes', no'⟩ := q'
                    simp only [Option.map_some, Option.rel_some_some] at asked
                    obtain ⟨scope, yess, nos⟩ := asked
                    have answer : (rest.any fun e => N.covers s e.1) =
                        rest'.any fun e => N'.covers s' e.1 := by
                      have marks := congrArg (fun c : Cover => c.2.any id) scope
                      simpa [Naming.cover, List.any_map, Function.comp_def] using marks
                    simp only [askingStep, mine, other]
                    refine ⟨same.found, ?_, same.raised⟩
                    simp only [Naming.view, Naming.viewPending, renameItem_inr]
                    refine .cons (.inr ?_) others
                    rw [answer]
                    cases rest'.any fun e => N'.covers s' e.1 with
                    | true => exact yess
                    | false => exact nos
  stop := by
    rintro k ⟨found, pending, raised⟩ ⟨found', pending', raised'⟩ ⟨-, -, same⟩ stopped
    rcases pending with _ | ⟨e, rest⟩
    · rcases pending' with _ | ⟨e', rest'⟩
      · exact ⟨0, _, rfl, rfl, rfl⟩
      · have waits := same.waiting.length_eq
        simp [Naming.view, Naming.viewPending] at waits
    · cases stopped

/-- The case of two searches over the tree. -/
theorem RelatedRules.asked_goesOnFor (rel : RelatedRules A R rules rules')
    (questions : RelatedQuestions R asks asks') {f : α → ω} {f' : α' → ω}
    (agree : ∀ a a', A a a' → f a = f' a') (natural : ∀ found, (rules found).Natural)
    (natural' : ∀ found, (rules' found).Natural) {x : Progress (List ℕ) α (B (List ℕ)) ε}
    {y : Progress (List ℕ) α' (B' (List ℕ)) ε} (apart : Apart x.pending) (apart' : Apart y.pending)
    (same : (addresses.view x).Related A R (addresses.view y)) :
    GoesOnFor ((askingTree asks rules).watch (shownAs f))
      ((askingTree asks' rules').watch (shownAs f')) 1 0 x y :=
  (rel.asked questions agree natural natural' addresses_lawful addresses_lawful
    (addresses_keep natural) (addresses_keep natural')
    (fun _ apart => askingStep_apart natural apart)
    fun _ apart => askingStep_apart natural' apart).goesOnFor ⟨apart, apart', same⟩

end Related

/-! ## What every step keeps -/

section Kept

variable {B : Type → Type} [Scoped B] {α ε T T' S S' : Type} {asks : Questions B}
  {rules : List α → Rules B α ε}

/-- **What is related to itself stays so in a search that asks**, whatever the naming is, if names do
not count (`rename_iff`). -/
theorem RelatedRules.asking_kept {A : α → α → Prop} {R : ∀ S : Type, B S → B S → Prop}
    (rel : RelatedRules A R rules rules) (questions : RelatedQuestions R asks asks)
    (answers : ∀ a, A a a)
    (rename_iff : ∀ {S T : Type} (f : S → T) (b : B S), R T (rename f b) (rename f b) ↔ R S b b)
    (natural : ∀ found, (rules found).Natural) (N : Naming T S) {c : Progress T α (B S) ε}
    (all : ∀ t b, (t, .inr b) ∈ c.pending → R S b b) :
    ∀ t b, (t, .inr b) ∈ (askingStep N asks rules c).pending → R S b b := by
  have moved := all_step (P := fun {S} b => R S b b) rename_iff N c
    (fun _ holds => rel.goes_on_with answers rename_iff natural c.found holds) all
  rcases c with ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩
  · exact moved
  · exact moved
  · cases asked : asks.ask S b with
    | none =>
        simp only [askingStep, asked]
        exact moved
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        have here := questions ((rename_iff (fun _ => ((true, []) : Cover)) b).mpr
          (all t b (List.mem_cons_self ..)))
        rw [asks.natural, asked] at here
        obtain ⟨-, some_, none_⟩ := Option.rel_some_some.mp here
        simp only [askingStep, asked]
        intro u b' member
        rcases List.mem_cons.mp member with same | member
        · obtain ⟨-, same⟩ := Prod.mk.inj same
          obtain rfl := Sum.inr.inj same
          cases rest.any fun e => N.covers s e.1 with
          | true => exact (rename_iff _ _).mp some_
          | false => exact (rename_iff _ _).mp none_
        · exact all u b' (List.mem_cons_of_mem _ member)

/-- One step of a search that asks, without names. -/
def askingViewStep (asks : Questions B) (rules : List α → Rules B α ε) (v : Seen B α ε) :
    Seen B α ε :=
  match v.waiting with
  | .inr b :: rest =>
      match asks.ask Cover b with
      | some (s, yes, no) => ⟨v.found, .inr (cond (s.2.any id) yes no) :: rest, v.raised⟩
      | .none => viewStep rules v
  | _ => viewStep rules v

/-- **A step of a search that asks depends only on the view**: on what waits, in which order, and on
what the scopes cover of it. -/
theorem view_askingStep {N : Naming T S} (lawful : N.Lawful)
    (natural : ∀ found, (rules found).Natural) (c : Progress T α (B S) ε)
    (fits : ∀ t b rest, c.pending = (t, .inr b) :: rest →
      N.Fits (rules c.found) t (rest.map Prod.fst) b) :
    N.view (askingStep N asks rules c) = askingViewStep asks rules (N.view c) := by
  have stepped := view_step lawful natural c fits
  rcases c with ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩
  · exact stepped
  · exact stepped
  · have question := asks.natural (N.cover t (rest.map Prod.fst)) b
    cases asked : asks.ask S b with
    | none =>
        rw [asked, Option.map_none] at question
        simp only [askingStep, asked, stepped]
        simp only [askingViewStep, Naming.view, Naming.viewPending, renameItem_inr, question]
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        rw [asked, Option.map_some] at question
        have answer : ((N.cover t (rest.map Prod.fst) s).2.any id) =
            rest.any fun e => N.covers s e.1 := by
          simp [Naming.cover, List.any_map, Function.comp_def]
        simp only [askingStep, asked, askingViewStep, Naming.view, Naming.viewPending,
          renameItem_inr, question, answer]
        cases rest.any fun e => N.covers s e.1 <;> rfl

theorem asking_next (N : Naming T S) {c : Progress T α (B S) ε} (more : c.pending ≠ []) :
    (askingMachine N asks rules).next c = some (askingStep N asks rules c) := by
  rcases c with ⟨found, _ | ⟨e, rest⟩, raised⟩
  · exact absurd rfl more
  · rfl

/-- **Two searches that look the same look the same at every step**, whatever their names are: nodes of
the tree in the one, heights of a stack in the other. `Good` and `Good'` hold of all that the two come
to; under them no scopes are confused. -/
theorem asking_alike {N : Naming T S} {N' : Naming T' S'} (lawful : N.Lawful) (lawful' : N'.Lawful)
    (natural : ∀ found, (rules found).Natural) {Good : Progress T α (B S) ε → Prop}
    {Good' : Progress T' α (B S') ε → Prop}
    (fits : ∀ c, Good c → ∀ t b rest, c.pending = (t, .inr b) :: rest →
      N.Fits (rules c.found) t (rest.map Prod.fst) b)
    (fits' : ∀ c, Good' c → ∀ t b rest, c.pending = (t, .inr b) :: rest →
      N'.Fits (rules c.found) t (rest.map Prod.fst) b)
    (good : ∀ c, Good c → Good (askingStep N asks rules c))
    (good' : ∀ c, Good' c → Good' (askingStep N' asks rules c)) {n : ℕ} {x : Progress T α (B S) ε}
    {y y' : Progress T' α (B S') ε} (here : Good x) (there : Good' y) (same : N.view x = N'.view y)
    (ran : (askingMachine N' asks rules).run n y = some y') :
    ∃ x', (askingMachine N asks rules).run n x = some x' ∧ Good x' ∧ Good' y' ∧
      N.view x' = N'.view y' := by
  induction n generalizing x y with
  | zero =>
      obtain rfl := Option.some.inj ran
      exact ⟨x, rfl, here, there, same⟩
  | succ n ih =>
      obtain ⟨y₁, one, more⟩ := Option.bind_eq_some_iff.mp ran
      have some_ : y.pending ≠ [] := by
        intro none_
        simp only [askingMachine, none_] at one
        cases one
      have some' : x.pending ≠ [] := fun none_ =>
        some_ ((view_waiting y).mp (same ▸ (view_waiting x).mpr none_))
      obtain rfl := Option.some.inj ((asking_next N' some_).symm.trans one)
      obtain ⟨x', ran', rest⟩ := ih (good x here) (good' y there)
        ((view_askingStep lawful natural x (fits x here)).trans ((congrArg _ same).trans
          (view_askingStep lawful' natural y (fits' y there)).symm)) more
      refine ⟨x', ?_, rest⟩
      rw [Machine.run_succ, asking_next N some', Option.bind_some]
      exact ran'

end Kept

/-! ## On a stack -/

section Heights

variable {B : Type → Type} [Scoped B] {α ω ε : Type} {nested : ℕ → B Height → Prop}
  {asks : Questions B} {rules : List α → Rules B α ε}

omit [Scoped B] in
/-- Everything is related to itself. -/
theorem Move.Related.refl {S : Type} (m : Move B α ε S) :
    m.Related (fun a a' => a = a') (fun _ b b' => b = b') m := by
  cases m with
  | answer a => exact .answer rfl
  | next b => exact .next rfl
  | commit s b => exact .commit rfl
  | fork b b' => exact .fork rfl rfl
  | raise e => exact .raise
  | split xs =>
      refine .split (List.forall₂_same.mpr fun x _ => ?_)
      cases x with
      | inl a => exact .inl rfl
      | inr b => exact .inr rfl

theorem RelatedRules.refl (rules : List α → Rules B α ε) :
    RelatedRules (fun a a' => a = a') (fun _ b b' => b = b') rules rules where
  renamed f _ _ same := congrArg (rename f) same
  move := by
    rintro found found' b _ same rfl
    obtain rfl : found = found' := by
      rwa [List.forall₂_eq_eq_eq] at same
    exact .refl _

theorem RelatedQuestions.refl (asks : Questions B) :
    RelatedQuestions (fun _ b b' => b = b') asks asks := by
  rintro b _ rfl
  cases asks.ask Cover b with
  | none => exact .none
  | some q => exact .some ⟨rfl, rfl, rfl⟩

/-- Questions keep the scopes nested, if the branches that go on after them do. -/
theorem askingStep_stacked (nesting : ∀ found, Nesting (rules found) nested)
    (goes : ∀ {j : ℕ} {b yes no : B Height} {s : Height}, nested j b →
      asks.ask Height b = some (s, yes, no) → nested j yes ∧ nested j no)
    {c : Progress ℕ α (B Height) ε} (stacked : Stacked nested c.pending) :
    Stacked nested (askingStep heights asks rules c).pending := by
  have moved := (heights_keep nesting).step c stacked
  rcases c with ⟨found, _ | ⟨⟨j, a | b⟩, rest⟩, raised⟩
  · exact moved
  · exact moved
  · cases asked : asks.ask Height b with
    | none =>
        simp only [askingStep, asked]
        exact moved
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        obtain ⟨below, inside, others⟩ := stacked_cons.mp stacked
        simp only [askingStep, asked]
        refine stacked_cons.mpr ⟨below, ?_, others⟩
        rintro _ ⟨rfl⟩
        have both := goes (inside b rfl) asked
        cases rest.any fun e => heights.covers s e.1 with
        | true => exact both.1
        | false => exact both.2

/-- **On a stack, where scopes are heights, the question is whether the stack is higher.** The search
over the tree and the search on a stack go on for each other, whatever is asked: if they look the
same, they show the same from then on, and have the same end. So all that is proved of questions about
nodes of the tree holds of questions about the height of the stack. -/
theorem asking_on_heights (natural : ∀ found, (rules found).Natural)
    (nesting : ∀ found, Nesting (rules found) nested)
    (goes : ∀ {j : ℕ} {b yes no : B Height} {s : Height}, nested j b →
      asks.ask Height b = some (s, yes, no) → nested j yes ∧ nested j no) (look : α → ω)
    {x : Progress (List ℕ) α (B (List ℕ)) ε} {y : Progress ℕ α (B Height) ε}
    (apart : Apart x.pending) (stacked : Stacked nested y.pending)
    (same : addresses.view x = heights.view y) :
    GoesOnFor ((askingMachine heights asks rules).watch (shownAs look))
        ((askingTree asks rules).watch (shownAs look)) 1 0 y x ∧
      GoesOnFor ((askingTree asks rules).watch (shownAs look))
        ((askingMachine heights asks rules).watch (shownAs look)) 1 0 x y := by
  have views : ∀ v : Seen B α ε, v.Related (fun a a' => a = a') (fun _ b b' => b = b') v := by
    refine fun v => ⟨List.forall₂_same.mpr fun _ _ => rfl, List.forall₂_same.mpr fun x _ => ?_, rfl⟩
    cases x with
    | inl a => exact .inl rfl
    | inr b => exact .inr rfl
  have agree : ∀ a a' : α, a = a' → look a = look a' := fun _ _ => congrArg look
  have onTree : ∀ c : Progress (List ℕ) α (B (List ℕ)) ε, Apart c.pending →
      Apart (askingStep addresses asks rules c).pending := fun _ apart =>
    askingStep_apart natural apart
  have onStack : ∀ c : Progress ℕ α (B Height) ε, Stacked nested c.pending →
      Stacked nested (askingStep heights asks rules c).pending := fun _ stacked =>
    askingStep_stacked nesting goes stacked
  exact ⟨((RelatedRules.refl rules).asked (RelatedQuestions.refl asks) agree natural natural
      heights_lawful addresses_lawful (heights_keep nesting) (addresses_keep natural) onStack
        onTree).goesOnFor ⟨stacked, apart, same ▸ views _⟩,
    ((RelatedRules.refl rules).asked (RelatedQuestions.refl asks) agree natural natural
      addresses_lawful heights_lawful (addresses_keep natural) (heights_keep nesting) onTree
        onStack).goesOnFor ⟨apart, stacked, same ▸ views _⟩⟩

/-- **What is saved in the search over the tree is saved on a stack**, between states that look the
same. So whoever has shown that a state of the one may be replaced has shown it for the other. -/
theorem saves_on_heights (natural : ∀ found, (rules found).Natural)
    (nesting : ∀ found, Nesting (rules found) nested)
    (goes : ∀ {j : ℕ} {b yes no : B Height} {s : Height}, nested j b →
      asks.ask Height b = some (s, yes, no) → nested j yes ∧ nested j no) (look : α → ω) {n : ℕ}
    {x x' : Progress (List ℕ) α (B (List ℕ)) ε} {y y' : Progress ℕ α (B Height) ε}
    (apart : Apart x.pending) (apart' : Apart x'.pending) (stacked : Stacked nested y.pending)
    (stacked' : Stacked nested y'.pending) (same : addresses.view x = heights.view y)
    (same' : addresses.view x' = heights.view y')
    (saves : ((askingTree asks rules).watch (shownAs look)).Saves n x x') :
    ((askingMachine heights asks rules).watch (shownAs look)).Saves n y y' :=
  saves.between (asking_on_heights natural nesting goes look apart stacked same).2
    (asking_on_heights natural nesting goes look apart' stacked' same').1

/-- **What moves make of two states that look the same looks the same**, over the tree and on a stack.
The moves may be those of any other search. So a state that is made out of another one in the same way
here and there, by some move that nobody else makes, may be compared. -/
theorem step_looks {other : List α → Rules B α ε} (natural : ∀ found, (other found).Natural)
    (nesting : ∀ found, Nesting (other found) nested) {x : Progress (List ℕ) α (B (List ℕ)) ε}
    {y : Progress ℕ α (B Height) ε} (apart : Apart x.pending) (stacked : Stacked nested y.pending)
    (same : addresses.view x = heights.view y) :
    Apart (step addresses other x).pending ∧ Stacked nested (step heights other y).pending ∧
      addresses.view (step addresses other x) = heights.view (step heights other y) :=
  ⟨(addresses_keep natural).step x apart, (heights_keep nesting).step y stacked,
    (view_step addresses_lawful natural x ((addresses_keep natural).fits x apart)).trans
      ((congrArg _ same).trans
        (view_step heights_lawful natural y ((heights_keep nesting).fits y stacked)).symm)⟩

end Heights

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms asking_answers_last
#print axioms replace_waiting_asked
#print axioms one_for_all
#print axioms RelatedRules.asked
#print axioms RelatedRules.asked_goesOnFor
#print axioms RelatedRules.asking_kept
#print axioms asking_alike
#print axioms asking_on_heights
#print axioms saves_on_heights

end Axioms
