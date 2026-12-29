module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchCommitment
public import Mettapedia.Machines.CreditSimulation

/-!
# A simulation of branches is a simulation of searches

To show that one search may stand for another, one would have to follow whole stacks of waiting
branches, with the scopes that later commitments name. It is enough to look at one branch and one
move.

## The idea

A branch of the fast search *stands for* a list of branches and answers of the other one, in order.
Usually it is a list of one, the same branch written differently. It may also be a longer list: then
the branch is a split that has not been opened yet, like the clauses of a procedure that are still
to be tried. A place where nothing useful is left stands for the empty list.

`Move.Follows` is the local condition. A move of the fast branch is one of two things: it changes
only how the list is written, and the other search does not move; or the list has one member, and
the move is what one or more steps of the search on that branch amount to (`AmountsTo`), up to what
the new branches stand for. Scopes, commitments, the branches that wait and the time are then right
by themselves (`BranchSimulation.simulates`). A commitment covers all branches of a split that is
not open yet, or none.

## What is proved

* `BranchSimulation.simulates`: the search with the fast rules simulates the search with the given
  rules, in the sense of `Machines.CreditSimulation`, with the credit of all branches that wait. So
  it may take over from any state whose branches are stood for, and hand over at any state.
  `Waits.of_reading`: if a branch can be held in the new form, every state can.
* `stack_simulates`: a stack of branches, where a scope is a height and a forgotten branch may leave
  a dead place, simulates the search without names.
* `search_simulates_progress`: the search without names simulates the search under any naming that
  confuses none, for example by addresses in the tree.

* `progressMachine_onward`: a search takes nothing back that it has shown.

With `Simulates.comp` these are links of a chain from a stack that is run to the search tree. What
the caller gets at its end is `same_answers`: the same answers in the same order and number, also
from a search that never ends, and the same end.

## What is assumed

Fast rules see the same answers found so far as the given rules. Where the move of a branch is
said to be one step of the search, the rules use the names of scopes only as names
(`Rules.Natural`).

## What is not covered

Searches that open branches in another order, and moves that change the branches that wait in other
ways than by a commitment.

## Related work

Opening the alternatives of a call one after the other, with one choice point that is changed in
place, is due to D. H. D. Warren's abstract machine. That it may be proved branch by branch rests on
rules that do not know how their scopes are named.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

/-! ## Searches as machines -/

section Machines

variable {B : Type → Type} [Scoped B] {α ε : Type}

/-- The search without names, as a machine. It stops when no branch waits, and shows the answers
found and the error that stopped it. -/
def searchMachine (rules : List α → Rules B α ε) : Machine (Seen B α ε) (List α × Option ε) where
  next v :=
    match v.waiting with
    | [] => none
    | _ :: _ => some (viewStep rules v)
  seen v := (v.found, v.raised)

/-- Any number of steps of the search are a run, which stops where nothing waits any more. If a
branch waits, some step is made. -/
theorem searchMachine_run (rules : List α → Rules B α ε) (n : ℕ) (v : Seen B α ε) :
    ∃ m ≤ n, (searchMachine rules).run m v = some ((viewStep rules)^[n] v) ∧
      (v.waiting ≠ [] → 0 < n → 0 < m) := by
  induction n generalizing v with
  | zero => exact ⟨0, le_rfl, rfl, fun _ none => none⟩
  | succ n ih =>
      cases shape : v.waiting with
      | nil =>
          have still : viewStep rules v = v := by simp only [viewStep, shape]
          exact ⟨0, Nat.zero_le _, by rw [Function.iterate_fixed still]; rfl,
            fun waits => absurd rfl waits⟩
      | cons x rest =>
          obtain ⟨m, less, ran, -⟩ := ih (viewStep rules v)
          have one : (searchMachine rules).next v = some (viewStep rules v) := by
            simp only [searchMachine, shape]
          refine ⟨m + 1, Nat.succ_le_succ less, ?_, fun _ _ => Nat.succ_pos m⟩
          rw [Machine.run_succ, one, Function.iterate_succ_apply]
          exact ran

/-- The search under a naming, as a machine. -/
def progressMachine {T S : Type} (N : Naming T S) (rules : List α → Rules B α ε) :
    Machine (Progress T α (B S) ε) (List α × Option ε) where
  next c :=
    match c.pending with
    | [] => none
    | _ :: _ => some (step N rules c)
  seen c := (c.found, c.raised)

/-- A stack of branches, as a machine. -/
def stackMachine (rules : List α → Rules B α ε) :
    Machine (Stack α (B Height) ε) (List α × Option ε) where
  next m :=
    match m.places with
    | [] => none
    | _ :: _ => some (stackStep rules m)
  seen m := (m.found, m.raised)

/-- An answer that is found stays found. -/
theorem answers_last {T S : Type} (N : Naming T S) (rules : List α → Rules B α ε) (xs : List α) :
    (progressMachine N rules).Lasting fun shown => xs <+: shown.1 := by
  rintro ⟨found, _ | ⟨⟨t, a | b⟩, rest⟩, raised⟩ c' one before
  · simp [progressMachine] at one
  · have moved : step N rules ⟨found, (t, .inl a) :: rest, raised⟩ = c' := by
      simpa [progressMachine] using one
    subst moved
    exact List.IsPrefix.trans before (List.prefix_append _ _)
  · have moved : step N rules ⟨found, (t, .inr b) :: rest, raised⟩ = c' := by
      simpa [progressMachine] using one
    subst moved
    simp only [progressMachine, step]
    cases rules found _ b with
    | answer a => exact List.IsPrefix.trans before (List.prefix_append _ _)
    | _ => exact before

/-- So it does for somebody who does not see all of an answer. -/
theorem answers_last_map {α' T S : Type} (N : Naming T S) (rules : List α → Rules B α ε)
    (look : α → α') (xs : List α') :
    ((progressMachine N rules).watch fun shown => (shown.1.map look, shown.2)).Lasting
      fun shown => xs <+: shown.1 := fun x _ one before =>
  List.IsPrefix.trans before ((answers_last N rules x.found one List.prefix_rfl).map look)

/-- **What the caller gets from a machine that goes on for the search**: the same answers, in the
same order and number, whether the search ends or not; and the same end, with the same error. -/
theorem same_answers {X T S : Type} {F : Machine X (List α × Option ε)} {N : Naming T S}
    {rules : List α → Rules B α ε} {s k : ℕ} {x : X} {c : Progress T α (B S) ε}
    (goes : GoesOnFor F (progressMachine N rules) s k x c) :
    (∀ xs, F.Sees x (fun shown => xs <+: shown.1) ↔
        (progressMachine N rules).Sees c fun shown => xs <+: shown.1) ∧
      ∀ shown, F.Ends x (· = shown) ↔ (progressMachine N rules).Ends c (· = shown) :=
  ⟨fun xs => goes.sees_iff (answers_last N rules xs), fun _ => goes.ends_iff⟩

/-! ### What a search has shown -/

section Shown

variable {α' T S : Type} {N : Naming T S} {rules : List α → Rules B α ε} {m n : ℕ}
  {x y z : Progress T α (B S) ε}

theorem progressMachine_next (one : (progressMachine N rules).next x = some y) :
    step N rules x = y := by
  rcases shape : x.pending with _ | ⟨e, rest⟩
  · simp [progressMachine, shape] at one
  · simpa [progressMachine, shape] using one

/-- Only an error changes the error that is shown, and then nothing waits any more. -/
theorem step_raised (N : Naming T S) (rules : List α → Rules B α ε) (c : Progress T α (B S) ε) :
    (step N rules c).pending = [] ∨ (step N rules c).raised = c.raised := by
  obtain ⟨found, pending, raised⟩ := c
  rcases pending with _ | ⟨⟨t, a | b⟩, rest⟩
  · exact .inr rfl
  · exact .inr rfl
  · change (N.act found raised t rest (rules found S b)).pending = [] ∨
      (N.act found raised t rest (rules found S b)).raised = raised
    cases rules found S b with
    | raise e => exact .inl rfl
    | _ => exact .inr rfl

theorem run_shown (ran : (progressMachine N rules).run n x = some y) :
    x.found <+: y.found ∧ (y.pending = [] ∨ y.raised = x.raised) := by
  induction n generalizing x with
  | zero =>
      cases ran
      exact ⟨List.prefix_rfl, .inr rfl⟩
  | succ n ih =>
      obtain ⟨x₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨found, pending, raised⟩ := x
      rcases pending with _ | ⟨e, pending⟩
      · cases one
      · obtain rfl := Option.some.inj one
        obtain ⟨more, last⟩ := ih rest
        refine ⟨(step_grows N rules _).trans more, ?_⟩
        rcases step_raised N rules ⟨found, e :: pending, raised⟩ with empty | same
        · rcases n with _ | n
          · cases rest
            exact .inl empty
          · have stopped : (progressMachine N rules).next
                (step N rules ⟨found, e :: pending, raised⟩) = none := by
              simp only [progressMachine, empty]
            rw [Machine.run_stopped stopped] at rest
            cases rest
        · exact last.imp_right fun now => now.trans same

/-- If no new answer has been shown at the end of a run, and no other error, then none between. -/
theorem shown_between (first : (progressMachine N rules).run m x = some y)
    (rest : (progressMachine N rules).run n y = some z) (short : z.found.length ≤ x.found.length)
    (same : z.raised = x.raised) : y.found = x.found ∧ y.raised = x.raised := by
  obtain ⟨before, last⟩ := run_shown first
  obtain ⟨after, -⟩ := run_shown rest
  refine ⟨(before.eq_of_length (le_antisymm before.length_le
    (after.length_le.trans short))).symm, ?_⟩
  rcases last with empty | now
  · rcases n with _ | n
    · cases rest
      exact same
    · have stopped : (progressMachine N rules).next y = none := by
        simp only [progressMachine, empty]
      rw [Machine.run_stopped stopped] at rest
      cases rest
  · exact now

/-- **A search takes nothing back that it has shown.** -/
theorem progressMachine_onward (N : Naming T S) (rules : List α → Rules B α ε) :
    (progressMachine N rules).Onward := by
  intro m n x y z first rest same
  obtain ⟨found, raised⟩ := Prod.mk.inj same
  obtain ⟨sameFound, sameRaised⟩ := shown_between first rest (by rw [found]) raised
  exact Prod.ext sameFound sameRaised

/-- Nor does it for somebody who does not see all of an answer. -/
theorem progressMachine_onward_map (N : Naming T S) (rules : List α → Rules B α ε)
    (look : α → α') :
    ((progressMachine N rules).watch fun shown => (shown.1.map look, shown.2)).Onward := by
  intro m n x y z first rest same
  rw [Machine.watch_run] at first rest
  obtain ⟨found, raised⟩ := Prod.mk.inj same
  have lengths := congrArg List.length found
  simp only [List.length_map] at lengths
  obtain ⟨sameFound, sameRaised⟩ := shown_between first rest lengths.le raised
  exact Prod.ext (congrArg (List.map look) sameFound) sameRaised

end Shown

/-! ### With names and without -/

/-- The search without names makes the steps of the search under any naming that confuses none. -/
theorem search_simulates_progress {T S : Type} {N : Naming T S} (lawful : N.Lawful)
    {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {Good : Progress T α (B S) ε → Prop} (keeps : N.Keeps rules Good) :
    Simulates (searchMachine rules) (progressMachine N rules) 1
      fun _ v c => Good c ∧ N.view c = v where
  seen := by
    rintro k _ c ⟨-, rfl⟩
    rfl
  next := by
    rintro k _ c v' ⟨good, rfl⟩ one
    rcases shape : c.pending with _ | ⟨e, rest⟩
    · simp [searchMachine, Naming.view, shape, Naming.viewPending] at one
    · have moved : (progressMachine N rules).next c = some (step N rules c) := by
        simp only [progressMachine, shape]
      refine ⟨1, step N rules c, k, by rw [Machine.run_one, moved], ⟨keeps.step c good, ?_⟩,
        by omega⟩
      rw [view_step lawful natural c (keeps.fits c good)]
      simpa [searchMachine, Naming.view, shape, Naming.viewPending] using one
  stop := by
    rintro k _ c ⟨-, rfl⟩ stopped
    refine ⟨0, c, rfl, ?_, rfl⟩
    rcases shape : c.pending with _ | ⟨e, rest⟩
    · simp only [progressMachine, shape]
    · simp [searchMachine, Naming.view, shape, Naming.viewPending] at stopped

/-- And the other way round: a search under a naming that confuses none makes the steps of the
search without names. -/
theorem progress_simulates_search {T S : Type} {N : Naming T S} (lawful : N.Lawful)
    {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {Good : Progress T α (B S) ε → Prop} (keeps : N.Keeps rules Good) :
    Simulates (progressMachine N rules) (searchMachine rules) 1
      fun _ c v => Good c ∧ N.view c = v where
  seen := by
    rintro k c _ ⟨-, rfl⟩
    rfl
  next := by
    rintro k c _ c' ⟨good, rfl⟩ one
    rcases shape : c.pending with _ | ⟨e, rest⟩
    · simp [progressMachine, shape] at one
    · have moved : step N rules c = c' := by simpa [progressMachine, shape] using one
      subst moved
      refine ⟨1, viewStep rules (N.view c), k, ?_,
        ⟨keeps.step c good, view_step lawful natural c (keeps.fits c good)⟩, by omega⟩
      rw [Machine.run_one]
      simp only [searchMachine, Naming.view, shape, Naming.viewPending]
  stop := by
    rintro k c _ ⟨-, rfl⟩ stopped
    refine ⟨0, _, rfl, ?_, rfl⟩
    rcases shape : c.pending with _ | ⟨e, rest⟩
    · simp [searchMachine, Naming.view, shape, Naming.viewPending]
    · simp [progressMachine, shape] at stopped

/-- **A stack is the search without names.** Taking a dead place away is no step of the search, and
is paid by the commitment that left it. -/
theorem stack_simulates {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {nested : ℕ → B Height → Prop} (nesting : ∀ found, Nesting (rules found) nested) :
    Simulates (stackMachine rules) (searchMachine rules) 2 fun k m v =>
      Stacked nested m.search.pending ∧ heights.view m.search = v ∧ dead m.places ≤ k where
  seen := by
    rintro k m _ ⟨-, rfl, -⟩
    rfl
  next := by
    rintro k m _ m' ⟨stacked, rfl, enough⟩ one
    rcases shape : m.places with _ | ⟨p, below⟩
    · simp [stackMachine, shape] at one
    · have same : stackStep rules m = m' := by simpa [stackMachine, shape] using one
      subst same
      have searched := search_stackStep rules m
      cases idle : m.idle with
      | true =>
          rw [idle, ite_eq_left rfl] at searched
          refine ⟨0, _, dead (stackStep rules m).places, rfl,
            ⟨searched ▸ stacked, congrArg heights.view searched, le_rfl⟩, ?_⟩
          rcases m with ⟨found, places, raised⟩
          dsimp only at shape
          subst shape
          rcases p with _ | x
          · simp only [stackStep, dead, List.countP_cons, Option.isNone_none, ite_true] at enough ⊢
            omega
          · simp [Stack.idle] at idle
      | false =>
          rw [idle] at searched
          simp only [Bool.false_eq_true, ite_false] at searched
          have keeps := heights_keep nesting
          have waits : (searchMachine rules).next (heights.view m.search) =
              some (viewStep rules (heights.view m.search)) := by
            rcases m with ⟨found, places, raised⟩
            dsimp only at shape
            subst shape
            rcases p with _ | x
            · simp [Stack.idle] at idle
            · simp [searchMachine, Naming.view, Stack.search, tagged, Naming.viewPending]
          refine ⟨1, viewStep rules (heights.view m.search), dead (stackStep rules m).places,
            by rw [Machine.run_one, waits],
            ⟨searched ▸ keeps.step m.search stacked, ?_, le_rfl⟩, ?_⟩
          · rw [searched, view_step heights_lawful natural m.search (keeps.fits m.search stacked)]
          · have := dead_stackStep_le rules m
            omega
  stop := by
    rintro k m _ ⟨-, rfl, -⟩ stopped
    refine ⟨0, _, rfl, ?_, rfl⟩
    rcases shape : m.places with _ | ⟨p, below⟩
    · simp [searchMachine, Naming.view, Stack.search, shape, tagged, Naming.viewPending]
    · simp [stackMachine, shape] at stopped

end Machines

/-! ### What every step keeps -/

section Properties

variable {B : Type → Type} [Scoped B] {α ε : Type} {P : ∀ {S : Type}, B S → Prop}

theorem mem_splitSeen {n : ℕ} {xs : List (α ⊕ B (Option Cover))} {b : B Cover}
    (member : .inr b ∈ splitSeen n xs) : ∃ b' f, .inr b' ∈ xs ∧ b = rename f b' := by
  induction xs with
  | nil => simp [splitSeen] at member
  | cons x xs ih =>
      rcases List.mem_cons.mp member with same | member
      · cases x with
        | inl a => simp at same
        | inr b' => exact ⟨b', _, List.mem_cons_self .., Sum.inr.inj same⟩
      · obtain ⟨b', f, inside, same⟩ := ih member
        exact ⟨b', f, List.mem_cons_of_mem _ inside, same⟩

theorem mem_strikeWaiting {marks : List Bool} {xs : List (α ⊕ B Cover)} {b : B Cover}
    (member : .inr b ∈ strikeWaiting marks xs) : ∃ b' f, .inr b' ∈ xs ∧ b = rename f b' := by
  induction xs generalizing marks with
  | nil => rcases marks with _ | ⟨_ | _, _⟩ <;> simp [strikeWaiting] at member
  | cons x xs ih =>
      have there (inside : .inr b ∈ xs) : ∃ b' f, .inr b' ∈ x :: xs ∧ b = rename f b' :=
        ⟨b, id, List.mem_cons_of_mem _ inside, (Scoped.rename_id b).symm⟩
      rcases marks with _ | ⟨_ | _, marks⟩
      · exact ⟨b, id, member, (Scoped.rename_id b).symm⟩
      · rcases List.mem_cons.mp member with same | member
        · cases x with
          | inl a => simp at same
          | inr b' => exact ⟨b', _, List.mem_cons_self .., Sum.inr.inj same⟩
        · obtain ⟨b', f, inside, same⟩ := ih member
          exact ⟨b', f, List.mem_cons_of_mem _ inside, same⟩
      · obtain ⟨b', f, inside, same⟩ := ih member
        exact ⟨b', f, List.mem_cons_of_mem _ inside, same⟩

/-- **A property that every move keeps, and that is blind to the names of scopes, is kept by every
step of the search.** -/
theorem all_viewStep (rename_iff : ∀ {S T : Type} (f : S → T) (b : B S), P (rename f b) ↔ P b)
    {rules : List α → Rules B α ε} (v : Seen B α ε)
    (move : ∀ b, P b → (rules v.found Cover b).All P) (all : ∀ b, .inr b ∈ v.waiting → P b) :
    ∀ b, .inr b ∈ (viewStep rules v).waiting → P b := by
  rcases v with ⟨found, _ | ⟨a | b, rest⟩, raised⟩
  · exact all
  · exact fun b member => all b (List.mem_cons_of_mem _ member)
  · have others : ∀ b, .inr b ∈ rest → P b := fun b member =>
      all b (List.mem_cons_of_mem _ member)
    have kept := move b (all b (List.mem_cons_self ..))
    dsimp only at kept
    simp only [viewStep]
    cases shape : rules found Cover b with
    | answer a => exact others
    | raise e => simp [Seen.act]
    | next b' =>
        rw [shape] at kept
        intro c member
        rcases List.mem_cons.mp member with same | member
        · exact Sum.inr.inj same ▸ kept
        · exact others c member
    | split xs =>
        rw [shape] at kept
        intro c member
        rcases List.mem_append.mp member with member | member
        · obtain ⟨b', f, inside, rfl⟩ := mem_splitSeen member
          exact (rename_iff f b').mpr (kept b' inside)
        · exact others c member
    | fork b₁ b₂ =>
        rw [shape] at kept
        intro c member
        rcases List.mem_cons.mp member with same | member
        · exact Sum.inr.inj same ▸ (rename_iff _ _).mpr kept.1
        · rcases List.mem_cons.mp member with same | member
          · exact Sum.inr.inj same ▸ kept.2
          · exact others c member
    | commit s b' =>
        rw [shape] at kept
        intro c member
        rcases List.mem_cons.mp member with same | member
        · exact Sum.inr.inj same ▸ (rename_iff _ _).mpr kept
        · obtain ⟨b', f, inside, rfl⟩ := mem_strikeWaiting member
          exact (rename_iff f b').mpr (others b' inside)

end Properties

/-! ## Marks for places that stand for several -/

/-- Each mark as often as its place has parts. -/
def spread : List ℕ → List Bool → List Bool
  | size :: sizes, mark :: marks => List.replicate size mark ++ spread sizes marks
  | _, _ => []

@[simp] theorem spread_nil_left (marks : List Bool) : spread [] marks = [] := by
  cases marks <;> rfl

@[simp] theorem spread_nil_right (sizes : List ℕ) : spread sizes [] = [] := by
  cases sizes <;> rfl

theorem spread_append {sizes : List ℕ} {marks : List Bool} (same : sizes.length = marks.length)
    (sizes' : List ℕ) (marks' : List Bool) :
    spread (sizes ++ sizes') (marks ++ marks') = spread sizes marks ++ spread sizes' marks' := by
  induction sizes generalizing marks with
  | nil =>
      cases marks with
      | nil => simp
      | cons mark marks => simp at same
  | cons size sizes ih =>
      cases marks with
      | nil => simp at same
      | cons mark marks =>
          simp only [List.cons_append, spread, ih (by simpa using same), List.append_assoc]

theorem spread_replicate (sizes : List ℕ) (mark : Bool) :
    spread sizes (List.replicate sizes.length mark) = List.replicate sizes.sum mark := by
  induction sizes with
  | nil => rfl
  | cons size sizes ih =>
      simp only [List.length_cons, List.replicate_succ, spread, ih, List.sum_cons,
        List.replicate_add]

theorem strike_nil_left {X : Type} (xs : List X) : strike [] xs = xs := by cases xs <;> rfl

theorem strike_nil_right {X : Type} (marks : List Bool) : strike marks ([] : List X) = [] := by
  rcases marks with _ | ⟨_ | _, _⟩ <;> rfl

theorem strike_append_true {X : Type} (gone : List X) (marks : List Bool) (xs : List X) :
    strike (List.replicate gone.length true ++ marks) (gone ++ xs) = strike marks xs := by
  induction gone with
  | nil => rfl
  | cons x gone ih =>
      simpa only [List.length_cons, List.replicate_succ, List.cons_append, strike] using ih

theorem strike_append_false {X : Type} (kept : List X) (marks : List Bool) (xs : List X) :
    strike (List.replicate kept.length false ++ marks) (kept ++ xs) = kept ++ strike marks xs := by
  induction kept with
  | nil => rfl
  | cons x kept ih =>
      simp only [List.length_cons, List.replicate_succ, List.cons_append, strike, ih]

/-- Leaving places out and spreading marks commute. -/
theorem strike_spread (sizes : List ℕ) (marks marks' : List Bool) :
    strike (spread sizes marks) (spread sizes marks') =
      spread (strike marks sizes) (strike marks marks') := by
  induction sizes generalizing marks marks' with
  | nil => simp [strike_nil_right]
  | cons size sizes ih =>
      cases marks with
      | nil => simp [strike_nil_left]
      | cons mark marks =>
          cases marks' with
          | nil => simp [strike_nil_right]
          | cons mark' marks' =>
              cases mark with
              | true =>
                  have law := strike_append_true (List.replicate size mark') (spread sizes marks)
                    (spread sizes marks')
                  rw [List.length_replicate] at law
                  simp only [spread, strike, law, ih]
              | false =>
                  have law := strike_append_false (List.replicate size mark') (spread sizes marks)
                    (spread sizes marks')
                  rw [List.length_replicate] at law
                  simp only [spread, strike, law, ih]

/-- A cover, over places that stand for several. -/
def Cover.spread (sizes : List ℕ) (c : Cover) : Cover := (c.1, Commitment.spread sizes c.2)

theorem Cover.strike_spread (sizes : List ℕ) (marks : List Bool) (c : Cover) :
    Cover.strike (Commitment.spread sizes marks) (Cover.spread sizes c) =
      Cover.spread (Commitment.strike marks sizes) (Cover.strike marks c) := by
  simp only [Cover.spread, Cover.strike, Commitment.strike_spread]

/-! ## What the branches of a search stand for -/

section Blocks

variable {B' B : Type → Type} {α : Type}

/-- Branches on the left, and on the right what they stand for, one after the other. An answer
stands for itself. -/
inductive Blocks {S : Type} (stands : B' S → List (α ⊕ B S) → Prop) :
    List (α ⊕ B' S) → List (α ⊕ B S) → Prop
  | nil : Blocks stands [] []
  | answer {a : α} {xs : List (α ⊕ B' S)} {ys : List (α ⊕ B S)} :
      Blocks stands xs ys → Blocks stands (.inl a :: xs) (.inl a :: ys)
  | branch {b : B' S} {zs ys : List (α ⊕ B S)} {xs : List (α ⊕ B' S)} :
      stands b zs → Blocks stands xs ys → Blocks stands (.inr b :: xs) (zs ++ ys)

/-- One branch, alone. -/
theorem Blocks.one {S : Type} {stands : B' S → List (α ⊕ B S) → Prop} {b : B' S}
    {zs : List (α ⊕ B S)} (here : stands b zs) : Blocks stands [.inr b] zs := by
  simpa using Blocks.branch here .nil

/-- Branches that stand for one branch each. -/
theorem Blocks.map {S X : Type} {stands : B' S → List (α ⊕ B S) → Prop} (f : X → B' S) (g : X → B S)
    (xs : List X) (each : ∀ x ∈ xs, stands (f x) [.inr (g x)]) :
    Blocks stands (xs.map fun x => .inr (f x)) (xs.map fun x => .inr (g x)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
      exact .branch (each x (List.mem_cons_self ..)) (ih fun y member =>
        each y (List.mem_cons_of_mem _ member))

end Blocks

section Waits

variable {B' B : Type → Type} [Scoped B'] [Scoped B] {α : Type}

theorem map_renameItem {S T U : Type} (g : T → U) (f : S → T) (xs : List (α ⊕ B S)) :
    (xs.map (renameItem f)).map (renameItem g) = xs.map (renameItem (g ∘ f)) := by
  rw [List.map_map]
  exact List.map_congr_left fun x _ => renameItem_renameItem g f x

/-- The branches that wait, each with what it stands for among the branches on the right. The number
of these is its size. A scope on the left covers all that a place stands for, or nothing of it. -/
inductive Waits (stands : B' Cover → List (α ⊕ B Cover) → Prop) :
    List (α ⊕ B' Cover) → List ℕ → List (α ⊕ B Cover) → Prop
  | nil : Waits stands [] [] []
  | answer {a : α} {xs : List (α ⊕ B' Cover)} {sizes : List ℕ} {ys : List (α ⊕ B Cover)} :
      Waits stands xs sizes ys → Waits stands (.inl a :: xs) (1 :: sizes) (.inl a :: ys)
  | branch {b : B' Cover} {zs : List (α ⊕ B Cover)} {xs : List (α ⊕ B' Cover)} {sizes : List ℕ}
      {ys : List (α ⊕ B Cover)} :
      stands b zs → Waits stands xs sizes ys →
        Waits stands (.inr b :: xs) (zs.length :: sizes)
          (splitSeen ys.length (zs.map (renameItem (some ∘ Cover.spread sizes))) ++ ys)

theorem length_splitSeen (n : ℕ) (xs : List (α ⊕ B (Option Cover))) :
    (splitSeen n xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [splitSeen, List.length_cons, ih]

/-- A split may be made in two parts. -/
theorem splitSeen_append (n : ℕ) (us vs : List (α ⊕ B (Option Cover))) :
    splitSeen n (us ++ vs) =
      splitSeen (vs.length + n) (us.map (renameItem (some ∘ splitCover n vs.length))) ++
        splitSeen n vs := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      simp only [List.cons_append, List.map_cons, splitSeen, ih, List.length_append,
        List.length_map, renameItem_renameItem, List.cons.injEq, and_true]
      refine congrArg (fun f => renameItem f u) (funext fun o => ?_)
      cases o <;> simp only [splitCover, Function.comp_apply, List.replicate_add, List.append_assoc]

/-- A split into one branch that names nothing new. -/
theorem splitSeen_one (n : ℕ) (f : Cover → Cover) (b : B Cover) :
    splitSeen (α := α) n ([.inr b].map (renameItem (some ∘ f))) = [.inr (rename f b)] := by
  simp only [List.map_cons, List.map_nil, splitSeen, List.length_nil, renameItem_inr,
    Scoped.rename_rename, List.cons.injEq, and_true, Sum.inr.injEq]
  exact congrArg (fun g => rename g b) (funext fun c => splitCover_only n (f c))

theorem strikeWaiting_true (gone : List (α ⊕ B Cover)) (marks : List Bool)
    (xs : List (α ⊕ B Cover)) :
    strikeWaiting (List.replicate gone.length true ++ marks) (gone ++ xs) =
      strikeWaiting marks xs := by
  induction gone with
  | nil => rfl
  | cons x gone ih =>
      simpa only [List.length_cons, List.replicate_succ, List.cons_append, strikeWaiting] using ih

/-- A split that a commitment leaves standing. -/
theorem strikeWaiting_false (us : List (α ⊕ B Cover)) (marks : List Bool)
    (ys : List (α ⊕ B Cover)) :
    strikeWaiting (List.replicate us.length false ++ marks)
        (splitSeen ys.length (us.map (renameItem some)) ++ ys) =
      splitSeen (strikeWaiting marks ys).length
          (us.map (renameItem (some ∘ Cover.strike marks))) ++ strikeWaiting marks ys := by
  induction us with
  | nil => rfl
  | cons u us ih =>
      simp only [List.length_cons, List.replicate_succ, List.cons_append, List.map_cons, splitSeen,
        strikeWaiting, ih, List.length_map, renameItem_renameItem, List.cons.injEq, and_true]
      refine congrArg (fun f => renameItem f u) (funext fun c => ?_)
      have law := strike_append_false (List.replicate us.length c.1) marks c.2
      rw [List.length_replicate] at law
      simp only [Function.comp_apply, splitCover, Cover.strike, law]

variable {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop}

/-- One branch for one branch, and nothing waits. -/
theorem Waits.alone {S : Type} (covered : S → Bool) {b : B' S} {b' : B S}
    (here : stands Cover (rename (fun s => (covered s, [])) b)
      [.inr (rename (fun s => (covered s, [])) b')]) :
    Waits (stands Cover) [.inr (rename (fun s => (covered s, [])) b)] [1]
      [.inr (rename (fun s => (covered s, [])) b')] := by
  have waits := Waits.branch here .nil
  rw [splitSeen_one, Scoped.rename_rename] at waits
  exact waits

theorem spread_ones {X : Type} (xs : List X) (marks : List Bool)
    (same : xs.length = marks.length) : spread (xs.map fun _ => 1) marks = marks := by
  induction xs generalizing marks with
  | nil => rw [List.eq_nil_of_length_eq_zero same.symm]; rfl
  | cons x xs ih =>
      cases marks with
      | nil => simp at same
      | cons mark marks =>
          simp only [List.map_cons, spread, ih marks (Nat.succ.inj same), List.replicate_one,
            List.singleton_append]

/-- **Every branch that waits, held in another form, stands for itself**, if one branch does. -/
theorem Waits.of_reading {T S : Type} (r : Reading B B')
    (itself : ∀ b : B Cover, stands Cover (r.read b) [.inr b]) (N : Naming T S)
    (pending : List (T × (α ⊕ B S))) :
    Waits (stands Cover) ((N.viewPending pending).map (r.item id)) (pending.map fun _ => 1)
      (N.viewPending pending) := by
  induction pending with
  | nil => exact .nil
  | cons e rest ih =>
      obtain ⟨t, a | b⟩ := e
      · exact .answer ih
      · have waits := Waits.branch (itself (rename (N.cover t (rest.map Prod.fst)) b)) ih
        have same : Cover.spread (rest.map fun _ => 1) ∘ N.cover t (rest.map Prod.fst) =
            N.cover t (rest.map Prod.fst) :=
          funext fun s => congrArg (Prod.mk (N.covers s t))
            (spread_ones rest ((rest.map Prod.fst).map (N.covers s))
              (by simp only [List.length_map]))
        rw [splitSeen_one, Scoped.rename_rename, same] at waits
        exact waits

omit [Scoped B'] in
theorem Waits.lengths {xs : List (α ⊕ B' Cover)} {sizes : List ℕ} {ys : List (α ⊕ B Cover)}
    (waits : Waits (stands Cover) xs sizes ys) :
    sizes.length = xs.length ∧ sizes.sum = ys.length := by
  induction waits with
  | nil => exact ⟨rfl, rfl⟩
  | answer _ ih =>
      refine ⟨by simp only [List.length_cons, ih.1], ?_⟩
      simp only [List.sum_cons, List.length_cons, ih.2]
      omega
  | branch _ _ ih =>
      exact ⟨by simp only [List.length_cons, ih.1], by
        simp only [List.sum_cons, ih.2, List.length_append, length_splitSeen, List.length_map]⟩

/-- **Commitments.** What is left of the branches on the left stands for what is left on the right,
where every part of a place that goes is gone. -/
theorem Waits.strike
    (renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {zs : List (α ⊕ B S)}, stands S b zs →
      stands T (rename f b) (zs.map (renameItem f)))
    {xs : List (α ⊕ B' Cover)} {sizes : List ℕ} {ys : List (α ⊕ B Cover)}
    (waits : Waits (stands Cover) xs sizes ys) (marks : List Bool) :
    Waits (stands Cover) (strikeWaiting marks xs) (Commitment.strike marks sizes)
      (strikeWaiting (spread sizes marks) ys) := by
  induction waits generalizing marks with
  | nil =>
      have none {X : Type → Type} [Scoped X] :
          strikeWaiting marks ([] : List (α ⊕ X Cover)) = [] := by
        rcases marks with _ | ⟨_ | _, _⟩ <;> rfl
      have none' : strikeWaiting (spread [] marks) ([] : List (α ⊕ B Cover)) = [] := by
        rw [spread_nil_left]
        rfl
      rw [none, none', strike_nil_right]
      exact .nil
  | @answer a xs sizes ys waits ih =>
      rcases marks with _ | ⟨_ | _, marks⟩
      · exact .answer waits
      · exact .answer (ih marks)
      · exact ih marks
  | @branch b zs xs sizes ys here waits ih =>
      rcases marks with _ | ⟨_ | _, marks⟩
      · exact .branch here waits
      · have left := strikeWaiting_false (zs.map (renameItem (Cover.spread sizes)))
          (spread sizes marks) ys
        rw [List.length_map, map_renameItem, map_renameItem] at left
        have shape : spread (zs.length :: sizes) (false :: marks) =
            List.replicate zs.length false ++ spread sizes marks := rfl
        rw [shape, left]
        have moved := Waits.branch (renamed (Cover.strike marks) here) (ih marks)
        rw [List.length_map, map_renameItem] at moved
        have names : (some ∘ Cover.spread (Commitment.strike marks sizes)) ∘ Cover.strike marks =
            (some ∘ Cover.strike (spread sizes marks)) ∘ Cover.spread sizes := by
          funext c
          exact congrArg some (Cover.strike_spread sizes marks c).symm
        rw [names] at moved
        exact moved
      · have gone := strikeWaiting_true
          (splitSeen ys.length (zs.map (renameItem (some ∘ Cover.spread sizes))))
          (spread sizes marks) ys
        rw [length_splitSeen, List.length_map] at gone
        have shape : spread (zs.length :: sizes) (true :: marks) =
            List.replicate zs.length true ++ spread sizes marks := rfl
        rw [shape, gone]
        exact ih marks

/-- **Splits.** The branches of a split, put before branches that wait. -/
theorem Waits.split
    (renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {zs : List (α ⊕ B S)}, stands S b zs →
      stands T (rename f b) (zs.map (renameItem f)))
    {rest : List (α ⊕ B' Cover)} {sizes : List ℕ} {ys : List (α ⊕ B Cover)}
    (waits : Waits (stands Cover) rest sizes ys)
    {xs' : List (α ⊕ B' (Option Cover))} {xs : List (α ⊕ B (Option Cover))}
    (blocks : Blocks (stands (Option Cover)) xs' xs) :
    ∃ more : List ℕ, more.length = xs'.length ∧ more.sum = xs.length ∧
      Waits (stands Cover) (splitSeen rest.length xs' ++ rest) (more ++ sizes)
        (splitSeen ys.length (xs.map (renameItem (Option.map (Cover.spread sizes)))) ++ ys) := by
  obtain ⟨left, right⟩ := waits.lengths
  induction blocks with
  | nil => exact ⟨[], rfl, rfl, waits⟩
  | @answer a xs' xs _ ih =>
      obtain ⟨more, length, sum, waits'⟩ := ih
      refine ⟨1 :: more, by simp only [List.length_cons, length], ?_, .answer waits'⟩
      simp only [List.sum_cons, List.length_cons, sum]
      omega
  | @branch b zs xs xs' here _ ih =>
      obtain ⟨more, length, sum, waits'⟩ := ih
      refine ⟨zs.length :: more, by simp only [List.length_cons, length],
        by simp only [List.sum_cons, List.length_append, sum], ?_⟩
      have moved := Waits.branch (renamed (splitCover rest.length xs'.length) here) waits'
      rw [List.length_map, map_renameItem, List.length_append, length_splitSeen,
        List.length_map] at moved
      have names : (some ∘ Cover.spread (more ++ sizes)) ∘ splitCover rest.length xs'.length =
          (some ∘ splitCover ys.length xs.length) ∘ Option.map (Cover.spread sizes) := by
        funext o
        refine congrArg some ?_
        rw [← length, ← sum, ← left, ← right]
        cases o with
        | none =>
            have law := spread_append (sizes := more) (marks := List.replicate more.length true)
              (by simp) sizes (List.replicate sizes.length false)
            simp only [splitCover, Cover.spread, Option.map_none, law, spread_replicate]
        | some c =>
            have law := spread_append (sizes := more) (marks := List.replicate more.length c.1)
              (by simp) sizes c.2
            simp only [splitCover, Cover.spread, Option.map_some, law, spread_replicate]
      rw [names] at moved
      have split := splitSeen_append ys.length
        (zs.map (renameItem (Option.map (Cover.spread sizes))))
        (xs.map (renameItem (Option.map (Cover.spread sizes))))
      rw [List.length_map, map_renameItem] at split
      rw [List.map_append, split, List.append_assoc]
      exact moved

end Waits

/-! ## The local condition -/

section Simulation

variable {B' B : Type → Type} [Scoped B'] [Scoped B] {α ε : Type}

/-- **The same move**, up to what the new branches stand for. -/
inductive Move.Matches (stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop) {S : Type} :
    Move B' α ε S → Move B α ε S → Prop
  | answer (a : α) : Move.Matches stands (.answer a) (.answer a)
  | raise (e : ε) : Move.Matches stands (.raise e) (.raise e)
  | next {b' : B' S} {b : B S} :
      stands S b' [.inr b] → Move.Matches stands (.next b') (.next b)
  | split {xs' : List (α ⊕ B' (Option S))} {xs : List (α ⊕ B (Option S))} :
      Blocks (stands (Option S)) xs' xs → Move.Matches stands (.split xs') (.split xs)
  | fork {b₁' : B' (Inside S)} {b₂' : B' S} {b₁ : B (Inside S)} {b₂ : B S} :
      stands (Inside S) b₁' [.inr b₁] → stands S b₂' [.inr b₂] →
        Move.Matches stands (.fork b₁' b₂') (.fork b₁ b₂)
  | commit {s : S} {b' : B' S} {b : B S} :
      stands S b' [.inr b] → Move.Matches stands (.commit s b') (.commit s b)

/-- **Some steps of the search amount to one move** of the branch `b`, whatever waits below it and
whatever its scopes cover. In between, the branch may have made other branches; when the steps are
done, nothing is left of them but what the move says. -/
def AmountsTo (rules : List α → Rules B α ε) (found : List α) (b : B Cover)
    (move : Move B α ε Cover) : Prop :=
  ∀ (f : Cover → Cover) (raised : Option ε) (rest : List (α ⊕ B Cover)), ∃ n, 0 < n ∧
    (searchMachine rules).run n ⟨found, .inr (rename f b) :: rest, raised⟩ =
      some (Seen.act found raised rest (move.rename f))

omit [Scoped B'] in
/-- One step of the search is the move that the rules give. -/
theorem amountsTo_move {rules : List α → Rules B α ε} {found : List α}
    (natural : (rules found).Natural) (b : B Cover) :
    AmountsTo rules found b (rules found Cover b) := by
  intro f raised rest
  refine ⟨1, Nat.one_pos, ?_⟩
  rw [Machine.run_one, ← natural Cover Cover f b]
  rfl

omit [Scoped B'] in
/-- Some steps that make the branch go on as `b'`, and then some steps of `b'`. -/
theorem AmountsTo.next {rules : List α → Rules B α ε} {found : List α} {b b' : B Cover}
    {move : Move B α ε Cover} (first : AmountsTo rules found b (.next b'))
    (second : AmountsTo rules found b' move) : AmountsTo rules found b move := by
  intro f raised rest
  obtain ⟨n, some_, ran⟩ := first f raised rest
  obtain ⟨n', -, ran'⟩ := second f raised rest
  exact ⟨n + n', by omega, Machine.run_trans ran ran'⟩

omit [Scoped B'] in
/-- To split into one branch that names nothing new is to go on. -/
theorem AmountsTo.split_one {rules : List α → Rules B α ε} {found : List α} {b b' : B Cover}
    (one : AmountsTo rules found b (.split [.inr (rename some b')])) :
    AmountsTo rules found b (.next b') := by
  intro f raised rest
  obtain ⟨n, some_, ran⟩ := one f raised rest
  refine ⟨n, some_, ran.trans (congrArg some ?_)⟩
  have names : rename (Option.map f) (rename some b') = rename some (rename f b') := by
    rw [Scoped.rename_rename, Scoped.rename_rename]
    rfl
  simp only [Move.rename, List.map_cons, List.map_nil, renameItem_inr, names, act_split_one]

/-- **What a move of a fast branch is** for the branches that the state stood for. With `0`: the
move changes only how these are written. With `1`: the state stood for one branch, and the move is
what some steps of the search on this branch amount to. -/
inductive Move.Follows (stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop)
    (rules : List α → Rules B α ε) (found : List α) :
    Move B' α ε Cover → List (α ⊕ B Cover) → ℕ → Prop
  | rewrite {b' : B' Cover} {xs : List (α ⊕ B Cover)} :
      stands Cover b' xs → Move.Follows stands rules found (.next b') xs 0
  | unfold {xs' : List (α ⊕ B' (Option Cover))} {xs : List (α ⊕ B Cover)} :
      Blocks (stands (Option Cover)) xs' (xs.map (renameItem some)) →
        Move.Follows stands rules found (.split xs') xs 0
  | steps {move : Move B' α ε Cover} {b : B Cover} {move' : Move B α ε Cover} :
      move.Matches stands move' → AmountsTo rules found b move' →
        Move.Follows stands rules found move [.inr b] 1

omit [Scoped B'] in
/-- The fast move is the move of the branch that the state stood for. -/
theorem Move.Follows.same {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop}
    {rules : List α → Rules B α ε} {found : List α} (natural : (rules found).Natural)
    {move : Move B' α ε Cover} {b : B Cover}
    (matching : move.Matches stands (rules found Cover b)) :
    move.Follows stands rules found [.inr b] 1 := .steps matching (amountsTo_move natural b)

/-- The credit of the branches in a list. -/
def credits {S : Type} (credit : ∀ S : Type, B' S → ℕ) (xs : List (α ⊕ B' S)) : ℕ :=
  (xs.map (Sum.elim (fun _ => 0) (credit S))).sum

/-- The credit of the branches after a move. -/
def Move.credit {S : Type} (credit : ∀ S : Type, B' S → ℕ) : Move B' α ε S → ℕ
  | .answer _ => 0
  | .next b => credit S b
  | .split xs => credits credit xs
  | .fork b₁ b₂ => credit (Inside S) b₁ + credit S b₂
  | .commit _ b => credit S b
  | .raise _ => 0

/-- **A simulation of branches.** `stands S b' xs`: the branch `b'` of the fast search stands for
the branches and answers `xs` of the other, whatever the names of the scopes are. Each move follows,
and has its time: it costs one unit of the credit that branches have, and a move that is a move of
the other search brings `s` new units. It is enough to look at scopes as what they cover. -/
structure BranchSimulation (fast : List α → Rules B' α ε) (rules : List α → Rules B α ε)
    (stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop) (credit : ∀ S : Type, B' S → ℕ)
    (s : ℕ) : Prop where
  renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs →
    stands T (rename f b) (xs.map (renameItem f))
  credit_renamed : ∀ {S T : Type} (f : S → T) (b : B' S), credit T (rename f b) = credit S b
  move : ∀ (found : List α) {b : B' Cover} {xs : List (α ⊕ B Cover)}, stands Cover b xs →
    ∃ c, (fast found Cover b).Follows stands rules found xs c ∧
      (fast found Cover b).credit credit + 1 ≤ credit Cover b + s * c

section Credits

variable {credit : ∀ S : Type, B' S → ℕ}

omit [Scoped B'] in
theorem credits_append {S : Type} (xs ys : List (α ⊕ B' S)) :
    credits credit (xs ++ ys) = credits credit xs + credits credit ys := by
  simp [credits]

theorem credits_renamed (same : ∀ {S T : Type} (f : S → T) (b : B' S),
    credit T (rename f b) = credit S b) {S T : Type} (f : S → T) (x : α ⊕ B' S) :
    credits credit [renameItem f x] = credits credit [x] := by
  cases x with
  | inl a => rfl
  | inr b => simp [credits, same]

omit [Scoped B'] in
theorem credits_cons {S : Type} (x : α ⊕ B' S) (xs : List (α ⊕ B' S)) :
    credits credit (x :: xs) = credits credit [x] + credits credit xs :=
  credits_append [x] xs

theorem credits_splitSeen (same : ∀ {S T : Type} (f : S → T) (b : B' S),
    credit T (rename f b) = credit S b) (n : ℕ) (xs : List (α ⊕ B' (Option Cover))) :
    credits credit (splitSeen n xs) = credits credit xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [splitSeen, credits_cons, credits_cons (x := x), credits_renamed same, ih]

theorem credits_strikeWaiting (same : ∀ {S T : Type} (f : S → T) (b : B' S),
    credit T (rename f b) = credit S b) (marks : List Bool) (xs : List (α ⊕ B' Cover)) :
    credits credit (strikeWaiting marks xs) ≤ credits credit xs := by
  induction xs generalizing marks with
  | nil => rcases marks with _ | ⟨_ | _, _⟩ <;> exact le_rfl
  | cons x xs ih =>
      rcases marks with _ | ⟨_ | _, marks⟩
      · exact le_rfl
      · rw [strikeWaiting, credits_cons, credits_cons (x := x), credits_renamed same]
        exact Nat.add_le_add_left (ih marks) _
      · rw [strikeWaiting, credits_cons (x := x)]
        exact (ih marks).trans (Nat.le_add_left _ _)

/-- No move makes credit out of what waits. -/
theorem credits_act (same : ∀ {S T : Type} (f : S → T) (b : B' S),
    credit T (rename f b) = credit S b) (found : List α) (raised : Option ε)
    (rest : List (α ⊕ B' Cover)) (move : Move B' α ε Cover) :
    credits credit (Seen.act found raised rest move).waiting ≤
      move.credit credit + credits credit rest := by
  cases move with
  | answer a => simp [Seen.act, Move.credit]
  | raise e => simp [Seen.act, credits]
  | next b => simp [Seen.act, Move.credit, credits]
  | split xs => simp only [Seen.act, credits_append, credits_splitSeen same, Move.credit, le_refl]
  | fork b₁ b₂ => simp [Seen.act, Move.credit, credits, same, Nat.add_assoc]
  | commit c b =>
      have less := credits_strikeWaiting same c.2 rest
      simp only [Seen.act, Move.credit]
      rw [credits_cons, show credits (α := α) credit [.inr (rename (Cover.strike c.2) b)] =
        credit Cover b by simp [credits, same]]
      omega

end Credits

/-- What the covers of the first branch of a fork are, over places that stand for several. -/
theorem spread_forkCover {sizes : List ℕ} {n m : ℕ} (length : sizes.length = n)
    (sum : sizes.sum = m) (o : Inside Cover) :
    Cover.spread (1 :: sizes) (forkCover n o) =
      forkCover m (Inside.map (Cover.spread sizes) o) := by
  subst length sum
  cases o <;> simp [Cover.spread, forkCover, Inside.map, spread, spread_replicate]

/-- One move of the fast search, on the search it stands for. -/
theorem follows_act {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop}
    (renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs →
      stands T (rename f b) (xs.map (renameItem f)))
    {rules : List α → Rules B α ε} {found : List α} (raised : Option ε)
    {move : Move B' α ε Cover} {xs : List (α ⊕ B Cover)} {c : ℕ}
    (follows : move.Follows stands rules found xs c) {rest : List (α ⊕ B' Cover)}
    {sizes : List ℕ} {ys : List (α ⊕ B Cover)} (waits : Waits (stands Cover) rest sizes ys) :
    ∃ n v, c ≤ n ∧ (searchMachine rules).run n
        ⟨found, splitSeen ys.length (xs.map (renameItem (some ∘ Cover.spread sizes))) ++ ys,
          raised⟩ = some v ∧
      (Seen.act found raised rest move).found = v.found ∧
      (Seen.act found raised rest move).raised = v.raised ∧
      ∃ sizes',
        Waits (stands Cover) (Seen.act found raised rest move).waiting sizes' v.waiting := by
  obtain ⟨left, right⟩ := waits.lengths
  -- what a branch that stands for one looks like above the branches that wait
  have alone : ∀ {b' : B' Cover} {b : B Cover}, stands Cover b' [.inr b] →
      Waits (stands Cover) (.inr b' :: rest) (1 :: sizes)
        (.inr (rename (Cover.spread sizes) b) :: ys) := by
    intro b' b here
    have := Waits.branch here waits
    rwa [splitSeen_one] at this
  cases follows with
  | rewrite here => exact ⟨0, _, le_rfl, rfl, rfl, rfl, _, .branch here waits⟩
  | unfold blocks =>
      obtain ⟨more, -, -, waits'⟩ := waits.split renamed blocks
      rw [map_renameItem] at waits'
      exact ⟨0, _, le_rfl, rfl, rfl, rfl, _, waits'⟩
  | @steps _ b move' same amounts =>
      obtain ⟨n, some_step, is⟩ := amounts (Cover.spread sizes) raised ys
      rw [splitSeen_one]
      cases same with
      | answer a => exact ⟨n, _, some_step, is, rfl, rfl, _, waits⟩
      | raise e => exact ⟨n, _, some_step, is, rfl, rfl, _, .nil⟩
      | next here => exact ⟨n, _, some_step, is, rfl, rfl, _, alone here⟩
      | split blocks =>
          obtain ⟨more, -, -, waits'⟩ := waits.split renamed blocks
          exact ⟨n, _, some_step, is, rfl, rfl, _, waits'⟩
      | @fork b₁' b₂' b₁ b₂ first second =>
          refine ⟨n, _, some_step, is, rfl, rfl, 1 :: 1 :: sizes, ?_⟩
          have waits' := Waits.branch (renamed (forkCover rest.length) first) (alone second)
          rw [show [Sum.inr b₁].map (renameItem (α := α) (forkCover rest.length)) =
              [.inr (rename (forkCover rest.length) b₁)] from rfl, splitSeen_one,
            Scoped.rename_rename] at waits'
          simp only [Seen.act, Move.rename, Scoped.rename_rename]
          rw [show forkCover ys.length ∘ Inside.map (Cover.spread sizes) =
              Cover.spread (1 :: sizes) ∘ forkCover rest.length from
            funext fun o => (spread_forkCover left right o).symm]
          exact waits'
      | @commit s b' b₁ here =>
          refine ⟨n, _, some_step, is, rfl, rfl, 1 :: strike s.2 sizes, ?_⟩
          have waits' := Waits.branch (renamed (Cover.strike s.2) here) (waits.strike renamed s.2)
          rw [show [Sum.inr b₁].map (renameItem (α := α) (Cover.strike s.2)) =
              [.inr (rename (Cover.strike s.2) b₁)] from rfl, splitSeen_one, Scoped.rename_rename]
            at waits'
          simp only [Seen.act, Move.rename, Scoped.rename_rename]
          rw [show Cover.strike (Cover.spread sizes s).2 ∘ Cover.spread sizes =
              Cover.spread (strike s.2 sizes) ∘ Cover.strike s.2 from
            funext fun c => Cover.strike_spread sizes s.2 c]
          exact waits'

/-- **A simulation of branches is a simulation of searches.** What has been looked at is one move of
one branch. The searches are then the same in all that they show, with every alternative and every
commitment in its place, and the time is accounted for. -/
theorem BranchSimulation.simulates {fast : List α → Rules B' α ε} {rules : List α → Rules B α ε}
    {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop} {credit : ∀ S : Type, B' S → ℕ} {s : ℕ}
    (sim : BranchSimulation fast rules stands credit s) (positive : 0 < s) :
    Simulates (searchMachine fast) (searchMachine rules) s fun k v' v =>
      v'.found = v.found ∧ v'.raised = v.raised ∧
        (∃ sizes, Waits (stands Cover) v'.waiting sizes v.waiting) ∧
        credits credit v'.waiting ≤ k where
  seen := fun ⟨found, raised, _⟩ => Prod.ext found raised
  next := by
    rintro k ⟨found, waiting', raised⟩ ⟨_, waiting, _⟩ v' ⟨rfl, rfl, ⟨sizes, waits⟩, enough⟩ one
    dsimp only at waits enough
    cases waits with
    | nil => simp [searchMachine] at one
    | @answer a xs sizes ys waits =>
        simp only [searchMachine, viewStep, Option.some.injEq] at one
        subst one
        refine ⟨1, ⟨found ++ [a], ys, raised⟩, k, by rw [Machine.run_one]; rfl,
          ⟨rfl, rfl, ⟨sizes, waits⟩, ?_⟩, by omega⟩
        rw [credits_cons] at enough
        exact (Nat.le_add_left _ _).trans enough
    | @branch b zs xs sizes ys here waits =>
        simp only [searchMachine, viewStep, Option.some.injEq] at one
        subst one
        obtain ⟨c, follows, paid⟩ := sim.move found here
        obtain ⟨n, v, more, ran, sameFound, sameRaised, waits'⟩ :=
          follows_act sim.renamed raised follows waits
        refine ⟨n, v, _, ran, ⟨sameFound, sameRaised, waits', le_rfl⟩, ?_⟩
        have enough' := Nat.mul_le_mul_left s more
        have kept := credits_act sim.credit_renamed found raised xs (fast found Cover b)
        rw [credits_cons, show credits (α := α) credit [.inr b] = credit Cover b by
          simp [credits]] at enough
        omega
  stop := by
    rintro k ⟨found, waiting', raised⟩ ⟨_, waiting, _⟩ ⟨rfl, rfl, ⟨sizes, waits⟩, -⟩ stopped
    dsimp only at waits
    cases waits with
    | nil => exact ⟨0, _, rfl, rfl, rfl⟩
    | answer waits => simp [searchMachine] at stopped
    | branch here waits => simp [searchMachine] at stopped

end Simulation

/-! ## Axioms -/

#print axioms searchMachine_run
#print axioms same_answers
#print axioms search_simulates_progress
#print axioms progress_simulates_search
#print axioms stack_simulates
#print axioms all_viewStep
#print axioms Waits.strike
#print axioms Waits.split
#print axioms follows_act
#print axioms BranchSimulation.simulates

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment
