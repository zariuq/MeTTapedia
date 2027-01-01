module

public import Mettapedia.Machines.MixedExecution.OnStacks

/-!
# The same work as a tree and on stacks

`Machines.MixedExecution.Goals` writes what a program still has to do as a tree, and
`Machines.MixedExecution.OnStacks` keeps it on stacks of alternatives. This module proves that both do the
same.

## The idea

At each moment the tree lies on the stack in one way (`Runs`): the leaf where the work goes on is what is
being done, and the alternatives and boxes that hang to the right of the way to this leaf are the places of
the stack, from the inside to the outside. A part of the tree that waits, but has been begun before, lies on
the stack in pieces, too (`Waits`). Each step of the machine is one or more steps of the tree, and
afterwards the new tree lies on the new stack.

## What is proved

* `Stacks.Represents`: what stacks have to offer; `one_stack_represents`, `two_stacks_represent`: one stack
  for both machines does, and so do **two stacks with borders** (`Machines.MixedExecution.TwoStacks`).
* **`on_stacks`**, `on_two_stacks`: the machine on two stacks goes on for the general evaluator alone,
  whatever goals are done natively and whatever are handed over, at every moment and at any depth, and makes
  at most twice as many steps.
* **`same_on_two_stacks`**: nobody who watches can tell the two apart. The effects are the same and in the
  same order, none is lost and none is repeated; so are the answers, also if the machine goes back to a goal
  that was handed over after later goals have run; the error is the same, and the one runs for ever exactly
  if the other does. This holds with cuts and `once` across the borders, in both directions, and with
  collections whose answers come from the other machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

/-! ## What stacks have to offer -/

/-- **Stacks are right** if they do what is done on one list of places. `R` says which list the stacks
hold. -/
structure Stacks.Represents {σ W : Type*} (I : Stacks σ W) (R : σ → List (Side × W) → Prop) : Prop where
  put : ∀ {st places} (x : W), R st places → R (I.put x st) ((I.running st, x) :: places)
  pass : ∀ {st places}, R st places →
    R (I.pass st) places ∧ I.running (I.pass st) = (I.running st).other
  nothing : ∀ {st}, R st [] → I.newest st = none
  newest : ∀ {st s x places}, R st ((s, x) :: places) →
    ∃ st', I.newest st = some (x, st') ∧ I.running st' = s ∧ R st' places
  dropTo : ∀ {st places test x older}, R st places →
    OneStack.searchFor (I.running st) test places = some (x, older) →
      ∃ st', I.dropTo test st = some (x, st') ∧ I.running st' = I.running st ∧ R st' older
  change : ∀ {st places} (test : W → Bool) (f : W → W), R st places →
    R (I.change test f st) (OneStack.changeFirst (I.running st) test f places)
  clear : ∀ {st places}, R st places → R (I.clear st) []

theorem one_stack_represents (W : Type*) :
    (oneStack W).Represents fun o places => o.places = places where
  put x same := congrArg ((_, x) :: ·) same
  pass same := ⟨same, rfl⟩
  nothing {st} same := by
    obtain ⟨s, places⟩ := st
    cases same
    rfl
  newest {st _ _ _} same := by
    obtain ⟨s, places⟩ := st
    cases same
    exact ⟨_, rfl, rfl, rfl⟩
  dropTo {st _ _ _ _} same found := by
    obtain ⟨s, places⟩ := st
    cases same
    exact ⟨⟨s, _⟩, congrArg (Option.map _) found, rfl, rfl⟩
  change {st _} test f same := by
    obtain ⟨s, places⟩ := st
    cases same
    rfl
  clear _ := rfl

/-- **Two stacks with borders are right.** -/
theorem two_stacks_represent (W : Type*) : (twoStacks W).Represents InStep where
  put {t _} x step := by
    obtain ⟨s, mine, theirs⟩ := t
    exact .put x step
  pass {t _} step := by
    refine ⟨step.pass, ?_⟩
    change t.pass.running = t.running.other
    unfold TwoStacks.pass
    split <;> rfl
  nothing step := step.nothing
  newest step := step.goBack
  dropTo {t places test _ _} step found := by
    have cut := step.cut test
    change OneStack.searchFor t.running test places = _ at found
    rw [found] at cut
    exact cut
  change test f step := step.change test f
  clear {t _} _ := .empty t.running

theorem Stacks.Represents.goOn {σ W : Type*} {I : Stacks σ W} {R : σ → List (Side × W) → Prop}
    (right : I.Represents R) (s : Side) {st : σ} {places : List (Side × W)} (holds : R st places) :
    R (I.goOn s st) places ∧ I.running (I.goOn s st) = s := by
  unfold Stacks.goOn
  split
  · next same => exact ⟨holds, same⟩
  · next other =>
      obtain ⟨holds', now⟩ := right.pass holds
      refine ⟨holds', now.trans ?_⟩
      revert other
      cases I.running st <;> cases s <;> simp [Side.other]

/-! ## How a tree lies on a stack -/

section Layout

variable {G K B S A E X : Type*}

/-- Places on a stack. -/
abbrev Places (G K B S A E X : Type*) := List (Side × Waiting G K B S A E X)

/-- Something that can be done at once: no alternatives, no box and no goals after it. -/
def Work.IsLeaf : Work G K B S A E X → Prop
  | .andThen _ _ => False
  | .within _ _ => False
  | .either _ _ => False
  | _ => True

/-- All boxes here have numbers from `n` up. -/
def From (n : ℕ) (places : Places G K B S A E X) : Prop :=
  ∀ o m b dest, (o, Waiting.box m b dest) ∈ places → n ≤ m

/-- All boxes here have numbers below `n`. -/
def Below (n : ℕ) (places : Places G K B S A E X) : Prop :=
  ∀ o m b dest, (o, Waiting.box m b dest) ∈ places → m < n

/-- **How some work that waits lies on the stack**, if its answers go to `dest`: as a whole, if nobody has
begun it; as nothing, if it has nothing more to give; and otherwise in the pieces that are left. -/
inductive Waits : Work G K B S A E X → Receiver K → Places G K B S A E X → Prop
  | whole {w : Work G K B S A E X} {dest : Receiver K} (o : Side) :
      Waits w dest [(o, .alternative w dest)]
  | ends {dest : Receiver K} : Waits .ends dest []
  | andThen {w : Work G K B S A E X} {k : K} {dest : Receiver K} {places : Places G K B S A E X} :
      Waits w ⟨k :: dest.goals, dest.box⟩ places → Waits (.andThen w k) dest places
  | either {w v : Work G K B S A E X} {dest : Receiver K} {places places' : Places G K B S A E X} :
      Waits w dest places → Waits v dest places' → Waits (.either w v) dest (places ++ places')
  | within {w : Work G K B S A E X} {b : B} {dest : Receiver K} {places : Places G K B S A E X}
      {o : Side} {n : ℕ} : Waits w ⟨[], some (o, n)⟩ places → From (n + 1) places →
        Waits (.within w b) dest (places ++ [(o, .box n b dest)])

/-- **How some work that is being done lies on the stack**, if its answers go to `dest`: `leaf` is what is
done next, its answers go to `there`, and `places` are the alternatives and boxes of the work. -/
inductive Runs : Work G K B S A E X → Receiver K → Work G K B S A E X → Receiver K →
    Places G K B S A E X → Prop
  | here {w : Work G K B S A E X} {dest : Receiver K} : w.IsLeaf → Runs w dest w dest []
  | andThen {w leaf : Work G K B S A E X} {k : K} {dest there : Receiver K}
      {places : Places G K B S A E X} : Runs w ⟨k :: dest.goals, dest.box⟩ leaf there places →
        Runs (.andThen w k) dest leaf there places
  | either {w v leaf : Work G K B S A E X} {dest there : Receiver K}
      {places places' : Places G K B S A E X} : Runs w dest leaf there places →
        Waits v dest places' → Runs (.either w v) dest leaf there (places ++ places')
  | within {w leaf : Work G K B S A E X} {b : B} {dest there : Receiver K}
      {places : Places G K B S A E X} {o : Side} {n : ℕ} :
      Runs w ⟨[], some (o, n)⟩ leaf there places → From (n + 1) places →
        Runs (.within w b) dest leaf there (places ++ [(o, .box n b dest)])

/-! ### Numbers of boxes -/

theorem From.nil (n : ℕ) : From n ([] : Places G K B S A E X) := fun _ _ _ _ inside => nomatch inside

theorem Below.nil (n : ℕ) : Below n ([] : Places G K B S A E X) := fun _ _ _ _ inside => nomatch inside

theorem From.append {n : ℕ} {l l' : Places G K B S A E X} (first : From n l) (second : From n l') :
    From n (l ++ l') := fun o m b dest inside =>
  (List.mem_append.mp inside).elim (first o m b dest) (second o m b dest)

theorem Below.append {n : ℕ} {l l' : Places G K B S A E X} (first : Below n l) (second : Below n l') :
    Below n (l ++ l') := fun o m b dest inside =>
  (List.mem_append.mp inside).elim (first o m b dest) (second o m b dest)

theorem Below.left {n : ℕ} {l l' : Places G K B S A E X} (both : Below n (l ++ l')) : Below n l :=
  fun o m b dest inside => both o m b dest (List.mem_append_left _ inside)

theorem Below.right {n : ℕ} {l l' : Places G K B S A E X} (both : Below n (l ++ l')) : Below n l' :=
  fun o m b dest inside => both o m b dest (List.mem_append_right _ inside)

theorem From.mono {n m : ℕ} {l : Places G K B S A E X} (from_ : From n l) (le : m ≤ n) : From m l :=
  fun o j b dest inside => le.trans (from_ o j b dest inside)

theorem Below.mono {n m : ℕ} {l : Places G K B S A E X} (below : Below n l) (le : n ≤ m) : Below m l :=
  fun o j b dest inside => (below o j b dest inside).trans_le le

/-- An alternative is no box. -/
theorem From.alternative (n : ℕ) (o : Side) (w : Work G K B S A E X) (dest : Receiver K) :
    From n [(o, Waiting.alternative w dest)] := fun _ _ _ _ inside => by simp at inside

theorem Below.alternative (n : ℕ) (o : Side) (w : Work G K B S A E X) (dest : Receiver K) :
    Below n [(o, Waiting.alternative w dest)] := fun _ _ _ _ inside => by simp at inside

/-- A box is found by its number, if the boxes above it have greater ones. -/
theorem search_box {o : Side} {n : ℕ} {b : B} {dest : Receiver K} {above : Places G K B S A E X}
    (greater : From (n + 1) above) (older : Places G K B S A E X) :
    OneStack.searchFor o (Waiting.isBox n) (above ++ (o, .box n b dest) :: older) =
      some (.box n b dest, older) := by
  induction above with
  | nil => simp [OneStack.searchFor, Waiting.isBox]
  | cons p above ih =>
      obtain ⟨o', x⟩ := p
      have others := ih fun o m b dest inside => greater o m b dest (List.mem_cons_of_mem _ inside)
      cases x with
      | alternative w d => simpa [OneStack.searchFor, Waiting.isBox] using others
      | box m b' d =>
          have more := greater o' m b' d (List.mem_cons_self ..)
          have other : m ≠ n := by omega
          simpa [OneStack.searchFor, Waiting.isBox, other] using others

theorem change_box {o : Side} {n : ℕ} {b : B} (b' : B) {dest : Receiver K}
    {above : Places G K B S A E X} (greater : From (n + 1) above) (older : Places G K B S A E X) :
    OneStack.changeFirst o (Waiting.isBox n) (Waiting.become b') (above ++ (o, .box n b dest) :: older) =
      above ++ (o, .box n b' dest) :: older := by
  induction above with
  | nil => simp [OneStack.changeFirst, Waiting.isBox, Waiting.become]
  | cons p above ih =>
      obtain ⟨o', x⟩ := p
      have others := ih fun o m b dest inside => greater o m b dest (List.mem_cons_of_mem _ inside)
      cases x with
      | alternative w d => simpa [OneStack.changeFirst, Waiting.isBox] using others
      | box m b'' d =>
          have more := greater o' m b'' d (List.mem_cons_self ..)
          have other : m ≠ n := by omega
          simpa [OneStack.changeFirst, Waiting.isBox, other] using others

end Layout

/-! ## What a step does to the tree and to the stack -/

section Steps

variable {G K B S A E X : Type*} {P : Program G K B S A E X} {enter : List E → G → Work G K B S A E X}
  {past : List E} {n : ℕ} {t leaf x : Work G K B S A E X} {dest there : Receiver K}
  {places : Places G K B S A E X}

/-- The number of a box that lies here is below `n`. -/
theorem Below.last {o : Side} {m : ℕ} {b : B} {d : Receiver K}
    (names : Below n (places ++ [(o, Waiting.box m b d)])) : m < n :=
  names o m b d (List.mem_append_right _ (List.mem_singleton_self _))

/-- If the leaf goes on as other work, by a quiet step or with an effect, all else stays where it is. -/
theorem Runs.passes {f : Work G K B S A E X → Does (Work G K B S A E X) A E X}
    (goals : ∀ k w, P.thenGoals k (f w) = f (.andThen w k)) (box : ∀ b w, P.inBox b (f w) = f (.within w b))
    (other : ∀ v w, orElse v (f w) = f (.either w v)) (runs : Runs t dest leaf there places)
    (names : Below n places) (next : P.does enter past leaf = f x) :
    ∃ t', P.does enter past t = f t' ∧ ∀ {leaf' there' new}, Runs x there leaf' there' new →
      From n new → Runs t' dest leaf' there' (new ++ places) := by
  induction runs with
  | here _ => exact ⟨x, next, fun runs' _ => by rwa [List.append_nil]⟩
  | @andThen w leaf k dest there places _ ih =>
      obtain ⟨t', step, fits⟩ := ih names next
      exact ⟨.andThen t' k, by simp only [Program.does, step, goals],
        fun runs' new => .andThen (fits runs' new)⟩
  | @either w v leaf dest there places places' _ waits ih =>
      obtain ⟨t', step, fits⟩ := ih names.left next
      refine ⟨.either t' v, by simp only [Program.does, step, other], fun runs' new => ?_⟩
      rw [← List.append_assoc]
      exact .either (fits runs' new) waits
  | @within w leaf b dest there places o m _ greater ih =>
      obtain ⟨t', step, fits⟩ := ih names.left next
      refine ⟨.within t' b, by simp only [Program.does, step, box], fun runs' new => ?_⟩
      rw [← List.append_assoc]
      exact .within (fits runs' new) ((new.mono names.last).append greater)

/-- **The leaf gives an answer.** It goes to the first of the goals that come after it; or to the box around
it, which is found on the stack; or it leaves the work. What is left of the leaf waits as `left`. -/
theorem Runs.answered {a : A} (runs : Runs t dest leaf there places) (names : Below n places)
    (next : P.does enter past leaf = .answers a x) {left : Places G K B S A E X}
    (waits : Waits x there left) (noBox : ∀ m, From m left) :
    (there = dest ∧ ∃ t', P.does enter past t = .answers a t' ∧ Waits t' dest (left ++ places)) ∨
    (∃ k goals t', there.goals = k :: goals ∧ P.does enter past t = .works t' ∧
      ∀ {leaf' there' new}, Runs (P.after k a) ⟨goals, there.box⟩ leaf' there' new → From n new →
        Runs t' dest leaf' there' (new ++ (left ++ places))) ∨
    ∃ o m b out above older t', there = ⟨[], some (o, m)⟩ ∧
      left ++ places = above ++ (o, .box m b out) :: older ∧ From (m + 1) above ∧
        P.does enter past t = .works t' ∧
          ∀ {leaf' there' new}, Runs (P.answered b a).1 out leaf' there' new → From n new →
            Runs t' dest leaf' there' (new ++ (P.answered b a).2.elim older fun b' =>
              above ++ (o, .box m b' out) :: older) := by
  induction runs with
  | here _ => exact .inl ⟨rfl, x, next, by rwa [List.append_nil]⟩
  | @andThen w leaf k dest there places _ ih =>
      rcases ih names next waits with ⟨rfl, t', step, waits'⟩ | ⟨k', goals, t', same, step, fits⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inr (.inl ⟨k, dest.goals, .either (P.after k a) (.andThen t' k), rfl,
          by simp only [Program.does, step, Program.thenGoals],
          fun runs' _ => .either runs' (.andThen waits')⟩)
      · exact .inr (.inl ⟨k', goals, .andThen t' k, same,
          by simp only [Program.does, step, Program.thenGoals],
          fun runs' new => .andThen (fits runs' new)⟩)
      · exact .inr (.inr ⟨o, m, b, out, above, older, .andThen t' k, same, found, greater,
          by simp only [Program.does, step, Program.thenGoals],
          fun runs' new => .andThen (fits runs' new)⟩)
  | @either w v leaf dest there places places' _ others ih =>
      rcases ih names.left next waits with ⟨rfl, t', step, waits'⟩ |
        ⟨k', goals, t', same, step, fits⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inl ⟨rfl, .either t' v, by simp only [Program.does, step, orElse], by
          rw [← List.append_assoc]
          exact .either waits' others⟩
      · refine .inr (.inl ⟨k', goals, .either t' v, same, by simp only [Program.does, step, orElse],
          fun runs' new => ?_⟩)
        rw [← List.append_assoc, ← List.append_assoc]
        have := Runs.either (fits runs' new) others
        rwa [← List.append_assoc] at this
      · refine .inr (.inr ⟨o, m, b, out, above, older ++ places', .either t' v, same, ?_, greater,
          by simp only [Program.does, step, orElse], fun runs' new => ?_⟩)
        · rw [← List.append_assoc, found, List.append_assoc, List.cons_append]
        · have both := Runs.either (fits runs' new) others
          revert both
          cases (P.answered b a).2 with
          | none => exact fun both => by simpa only [Option.elim_none, List.append_assoc] using both
          | some b' =>
              intro both
              simpa only [Option.elim_some, List.append_assoc, List.cons_append] using both
  | @within w leaf b₀ dest there places o₀ m₀ _ greater₀ ih =>
      rcases ih names.left next waits with ⟨rfl, t', step, waits'⟩ | ⟨k', goals, t', same, step, fits⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · refine .inr (.inr ⟨o₀, m₀, b₀, dest, left ++ places, [], _, rfl, by rw [List.append_assoc],
          (noBox _).append greater₀, by simp only [Program.does, step, Program.inBox]; rfl,
          fun runs' new => ?_⟩)
        revert runs'
        cases (P.answered b₀ a).2 with
        | none => exact fun runs' => by simpa only [Option.elim_none, List.append_nil] using runs'
        | some b' => exact fun runs' => .either runs' (.within waits' ((noBox _).append greater₀))
      · refine .inr (.inl ⟨k', goals, .within t' b₀, same,
          by simp only [Program.does, step, Program.inBox], fun runs' new => ?_⟩)
        have := Runs.within (b := b₀) (dest := dest) (fits runs' new)
          ((new.mono names.last).append ((noBox _).append greater₀))
        simpa only [List.append_assoc] using this
      · refine .inr (.inr ⟨o, m, b, out, above, older ++ [(o₀, .box m₀ b₀ dest)], .within t' b₀, same,
          ?_, greater, by simp only [Program.does, step, Program.inBox], fun runs' new => ?_⟩)
        · rw [← List.append_assoc, found, List.append_assoc, List.cons_append]
        · have all : From (m₀ + 1) (above ++ (o, Waiting.box m b out) :: older) :=
            found ▸ (noBox _).append greater₀
          have runs₁ := fits runs' new
          revert runs₁
          cases (P.answered b a).2 with
          | none =>
              intro runs₁
              have := Runs.within (b := b₀) (dest := dest) runs₁ ((new.mono names.last).append
                fun o j b d inside => all o j b d (List.mem_append_right _ (List.mem_cons_of_mem _ inside)))
              simpa only [Option.elim_none, List.append_assoc] using this
          | some b' =>
              intro runs₁
              have changed : From (m₀ + 1) (above ++ (o, Waiting.box m b' out) :: older) := by
                intro o' j b'' d inside
                rcases List.mem_append.mp inside with inside | inside
                · exact all o' j b'' d (List.mem_append_left _ inside)
                · rcases List.mem_cons.mp inside with same' | inside
                  · obtain ⟨-, same''⟩ := Prod.mk.inj same'
                    cases same''
                    exact all o m b out (List.mem_append_right _ (List.mem_cons_self ..))
                  · exact all o' j b'' d (List.mem_append_right _ (List.mem_cons_of_mem _ inside))
              have := Runs.within (b := b₀) (dest := dest) runs₁ ((new.mono names.last).append changed)
              simpa only [Option.elim_some, List.append_assoc, List.cons_append] using this

/-- **The leaf makes a cut.** It goes to the box around it, and all places above this box go. Without a box
all places go. -/
theorem Runs.cut (runs : Runs t dest leaf there places) (names : Below n places)
    (next : P.does enter past leaf = .cuts x) :
    (there.box = dest.box ∧ ∃ t', P.does enter past t = .cuts t' ∧ ∀ {leaf' there' new},
      Runs x there leaf' there' new → From n new → Runs t' dest leaf' there' new) ∨
    ∃ o m b out above older t', there.box = some (o, m) ∧
      places = above ++ (o, .box m b out) :: older ∧ From (m + 1) above ∧
        P.does enter past t = .works t' ∧ ∀ {leaf' there' new}, Runs x there leaf' there' new →
          From n new → Runs t' dest leaf' there' (new ++ (o, .box m b out) :: older) := by
  induction runs with
  | here _ => exact .inl ⟨rfl, x, next, fun runs' _ => runs'⟩
  | @andThen w leaf k dest there places _ ih =>
      rcases ih names next with ⟨same, t', step, fits⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inl ⟨same, .andThen t' k, by simp only [Program.does, step, Program.thenGoals],
          fun runs' new => .andThen (fits runs' new)⟩
      · exact .inr ⟨o, m, b, out, above, older, .andThen t' k, same, found, greater,
          by simp only [Program.does, step, Program.thenGoals],
          fun runs' new => .andThen (fits runs' new)⟩
  | @either w v leaf dest there places places' _ others ih =>
      rcases ih names.left next with ⟨same, t', step, fits⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inl ⟨same, t', by simp only [Program.does, step, orElse], fits⟩
      · refine .inr ⟨o, m, b, out, above, older ++ places', .either t' v, same, ?_, greater,
          by simp only [Program.does, step, orElse], fun runs' new => ?_⟩
        · rw [found, List.append_assoc, List.cons_append]
        · simpa only [List.append_assoc, List.cons_append] using Runs.either (fits runs' new) others
  | @within w leaf b₀ dest there places o₀ m₀ _ greater₀ ih =>
      rcases ih names.left next with ⟨same, t', step, fits⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inr ⟨o₀, m₀, b₀, dest, places, [], .within t' b₀, same, rfl, greater₀,
          by simp only [Program.does, step, Program.inBox],
          fun runs' new => .within (fits runs' new) (new.mono names.last)⟩
      · refine .inr ⟨o, m, b, out, above, older ++ [(o₀, .box m₀ b₀ dest)], .within t' b₀, same, ?_,
          greater, by simp only [Program.does, step, Program.inBox], fun runs' new => ?_⟩
        · rw [found, List.append_assoc, List.cons_append]
        · have all : From (m₀ + 1) ((o, Waiting.box m b out) :: older) := fun o' j b' d inside =>
            greater₀ o' j b' d (found ▸ List.mem_append_right _ inside)
          simpa only [List.append_assoc, List.cons_append] using
            Runs.within (b := b₀) (dest := dest) (fits runs' new) ((new.mono names.last).append all)

/-- **The leaf raises an error.** It goes to the box around it, and this box goes with all places above it.
Without a box it stops the program. -/
theorem Runs.raised {e : X} (runs : Runs t dest leaf there places) (names : Below n places)
    (next : P.does enter past leaf = .raises e) :
    (there.box = dest.box ∧ P.does enter past t = .raises e) ∨
    ∃ o m b out above older t', there.box = some (o, m) ∧
      places = above ++ (o, .box m b out) :: older ∧ From (m + 1) above ∧
        P.does enter past t = .works t' ∧ ∀ {leaf' there' new}, Runs (P.raised b e) out leaf' there' new →
          From n new → Runs t' dest leaf' there' (new ++ older) := by
  induction runs with
  | here _ => exact .inl ⟨rfl, next⟩
  | @andThen w leaf k dest there places _ ih =>
      rcases ih names next with ⟨same, step⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inl ⟨same, by simp only [Program.does, step, Program.thenGoals]⟩
      · exact .inr ⟨o, m, b, out, above, older, .andThen t' k, same, found, greater,
          by simp only [Program.does, step, Program.thenGoals],
          fun runs' new => .andThen (fits runs' new)⟩
  | @either w v leaf dest there places places' _ others ih =>
      rcases ih names.left next with ⟨same, step⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inl ⟨same, by simp only [Program.does, step, orElse]⟩
      · refine .inr ⟨o, m, b, out, above, older ++ places', .either t' v, same, ?_, greater,
          by simp only [Program.does, step, orElse], fun runs' new => ?_⟩
        · rw [found, List.append_assoc, List.cons_append]
        · simpa only [List.append_assoc] using Runs.either (fits runs' new) others
  | @within w leaf b₀ dest there places o₀ m₀ _ greater₀ ih =>
      rcases ih names.left next with ⟨same, step⟩ |
        ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
      · exact .inr ⟨o₀, m₀, b₀, dest, places, [], P.raised b₀ e, same, rfl, greater₀,
          by simp only [Program.does, step, Program.inBox],
          fun runs' _ => by rwa [List.append_nil]⟩
      · refine .inr ⟨o, m, b, out, above, older ++ [(o₀, .box m₀ b₀ dest)], .within t' b₀, same, ?_,
          greater, by simp only [Program.does, step, Program.inBox], fun runs' new => ?_⟩
        · rw [found, List.append_assoc, List.cons_append]
        · have all : From (m₀ + 1) older := fun o' j b' d inside =>
            greater₀ o' j b' d (found ▸ List.mem_append_right _ (List.mem_cons_of_mem _ inside))
          simpa only [List.append_assoc] using
            Runs.within (b := b₀) (dest := dest) (fits runs' new) ((new.mono names.last).append all)

variable (P) in
/-- What is begun if somebody comes back to a place, and where its answers go. -/
def Waiting.again : Waiting G K B S A E X → Work G K B S A E X × Receiver K
  | .alternative w dest => (w, dest)
  | .box _ b dest => (P.ended b, dest)

/-- **Going back to work that waits.** If it lies on the stack as nothing, it comes to its end without
anybody seeing it. Otherwise it comes to its newest place. -/
theorem Waits.back (waits : Waits t dest places) (names : Below n places) :
    (places = [] → ∃ j t', Quietly (P.does enter past) j t t' ∧ P.does enter past t' = .ends) ∧
    ∀ o y older, places = (o, y) :: older → ∃ j t', Quietly (P.does enter past) j t t' ∧
      ∀ {leaf' there' new}, Runs (y.again P).1 (y.again P).2 leaf' there' new → From n new →
        Runs t' dest leaf' there' (new ++ older) := by
  induction waits with
  | @whole w dest o =>
      refine ⟨(fun none => nomatch none), fun o' y older same => ?_⟩
      obtain ⟨first, rfl⟩ := List.cons.inj same
      cases first
      exact ⟨0, w, .stay w, fun runs' _ => by rwa [List.append_nil]⟩
  | ends => exact ⟨fun _ => ⟨0, .ends, .stay _, rfl⟩, fun _ _ _ none => nomatch none⟩
  | @andThen w k dest places _ ih =>
      obtain ⟨nothing, some⟩ := ih names
      refine ⟨fun none => ?_, fun o y older same => ?_⟩
      · obtain ⟨j, t', ran, stopped⟩ := nothing none
        exact ⟨j, .andThen t' k, ran.andThen k, by simp only [Program.does, stopped, Program.thenGoals]⟩
      · obtain ⟨j, t', ran, fits⟩ := some o y older same
        exact ⟨j, .andThen t' k, ran.andThen k, fun runs' new => .andThen (fits runs' new)⟩
  | @either w v dest places places' _ others ih ih' =>
      obtain ⟨nothing, some⟩ := ih names.left
      obtain ⟨nothing', some'⟩ := ih' names.right
      have passed (none : places = []) : ∃ j, Quietly (P.does enter past) j (.either w v) v := by
        obtain ⟨j, t', ran, stopped⟩ := nothing none
        exact ⟨j + 1, (ran.either v).last (by simp only [Program.does, stopped, orElse])⟩
      refine ⟨fun none => ?_, fun o y older same => ?_⟩
      · obtain ⟨none₁, none₂⟩ := List.append_eq_nil_iff.mp none
        obtain ⟨j, first⟩ := passed none₁
        obtain ⟨j', t', ran, stopped⟩ := nothing' none₂
        exact ⟨j + j', t', first.trans ran, stopped⟩
      · cases places with
        | nil =>
            obtain ⟨j, first⟩ := passed rfl
            obtain ⟨j', t', ran, fits⟩ := some' o y older same
            exact ⟨j + j', t', first.trans ran, fits⟩
        | cons p places =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj same
            obtain ⟨j, t', ran, fits⟩ := some o y places rfl
            refine ⟨j, .either t' v, ran.either v, fun runs' new => ?_⟩
            have both := Runs.either (fits runs' new) others
            rw [List.append_assoc] at both
            exact both
  | @within w b₀ dest places o₀ m₀ _ greater₀ ih =>
      obtain ⟨nothing, some⟩ := ih names.left
      refine ⟨fun none => (by simp at none), fun o y older same => ?_⟩
      cases places with
      | nil =>
          obtain ⟨first, rfl⟩ := List.cons.inj same
          cases first
          obtain ⟨j, t', ran, stopped⟩ := nothing rfl
          exact ⟨j + 1, P.ended b₀, (ran.within b₀).last (by
            simp only [Program.does, stopped, Program.inBox]), fun runs' _ => by rwa [List.append_nil]⟩
      | cons p places =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj same
          obtain ⟨j, t', ran, fits⟩ := some o y places rfl
          refine ⟨j, .within t' b₀, ran.within b₀, fun runs' new => ?_⟩
          have both := Runs.within (b := b₀) (dest := dest) (fits runs' new)
            ((new.mono names.last).append fun o' j' b' d inside =>
              greater₀ o' j' b' d (List.mem_cons_of_mem _ inside))
          rw [List.append_assoc] at both
          exact both

/-- **Going back when the leaf has no more answers**: the same, and at least one step is made. -/
theorem Runs.back (runs : Runs t dest leaf there places) (names : Below n places)
    (next : P.does enter past leaf = .ends) :
    (places = [] → ∃ j t', Quietly (P.does enter past) j t t' ∧ P.does enter past t' = .ends) ∧
    ∀ o y older, places = (o, y) :: older → ∃ j t', Quietly (P.does enter past) (j + 1) t t' ∧
      ∀ {leaf' there' new}, Runs (y.again P).1 (y.again P).2 leaf' there' new → From n new →
        Runs t' dest leaf' there' (new ++ older) := by
  induction runs with
  | @here w dest _ => exact ⟨fun _ => ⟨0, w, .stay w, next⟩, fun _ _ _ none => nomatch none⟩
  | @andThen w leaf k dest there places _ ih =>
      obtain ⟨nothing, some⟩ := ih names next
      refine ⟨fun none => ?_, fun o y older same => ?_⟩
      · obtain ⟨j, t', ran, stopped⟩ := nothing none
        exact ⟨j, .andThen t' k, ran.andThen k, by simp only [Program.does, stopped, Program.thenGoals]⟩
      · obtain ⟨j, t', ran, fits⟩ := some o y older same
        exact ⟨j, .andThen t' k, ran.andThen k, fun runs' new => .andThen (fits runs' new)⟩
  | @either w v leaf dest there places places' _ others ih =>
      obtain ⟨nothing, some⟩ := ih names.left next
      obtain ⟨nothing', some'⟩ := others.back (P := P) (enter := enter) (past := past) names.right
      have passed (none : places = []) :
          ∃ j, Quietly (P.does enter past) (j + 1) (.either w v) v := by
        obtain ⟨j, t', ran, stopped⟩ := nothing none
        exact ⟨j, (ran.either v).last (by simp only [Program.does, stopped, orElse])⟩
      refine ⟨fun none => ?_, fun o y older same => ?_⟩
      · obtain ⟨none₁, none₂⟩ := List.append_eq_nil_iff.mp none
        obtain ⟨j, first⟩ := passed none₁
        obtain ⟨j', t', ran, stopped⟩ := nothing' none₂
        exact ⟨j + 1 + j', t', first.trans ran, stopped⟩
      · cases places with
        | nil =>
            obtain ⟨j, first⟩ := passed rfl
            obtain ⟨j', t', ran, fits⟩ := some' o y older same
            refine ⟨j + j', t', ?_, fits⟩
            rw [show j + j' + 1 = j + 1 + j' by omega]
            exact first.trans ran
        | cons p places =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj same
            obtain ⟨j, t', ran, fits⟩ := some o y places rfl
            refine ⟨j, .either t' v, ran.either v, fun runs' new => ?_⟩
            have both := Runs.either (fits runs' new) others
            rw [List.append_assoc] at both
            exact both
  | @within w leaf b₀ dest there places o₀ m₀ _ greater₀ ih =>
      obtain ⟨nothing, some⟩ := ih names.left next
      refine ⟨fun none => (by simp at none), fun o y older same => ?_⟩
      cases places with
      | nil =>
          obtain ⟨first, rfl⟩ := List.cons.inj same
          cases first
          obtain ⟨j, t', ran, stopped⟩ := nothing rfl
          exact ⟨j, P.ended b₀, (ran.within b₀).last (by
            simp only [Program.does, stopped, Program.inBox]), fun runs' _ => by rwa [List.append_nil]⟩
      | cons p places =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj same
          obtain ⟨j, t', ran, fits⟩ := some o y places rfl
          refine ⟨j, .within t' b₀, ran.within b₀, fun runs' new => ?_⟩
          have both := Runs.within (b := b₀) (dest := dest) (fits runs' new)
            ((new.mono names.last).append fun o' j' b' d inside =>
              greater₀ o' j' b' d (List.mem_cons_of_mem _ inside))
          rw [List.append_assoc] at both
          exact both

end Steps

/-! ## The machine does the same -/

section Machine

variable {G K B S A E X σ : Type*} {P : Program G K B S A E X}
  {I : Stacks σ (Waiting G K B S A E X)} {R : σ → Places G K B S A E X → Prop}

/-- **To begin some work puts it on the stack as it lies there.** `places` lay there before. -/
theorem begin_runs (right : I.Represents R) (w : Work G K B S A E X) (c : Holding G K B S A E X σ)
    (dest : Receiver K) {places : Places G K B S A E X} (holds : R c.waiting places)
    (names : Below c.names places) :
    ∃ new, Runs w dest (begin I c w dest).todo (begin I c w dest).dest new ∧
      R (begin I c w dest).waiting (new ++ places) ∧ From c.names new ∧
        Below (begin I c w dest).names (new ++ places) ∧ c.names ≤ (begin I c w dest).names ∧
          (begin I c w dest).shown = c.shown ∧ (begin I c w dest).error = c.error := by
  induction w generalizing c dest places with
  | andThen w k ih =>
      obtain ⟨new, runs, rest⟩ := ih c ⟨k :: dest.goals, dest.box⟩ holds names
      exact ⟨new, .andThen runs, rest⟩
  | within w b ih =>
      have holds' := right.put (.box c.names b dest) holds
      obtain ⟨new, runs, holds₁, greater, less, more, same⟩ := ih
        { c with waiting := I.put (.box c.names b dest) c.waiting, names := c.names + 1 }
        ⟨[], some (I.running c.waiting, c.names)⟩ holds' (by
          intro o m b' d inside
          rcases List.mem_cons.mp inside with same | inside
          · cases same
            exact Nat.lt_succ_self _
          · exact (names o m b' d inside).trans (Nat.lt_succ_self _))
      refine ⟨new ++ [(I.running c.waiting, .box c.names b dest)], .within runs greater, ?_, ?_, ?_,
        (Nat.le_succ _).trans more, same⟩
      · rw [List.append_assoc]
        exact holds₁
      · refine (greater.mono (Nat.le_succ _)).append fun o m b' d inside => ?_
        cases List.mem_singleton.mp inside
        exact le_rfl
      · rw [List.append_assoc]
        exact less
  | either w v ih _ =>
      have holds' := right.put (.alternative v dest) holds
      obtain ⟨new, runs, holds₁, greater, less, more, same⟩ := ih
        { c with waiting := I.put (.alternative v dest) c.waiting } dest holds' (by
          intro o m b' d inside
          rcases List.mem_cons.mp inside with same | inside
          · cases same
          · exact names o m b' d inside)
      refine ⟨new ++ [(I.running c.waiting, .alternative v dest)], .either runs (.whole _), ?_,
        greater.append (From.alternative _ _ _ _), ?_, more, same⟩
      · rw [List.append_assoc]
        exact holds₁
      · rw [List.append_assoc]
        exact less
  | _ => exact ⟨[], .here trivial, holds, .nil _, names, le_rfl, rfl, rfl⟩

/-- What is done next can be done at once. -/
theorem leaf_of {w leaf : Work G K B S A E X} {dest there : Receiver K} {places : Places G K B S A E X}
    (runs : Runs w dest leaf there places) : leaf.IsLeaf := by
  induction runs with
  | here is => exact is
  | andThen _ ih => exact ih
  | either _ _ ih => exact ih
  | within _ _ ih => exact ih

/-- **The machine stands where the tree stands.** They have shown the same, and the work that the tree has to
do lies on the stacks. With a credit the machine may stand between two pieces of work: nothing is being
done, and all that is left waits. -/
def Together (R : σ → Places G K B S A E X → Prop) (k : ℕ) (c : Holding G K B S A E X σ)
    (t : Stand G K B S A E X) : Prop :=
  c.shown = t.shown ∧ c.error = t.error ∧ ∃ places, R c.waiting places ∧ Below c.names places ∧
    (Runs t.todo ⟨[], none⟩ c.todo c.dest places ∨
      1 ≤ k ∧ c.todo = .ends ∧ Waits t.todo ⟨[], none⟩ places)

/-- After some work has been begun they stand together, if the work fits into the tree. -/
theorem Together.begun (right : I.Represents R) {c : Holding G K B S A E X σ}
    {places : Places G K B S A E X} (holds : R c.waiting places) (names : Below c.names places)
    {w t' : Work G K B S A E X} {dest : Receiver K} (k : ℕ)
    (fits : ∀ {leaf' there' new}, Runs w dest leaf' there' new → From c.names new →
      Runs t' ⟨[], none⟩ leaf' there' (new ++ places)) :
    Together R k (begin I c w dest) ⟨c.shown, t', c.error⟩ := by
  obtain ⟨new, runs, holds', greater, less, -, shown, error⟩ := begin_runs right w c dest holds names
  exact ⟨shown, error, _, holds', less, .inl (fits runs greater)⟩

variable {enter : List E → G → Side × Work G K B S A E X} {sides : K → Side}

/-- How the tree begins goals. -/
abbrev whatIsBegun (enter : List E → G → Side × Work G K B S A E X) :
    List E → G → Work G K B S A E X := fun past g => (enter past g).2

/-- One step of the tree. -/
theorem tree_step {shown : List (Shown A E)} {error : Option X} {w : Work G K B S A E X}
    {t' : Stand G K B S A E X} {d : Does (Work G K B S A E X) A E X}
    (does : P.does (whatIsBegun enter) (effects shown) w = d)
    (after : Stand.after shown error d = some t') :
    (P.machine (whatIsBegun enter)).run 1 ⟨shown, w, error⟩ = some t' := by
  rw [Machine.run_one]
  change Stand.after shown error (P.does (whatIsBegun enter) (effects shown) w) = some t'
  rw [does]
  exact after

/-- **An answer goes to its receiver on the stacks as it does in the tree.** -/
theorem receive_right (right : I.Represents R) {c : Holding G K B S A E X σ} {w leaf x : Work G K B S A E X}
    {there : Receiver K} {places left : Places G K B S A E X} {a : A}
    (runs : Runs w ⟨[], none⟩ leaf there places) (names : Below c.names places)
    (next : P.does (whatIsBegun enter) (effects c.shown) leaf = .answers a x) (waits : Waits x there left)
    (noBox : ∀ m, From m left) (noBox' : ∀ m, Below m left) (holds : R c.waiting (left ++ places)) :
    ∃ c' t' k', receive P I sides c a there = some c' ∧
      (P.machine (whatIsBegun enter)).run 1 ⟨c.shown, w, c.error⟩ = some t' ∧ Together R k' c' t' ∧
        k' ≤ 1 := by
  have all : Below c.names (left ++ places) := (noBox' _).append names
  rcases runs.answered names next waits noBox with ⟨rfl, t', step, waits'⟩ |
    ⟨k, goals, t', same, step, fits⟩ |
    ⟨o, m, b, out, above, older, t', rfl, found, greater, step, fits⟩
  · exact ⟨_, _, 1, rfl, tree_step step rfl, ⟨rfl, rfl, _, holds, all, .inr ⟨le_rfl, rfl, waits'⟩⟩, le_rfl⟩
  · obtain ⟨goals', box⟩ := there
    dsimp only at same
    subst same
    obtain ⟨holds', -⟩ := right.goOn (sides k) holds
    exact ⟨_, _, 0, rfl, tree_step step rfl,
      .begun right (c := { c with waiting := I.goOn (sides k) c.waiting }) holds' all 0 fits, by omega⟩
  · obtain ⟨holds', running⟩ := right.goOn o holds
    have search := search_box (o := o) (b := b) (dest := out) greater older
    rw [← found, ← running] at search
    obtain ⟨st, drop, -, holds₁⟩ := right.dropTo holds' search
    have changed := right.change (Waiting.isBox m) (Waiting.become ((P.answered b a).2.getD b)) holds'
    rw [running, found, change_box _ greater] at changed
    have names₁ : Below c.names (above ++ (o, Waiting.box m b out) :: older) := found ▸ all
    simp only [receive, drop]
    cases answered : P.answered b a with
    | mk now wants =>
        rw [answered] at fits changed
        cases wants with
        | none =>
            exact ⟨_, _, 0, rfl, tree_step step rfl,
              .begun right (c := { c with waiting := st }) holds₁ (fun o' j b'' d inside =>
                names₁ o' j b'' d (List.mem_append_right _ (List.mem_cons_of_mem _ inside))) 0 fits,
              by omega⟩
        | some b' =>
            refine ⟨_, _, 0, rfl, tree_step step rfl,
              .begun right (c := ⟨c.shown, c.error, c.todo, c.dest, I.change (Waiting.isBox m)
                (Waiting.become b') (I.goOn o c.waiting), c.names⟩) changed ?_ 0 fits, by omega⟩
            intro o' j b'' d inside
            rcases List.mem_append.mp inside with inside | inside
            · exact names₁ o' j b'' d (List.mem_append_left _ inside)
            · rcases List.mem_cons.mp inside with same | inside
              · cases same
                exact names₁ o m b out (List.mem_append_right _ (List.mem_cons_self ..))
              · exact names₁ o' j b'' d (List.mem_append_right _ (List.mem_cons_of_mem _ inside))

/-- **So does an error.** -/
theorem fail_right (right : I.Represents R) {c : Holding G K B S A E X σ} {w leaf : Work G K B S A E X}
    {there : Receiver K} {places : Places G K B S A E X} {e : X}
    (runs : Runs w ⟨[], none⟩ leaf there places) (names : Below c.names places)
    (next : P.does (whatIsBegun enter) (effects c.shown) leaf = .raises e) (holds : R c.waiting places) :
    ∃ c' t', fail P I c e there = some c' ∧
      (P.machine (whatIsBegun enter)).run 1 ⟨c.shown, w, c.error⟩ = some t' ∧ Together R 0 c' t' := by
  obtain ⟨goals, box⟩ := there
  rcases runs.raised names next with ⟨same, step⟩ |
    ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
  · dsimp only at same
    subst same
    exact ⟨_, _, rfl, tree_step step rfl, rfl, rfl, [], right.clear holds, .nil _, .inl (.here trivial)⟩
  · dsimp only at same
    subst same
    obtain ⟨holds', running⟩ := right.goOn o holds
    have search := search_box (o := o) (b := b) (dest := out) greater older
    rw [← found, ← running] at search
    obtain ⟨st, drop, -, holds₁⟩ := right.dropTo holds' search
    refine ⟨begin I { c with waiting := st } (P.raised b e) out, _, by simp only [fail, drop],
      tree_step step rfl, .begun right (c := { c with waiting := st }) holds₁ ?_ 0 fits⟩
    exact fun o' j b' d inside => names o' j b' d
      (found ▸ List.mem_append_right _ (List.mem_cons_of_mem _ inside))

/-- **And a cut**, after which the work `x` goes on. -/
theorem cut_right (right : I.Represents R) {c : Holding G K B S A E X σ} {w leaf x : Work G K B S A E X}
    {there : Receiver K} {places : Places G K B S A E X} (runs : Runs w ⟨[], none⟩ leaf there places)
    (names : Below c.names places)
    (next : P.does (whatIsBegun enter) (effects c.shown) leaf = .cuts x) (holds : R c.waiting places) :
    ∃ c₁ t', cutTo I c there = some c₁ ∧
      (P.machine (whatIsBegun enter)).run 1 ⟨c.shown, w, c.error⟩ = some t' ∧
        Together R 0 (begin I c₁ x there) t' := by
  obtain ⟨goals, box⟩ := there
  rcases runs.cut names next with ⟨same, t', step, fits⟩ |
    ⟨o, m, b, out, above, older, t', same, found, greater, step, fits⟩
  · dsimp only at same
    subst same
    exact ⟨_, _, rfl, tree_step step rfl, .begun right (c := { c with waiting := I.clear c.waiting })
      (right.clear holds) (.nil _) 0 fun runs' new => by simpa using fits runs' new⟩
  · dsimp only at same
    subst same
    obtain ⟨holds', running⟩ := right.goOn o holds
    have search := search_box (o := o) (b := b) (dest := out) greater older
    rw [← found, ← running] at search
    obtain ⟨st, drop, running', holds₁⟩ := right.dropTo holds' search
    have back := right.put (.box m b out) holds₁
    rw [running', running] at back
    refine ⟨{ c with waiting := I.put (.box m b out) st }, _,
      by simp only [cutTo, drop, Option.map_some], tree_step step rfl,
      .begun right (c := { c with waiting := I.put (.box m b out) st }) back ?_ 0 fits⟩
    exact fun o' j b' d inside => names o' j b' d (found ▸ List.mem_append_right _ inside)

/-- **And going back.** Either there is something to go back to, or both have come to the end. -/
theorem goBack_right (right : I.Represents R) {c : Holding G K B S A E X σ} {t : Stand G K B S A E X}
    {k : ℕ} (together : Together R k c t)
    (next : P.does (whatIsBegun enter) (effects c.shown) c.todo = .ends) :
    (∃ c' n t', goBack P I c = some c' ∧ (P.machine (whatIsBegun enter)).run n t = some t' ∧
      Together R 0 c' t' ∧ 1 ≤ k + 2 * n) ∨
    goBack P I c = none ∧ ∃ n t', (P.machine (whatIsBegun enter)).run n t = some t' ∧
      (P.machine (whatIsBegun enter)).next t' = none ∧
        (P.machine (whatIsBegun enter)).seen t' = (P.machine (whatIsBegun enter)).seen t := by
  obtain ⟨shown, w, error⟩ := t
  obtain ⟨shown', error', todo, dest, waiting, number⟩ := c
  obtain ⟨rfl, rfl, places, holds, names, lies⟩ := together
  dsimp only at holds names lies next
  have back : (places = [] → ∃ j t', Quietly (P.does (whatIsBegun enter) (effects shown')) j w t' ∧
      P.does (whatIsBegun enter) (effects shown') t' = .ends) ∧
      ∀ o y older, places = (o, y) :: older → ∃ j t',
        Quietly (P.does (whatIsBegun enter) (effects shown')) j w t' ∧ 1 ≤ k + 2 * j ∧
          ∀ {leaf' there' new}, Runs (y.again P).1 (y.again P).2 leaf' there' new → From number new →
            Runs t' ⟨[], none⟩ leaf' there' (new ++ older) := by
    rcases lies with runs | ⟨credit, -, waits⟩
    · obtain ⟨nothing, some⟩ := runs.back (P := P) names next
      refine ⟨nothing, fun o y older same => ?_⟩
      obtain ⟨j, t', ran, fits⟩ := some o y older same
      exact ⟨j + 1, t', ran, by omega, fits⟩
    · obtain ⟨nothing, some⟩ := waits.back (P := P) (enter := whatIsBegun enter)
        (past := effects shown') names
      refine ⟨nothing, fun o y older same => ?_⟩
      obtain ⟨j, t', ran, fits⟩ := some o y older same
      exact ⟨j, t', ran, by omega, fits⟩
  cases places with
  | nil =>
      obtain ⟨j, t', ran, stopped⟩ := back.1 rfl
      refine .inr ⟨by simp only [goBack, right.nothing holds, Option.map_none], j, ⟨shown', t', error'⟩,
        ran.run error', congrArg (Stand.after shown' error') stopped, rfl⟩
  | cons p older =>
      obtain ⟨o, y⟩ := p
      obtain ⟨j, t', ran, paid, fits⟩ := back.2 o y older rfl
      obtain ⟨st, newest, -, holds'⟩ := right.newest holds
      have names' : Below number older := fun o' m b d inside =>
        names o' m b d (List.mem_cons_of_mem _ inside)
      refine .inl ⟨begin I ⟨shown', error', todo, dest, st, number⟩ (y.again P).1 (y.again P).2, j,
        ⟨shown', t', error'⟩, ?_, ran.run error', .begun right
          (c := ⟨shown', error', todo, dest, st, number⟩) holds' names' 0 fits, paid⟩
      simp only [goBack, newest, Option.map_some]
      cases y <;> rfl

variable (P I sides enter R) in
/-- A step of the machine from `c` is one or more steps of the tree from `t`; the credit `k` may pay for
one. Or both have come to the end: the tree then makes a few steps that nobody sees, and stops. -/
def Matched (k : ℕ) (c : Holding G K B S A E X σ) (t : Stand G K B S A E X) : Prop :=
  (∃ c' n t' k', onStacks P I sides enter c = some c' ∧
    (P.machine (whatIsBegun enter)).run n t = some t' ∧ Together R k' c' t' ∧ k' + 1 ≤ k + 2 * n) ∨
  onStacks P I sides enter c = none ∧ ∃ n t', (P.machine (whatIsBegun enter)).run n t = some t' ∧
    (P.machine (whatIsBegun enter)).next t' = none ∧
      (P.machine (whatIsBegun enter)).seen t' = (P.machine (whatIsBegun enter)).seen t

/-- **Every step of the machine is some steps of the tree**, and when the machine stops, the tree comes to its
end, too, without showing anything more. -/
theorem onStacks_right (right : I.Represents R) {c : Holding G K B S A E X σ} {t : Stand G K B S A E X}
    {k : ℕ} (together : Together R k c t) : Matched P I R enter sides k c t := by
  have goes_back (next : P.does (whatIsBegun enter) (effects c.shown) c.todo = .ends)
      (same : onStacks P I sides enter c = goBack P I c) : Matched P I R enter sides k c t := by
    unfold Matched
    rw [same]
    rcases goBack_right right together next with ⟨c', n, t', goes, ran, there, paid⟩ | stops
    · exact .inl ⟨c', n, t', 0, goes, ran, there, by omega⟩
    · exact .inr stops
  obtain ⟨sameShown, sameError, places, holds, names, lies⟩ := together
  rcases lies with runs | ⟨-, nothing, -⟩
  swap
  · exact goes_back (by rw [nothing]; rfl) (by simp only [onStacks, nothing])
  obtain ⟨shown, w, error⟩ := t
  obtain ⟨shown', error', todo, dest, waiting, number⟩ := c
  dsimp only at sameShown sameError holds names runs goes_back
  subst sameShown sameError
  have goes {c' : Holding G K B S A E X σ} {t' : Stand G K B S A E X} {k' : ℕ}
      (same : onStacks P I sides enter ⟨shown', error', todo, dest, waiting, number⟩ = some c')
      (ran : (P.machine (whatIsBegun enter)).run 1 ⟨shown', w, error'⟩ = some t')
      (there : Together R k' c' t') (less : k' ≤ 1) :
      Matched P I R enter sides k ⟨shown', error', todo, dest, waiting, number⟩ ⟨shown', w, error'⟩ :=
    .inl ⟨c', 1, t', k', same, ran, there, by omega⟩
  cases todo with
  | call g =>
      obtain ⟨t', step, fits⟩ := runs.passes (P := P) (enter := whatIsBegun enter) (past := effects shown')
        (f := .works) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) names rfl
      obtain ⟨holds', -⟩ := right.goOn (enter (effects shown') g).1 holds
      exact goes rfl (tree_step step rfl) (.begun right
        (c := ⟨shown', error', .call g, dest, I.goOn (enter (effects shown') g).1 waiting, number⟩)
        holds' names 0 fits) (by omega)
  | asked s =>
      cases asked : P.ask (effects shown') s with
      | works s' =>
          obtain ⟨t', step, fits⟩ := runs.passes (P := P) (enter := whatIsBegun enter)
            (past := effects shown') (f := .works) (x := .asked s') (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) names (by simp only [Program.does, asked, Does.map])
          exact goes (by simp only [onStacks, evaluated, asked]; rfl) (tree_step step rfl) (.begun right
            (c := ⟨shown', error', .asked s, dest, waiting, number⟩) (w := .asked s') holds names 0 fits)
            (by omega)
      | shows e s' =>
          obtain ⟨t', step, fits⟩ := runs.passes (P := P) (enter := whatIsBegun enter)
            (past := effects shown') (f := .shows e) (x := .asked s') (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) names (by simp only [Program.does, asked, Does.map])
          exact goes (by simp only [onStacks, evaluated, asked]; rfl) (tree_step step rfl) (.begun right
            (c := ⟨shown' ++ [.effect e], error', .asked s, dest, waiting, number⟩) (w := .asked s') holds
            names 0 fits) (by omega)
      | answers a s' =>
          have holds' := right.put (.alternative (.asked s') dest) holds
          obtain ⟨c', t', k', same, ran, there, less⟩ := receive_right (P := P) (enter := enter)
            (sides := sides) right (x := .asked s') (a := a)
            (c := ⟨shown', error', .asked s, dest, I.put (.alternative (.asked s') dest) waiting, number⟩)
            (left := [(I.running waiting, .alternative (.asked s') dest)]) runs names
            (by simp only [Program.does, asked, Does.map]) (.whole _)
            (fun _ => From.alternative _ _ _ _) (fun _ => Below.alternative _ _ _ _) holds'
          exact goes (by simp only [onStacks, evaluated, asked]; exact same) ran there less
      | cuts s' =>
          obtain ⟨c₁, t', same, ran, there⟩ := cut_right (P := P) (enter := enter) right
            (c := ⟨shown', error', .asked s, dest, waiting, number⟩) (x := .asked s') runs names
            (by simp only [Program.does, asked, Does.map]) holds
          exact goes (by simp only [onStacks, evaluated, asked, same, Option.map_some]; rfl) ran there (by omega)
      | raises e =>
          obtain ⟨c', t', same, ran, there⟩ := fail_right (P := P) (enter := enter) (e := e) right
            (c := ⟨shown', error', .asked s, dest, waiting, number⟩) runs names
            (by simp only [Program.does, asked, Does.map]) holds
          exact goes (by simp only [onStacks, evaluated, asked]; exact same) ran there (by omega)
      | ends =>
          exact goes_back (by simp only [Program.does, asked, Does.map])
            (by simp only [onStacks, evaluated, asked])
  | answer a =>
      obtain ⟨c', t', k', same, ran, there, less⟩ := receive_right (P := P) (enter := enter)
        (sides := sides) right (x := .ends) (a := a)
        (c := ⟨shown', error', .answer a, dest, waiting, number⟩) (left := []) runs names rfl .ends
        (fun _ => From.nil _) (fun _ => Below.nil _) holds
      exact goes same ran there less
  | ends => exact goes_back rfl rfl
  | shows e v =>
      obtain ⟨t', step, fits⟩ := runs.passes (P := P) (enter := whatIsBegun enter) (past := effects shown')
        (f := .shows e) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) names rfl
      exact goes rfl (tree_step step rfl) (.begun right
        (c := ⟨shown' ++ [.effect e], error', .shows e v, dest, waiting, number⟩) holds names 0 fits)
        (by omega)
  | cut v =>
      obtain ⟨c₁, t', same, ran, there⟩ := cut_right (P := P) (enter := enter) right
        (c := ⟨shown', error', .cut v, dest, waiting, number⟩) (x := v) runs names rfl holds
      exact goes (by simp only [onStacks, same, Option.map_some]) ran there (by omega)
  | raises e =>
      obtain ⟨c', t', same, ran, there⟩ := fail_right (P := P) (enter := enter) (e := e) right
        (c := ⟨shown', error', .raises e, dest, waiting, number⟩) runs names rfl holds
      exact goes same ran there (by omega)
  | andThen v k => exact (leaf_of runs).elim
  | within v b => exact (leaf_of runs).elim
  | either v v' => exact (leaf_of runs).elim

end Machine

/-! ## The whole machine -/

section Whole

variable {G K B S A E X σ : Type*} {P : Program G K B S A E X}
  {I : Stacks σ (Waiting G K B S A E X)} {R : σ → Places G K B S A E X → Prop}

/-- However a goal is begun, natively or by the general evaluator, it stands for the general way. -/
theorem Program.Agrees.enter (agrees : P.Agrees) (use : Bool) (past : List E) (g : G) :
    StandsFor P.handingOver P.handingOver 0 past (P.enter use past g).2 (P.general past g) := by
  unfold Program.enter
  split
  · next known => exact agrees known
  · exact .refl _ past _

/-- **The machine on stacks goes on for the general evaluator alone**, from every state in which it stands
where the tree stands. -/
theorem on_stacks (right : I.Represents R) (agrees : P.Agrees) (sides : K → Side) {N : Type*}
    (use : N → Holding G K B S A E X σ → Bool) (note : N → Holding G K B S A E X σ → N) (n : N) {k : ℕ}
    {c : Holding G K B S A E X σ} {t : Stand G K B S A E X} (together : Together R k c t) :
    GoesOnFor (P.stackMachine I sides use note) (P.machine P.general) 2 k (n, c) t := by
  have stands (z : N × Holding G K B S A E X σ) :=
    level_simulates (kept_mixed (P := P) (enter := whatIsBegun (P.enter (use z.1 z.2)))
      (agrees.enter (use z.1 z.2))) fun past => .refl _ past _
  have sim : Simulates (P.stackMachine I sides use note) (P.machine P.general) 2
      fun k (z : N × Holding G K B S A E X σ) (y : Stand G K B S A E X) =>
        ∃ (i j : ℕ) (t : Stand G K B S A E X), Together R i z.2 t ∧
          Level (StandsFor P.handingOver P.handingOver) (j : ℕ∞) t y ∧ i + 2 * j ≤ k := by
    refine ⟨?_, ?_, ?_⟩
    · rintro k ⟨n, c⟩ y ⟨i, j, t, ⟨shown, error, -⟩, level, -⟩
      exact congrArg₂ Prod.mk (shown.trans level.1) (error.trans level.2.1)
    · rintro k ⟨n, c⟩ y z' ⟨i, j, t, together, level, enough⟩ next
      obtain ⟨c', step, rfl⟩ := Option.map_eq_some_iff.mp next
      rcases onStacks_right (P := P) (sides := sides) right together with
        ⟨c₁, m, t', i', step', ran, together', paid⟩ | ⟨stopped, -⟩
      · obtain rfl := Option.some.inj (step'.symm.trans step)
        obtain ⟨m', y', j', ran', level', paid'⟩ := (stands (n, c)).follows level ran
        exact ⟨m', y', i' + 2 * j', ran', ⟨i', j', t', together', level', le_rfl⟩, by omega⟩
      · exact absurd (stopped.symm.trans step) (by simp)
    · rintro k ⟨n, c⟩ y ⟨i, j, t, together, level, -⟩ stopped
      have none := Option.map_eq_none_iff.mp stopped
      rcases onStacks_right (P := P) (sides := sides) right together with
        ⟨c₁, -, -, -, step, -⟩ | ⟨-, m, t', ran, stops, seen⟩
      · exact absurd (none.symm.trans step) (by simp)
      · obtain ⟨m', y', j', ran', level', -⟩ := (stands (n, c)).follows level ran
        obtain ⟨m₁, y₁, ran₁, stops₁, seen₁⟩ := (stands (n, c)).stop level' stops
        have here := level'.seen (P.does (whatIsBegun (P.enter (use n c)))) P.handingOver
        have there := level.seen (P.does (whatIsBegun (P.enter (use n c)))) P.handingOver
        exact ⟨m' + m₁, y₁, Machine.run_trans ran' ran₁, stops₁,
          seen₁.trans (here.symm.trans (seen.trans there))⟩
  exact sim.goesOnFor ⟨k, 0, t, together, ⟨rfl, rfl, .refl _ _ _⟩, le_rfl⟩

/-- In the beginning they stand together. -/
theorem Together.start (right : I.Represents R) {st : σ} (empty : R st []) (w : Work G K B S A E X) :
    Together R 0 (w.startOn I st) w.start :=
  .begun right (c := ⟨[], none, .ends, ⟨[], none⟩, st, 0⟩) empty (.nil 0) 0 fun runs _ => by
    rwa [List.append_nil]

/-- **The machine on two stacks goes on for the general evaluator alone**: whoever does a goal, chosen anew
at every step, at any depth and nested in any way. It makes at most twice as many steps. -/
theorem on_two_stacks (agrees : P.Agrees) (sides : K → Side) {N : Type*}
    (use : N → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → Bool)
    (note : N → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → N) (n : N) (s : Side)
    (w : Work G K B S A E X) :
    GoesOnFor (P.stackMachine (twoStacks _) sides use note) (P.machine P.general) 2 0
      (n, w.startOn (twoStacks _) ⟨s, [], []⟩) w.start :=
  on_stacks (two_stacks_represent _) agrees sides use note n (.start (two_stacks_represent _) (.empty s) w)

/-- **Nobody who watches can tell the machine on two stacks from the general evaluator alone.** What it has
shown at any moment, effects and answers in their order, the general evaluator shows, and the other way
round; the one stops with an error or without exactly if the other does; and the one runs for ever exactly
if the other does. -/
theorem same_on_two_stacks (agrees : P.Agrees) (sides : K → Side) {N : Type*}
    (use : N → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → Bool)
    (note : N → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → N) (n : N) (s : Side)
    (w : Work G K B S A E X) :
    SameToWhoeverWatches (P.stackMachine (twoStacks _) sides use note)
      (n, w.startOn (twoStacks _) ⟨s, [], []⟩) (P.machine P.general) w.start :=
  sameToWhoeverWatches (on_two_stacks agrees sides use note n s w)

/-- **One stack that both machines share and two stacks with borders do the same.** -/
theorem one_stack_or_two (agrees : P.Agrees) (sides : K → Side) {N N' : Type*}
    (use : N → Holding G K B S A E X (OneStack (Waiting G K B S A E X)) → Bool)
    (note : N → Holding G K B S A E X (OneStack (Waiting G K B S A E X)) → N)
    (use' : N' → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → Bool)
    (note' : N' → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → N') (n : N) (n' : N')
    (s s' : Side) (w : Work G K B S A E X) :
    SameToWhoeverWatches (P.stackMachine (oneStack _) sides use note)
      (n, w.startOn (oneStack _) ⟨s, []⟩) (P.stackMachine (twoStacks _) sides use' note')
        (n', w.startOn (twoStacks _) ⟨s', [], []⟩) :=
  (sameToWhoeverWatches (on_stacks (one_stack_represents _) agrees sides use note n
    (.start (one_stack_represents _) rfl w))).trans (same_on_two_stacks agrees sides use' note' n' s' w).symm

end Whole

end Mettapedia.Machines.MixedExecution
