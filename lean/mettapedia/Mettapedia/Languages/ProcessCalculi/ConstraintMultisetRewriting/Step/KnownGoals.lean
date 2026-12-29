module

public import Mettapedia.Machines.AttemptsOnCredit
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.GoalsByReference

/-!
# Goals whose outcome was found beside the machine

A search is often carried out by a machine that looks different: its branches wait on a stack,
scopes are heights of this stack, the frames of all clauses lie in one arena, and goals are held by
reference to these frames (`GoalsByReference`). Something beside this machine may find out what the
next goal comes to: a table, a calculation, an evaluator. Then the machine need not do the goal. How
does its state look afterwards, and why may it go on from there?

## The idea

**As if it had done the goal itself, in one step.** A goal of which it is known what it comes to is
a goal of another language, in which it is done at once (`GoalLanguage.knowing`). The machine does
the goals of any language, and what its states stand for does not depend on the language. So the
state to which it comes in the other language stands for the state of the search in which the goal
is done; and what is known about the search from there on holds of the machine.

So whoever proves of a search, and of nothing else, that it may go on with the outcome of a goal has
proved it for all machines that go on for this search in the way of `ArenaStands`.

## What is proved

* `StepsAs`: how many steps of one machine a step of another is, and how this composes.
* `arena_steps`: a step of a machine with one arena is as many steps of the search as the move of
  its first branch is. So a step on a goal is at least one (`running_advances`), and exactly one if
  the search does the goal (`resting_step`).
* `related_top`: the next goal of the machine, read in its frame, is the next goal of the search.
* **`CompiledClauses.known_step`**: the state after the goal, `CompiledClauses.afterGoal`: the store
  is the one that was found, the goal is gone, and if nothing else is left to do in the clause, its
  frame is given back.
* `Machine.Saves.earlier`: who may go on from a state may go on from the state before it.

## What is not covered

Which outcomes are right: that is a question about the search (`WorthOfGoals`).
-/

@[expose] public section

set_option autoImplicit false

/-! ## How many steps a step is -/

namespace Mettapedia.Machines.CreditSimulation

universe u u' u'' v w

section Steps

variable {X : Type u} {Y : Type u'} {Z : Type u''} {A : Type w} {V : Type v}

/-- **What the step from `a` to `a'` is for `F`**: for every state that `a` stands for, a number of
steps for which `P` holds, and `a'` stands for the state where they lead. `s` steps are paid for each
of them. -/
def StepsAs (F : Machine X V) (s : ℕ) (R : ℕ → A → X → Prop) (P : ℕ → Prop) (a a' : A) : Prop :=
  ∀ ⦃κ x⦄, R κ a x → ∃ c x' κ', P c ∧ F.run c x = some x' ∧ R κ' a' x' ∧ κ' + 1 ≤ κ + s * c

variable {G : Machine Y V} {H : Machine Z V} {s s₁ s₂ : ℕ} {P : ℕ → Prop} {a a' : A}

/-- One step is one step, and that one is `c` steps. -/
theorem StepsAs.through {R₁ : ℕ → A → Y → Prop} {R₂ : ℕ → Y → Z → Prop}
    (first : StepsAs G s₁ R₁ (· = 1) a a')
    (second : ∀ {κ y y'}, R₁ κ a y → G.next y = some y' → StepsAs H s₂ R₂ P y y') :
    StepsAs H (s₁ * s₂) (Simulates.Through s₁ R₁ R₂) P a a' := by
  rintro κ z ⟨y, k₁, k₂, related₁, related₂, enough⟩
  obtain ⟨_, y', k₁', rfl, ran, related₁', paid₁⟩ := first related₁
  rw [Machine.run_one] at ran
  obtain ⟨c, z', k₂', holds, ran', related₂', paid₂⟩ := second related₁ ran related₂
  refine ⟨c, z', _, holds, ran', ⟨y', k₁', k₂', related₁', related₂', le_rfl⟩, ?_⟩
  have scaled := Nat.mul_le_mul_left s₁ paid₂
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc] at scaled
  omega

/-- One step is `c` steps, and each of them is one step. -/
theorem StepsAs.lockstep {R₁ : ℕ → A → Y → Prop} {R₂ : ℕ → Y → Z → Prop}
    (first : StepsAs G s R₁ P a a')
    (second : ∀ {κ y z c y'}, R₂ κ y z → G.run c y = some y' →
      ∃ z', H.run c z = some z' ∧ R₂ κ y' z') :
    StepsAs H s (Simulates.Through s R₁ R₂) P a a' := by
  rintro κ z ⟨y, k₁, k₂, related₁, related₂, enough⟩
  obtain ⟨c, y', k₁', holds, ran, related₁', paid⟩ := first related₁
  obtain ⟨z', ran', related₂'⟩ := second related₂ ran
  exact ⟨c, z', _, holds, ran', ⟨y', k₁', k₂, related₁', related₂', le_rfl⟩, by omega⟩

theorem StepsAs.mono {F : Machine X V} {R : ℕ → A → X → Prop} {P' : ℕ → Prop}
    (steps : StepsAs F s R P a a') (weaker : ∀ c, P c → P' c) : StepsAs F s R P' a a' :=
  fun _ _ related =>
    let ⟨c, x', κ', holds, rest⟩ := steps related
    ⟨c, x', κ', weaker c holds, rest⟩

/-- A step that is some steps of the search puts something into the account. -/
theorem StepsAs.advances {F : Machine X V} {R : ℕ → A → X → Prop}
    (steps : StepsAs F s R (0 < ·) a a') : Advances F s R a a' := steps

/-! ### Facts about the states of the search -/

section Keeping

variable {F : Machine X V} {R : ℕ → A → X → Prop} {M : Machine A V} {Q : X → Prop}

/-- A fact that every step of `F` keeps may be used in a simulation. -/
theorem Simulates.keeping (sim : Simulates M F s R) (kept : F.Keeps Q) :
    Simulates M F s fun k a x => Q x ∧ R k a x where
  seen := fun ⟨_, related⟩ => sim.seen related
  next := by
    rintro k a x a' ⟨holds, related⟩ one
    obtain ⟨c, x', k', ran, related', paid⟩ := sim.next related one
    exact ⟨c, x', k', ran, ⟨kept.run holds ran, related'⟩, paid⟩
  stop := fun ⟨_, related⟩ stopped => sim.stop related stopped

theorem Advances.keeping (advances : Advances F s R a a') (kept : F.Keeps Q) :
    Advances F s (fun k a x => Q x ∧ R k a x) a a' := by
  rintro κ x ⟨holds, related⟩
  obtain ⟨c, x', κ', positive, ran, related', paid⟩ := advances related
  exact ⟨c, x', κ', positive, ran, ⟨kept.run holds ran, related'⟩, paid⟩

/-- Who sees less sees the same steps. -/
theorem Advances.watch {W : Type*} (advances : Advances F s R a a') (look : V → W) :
    Advances (F.watch look) s R a a' := by
  rintro κ x related
  obtain ⟨c, x', κ', positive, ran, rest⟩ := advances related
  exact ⟨c, x', κ', positive, (Machine.watch_run ..).trans ran, rest⟩

end Keeping

/-- **An attempt that finds the state after one step of another machine** `F'` is right, if for `F`
it is right to go on from where this step leads. `F'` may be another machine for each attempt, and
`P` is any fact about the states of `F` that has to hold there, too. -/
theorem Attempt.Right.of_steps {W : Type*} {F : Machine X V} {T : Tariff}
    {R : ℕ → A → X → Prop} {P : X → Prop} {Q : A → Prop} {t : Attempt A}
    (inTime : ∀ ⦃i : ℕ⦄, i < t.work → ∀ ⦃κ x⦄, P x → R κ a x →
      ∃ n, F.Still n x ∧ i < T.pace * n + t.copied (i + 1))
    (found : ∀ ⦃i : ℕ⦄, t.work = i → ∀ ⦃a' saved⦄, t.result = some (a', saved) → Q a' ∧
      ∃ F' : Machine X W, StepsAs F' s R (· = 1) a a' ∧
        ∀ ⦃κ x x'⦄, P x → R κ a x → F'.next x = some x' → P x' ∧ ∃ n, F.Saves n x x' ∧
          saved ≤ n ∧ i + T.step * s < T.pace * n + t.copied (i + 1)) :
    t.Right F T (fun κ a x => P x ∧ R κ a x) Q a where
  inTime := fun i more κ x ⟨holds, related⟩ => inTime more holds related
  found i ended a' saved same := by
    obtain ⟨there, F', steps, right⟩ := found ended same
    refine ⟨there, fun κ x ⟨holds, related⟩ => ?_⟩
    obtain ⟨_, x', κ', rfl, ran, related', paid⟩ := steps related
    rw [Machine.run_one] at ran
    obtain ⟨holds', n, saves, earned, inTime⟩ := right holds related ran
    exact ⟨n, x', κ', s, saves, earned, ⟨holds', related'⟩, by omega, inTime⟩

/-- **Who may go on from a state may go on from the one before it**, if the step between them shows
nothing. One step less is saved. -/
theorem Machine.Saves.earlier {F : Machine X V} {n : ℕ} {x x' y : X} (saves : F.Saves (n + 1) x y)
    (one : F.next x' = some y) (silent : F.seen y = F.seen x') : F.Saves n x x' := by
  refine GoesOnFor.of_steps (R := fun k p z => ∃ j, p = (j, x') ∧
    GoesOnFor F.delayed F 1 k (j + 1, y) z) ?_ ?_ ?_ ⟨n, rfl, saves⟩
  · rintro k _ z ⟨j, rfl, goes⟩
    exact silent.symm.trans goes.seen
  · rintro k _ z p ⟨j, rfl, goes⟩ moved
    cases j with
    | zero =>
        obtain ⟨x₁, step, rfl⟩ := Option.map_eq_some_iff.mp moved
        obtain rfl := Option.some.inj (one.symm.trans step)
        obtain ⟨m, z', k', ran, goes', paid⟩ := goes.after (n := 1) (x' := (0, y)) rfl
        exact ⟨m, z', k', ran, .inr goes', by omega⟩
    | succ j =>
        obtain rfl := Option.some.inj moved
        obtain ⟨m, z', k', ran, goes', paid⟩ := goes.after (n := 1) (x' := (j + 1, y)) rfl
        exact ⟨m, z', k', ran, .inl ⟨j, rfl, goes'⟩, by omega⟩
  · rintro k _ z ⟨j, rfl, goes⟩ stopped
    cases j with
    | zero =>
        rw [show F.delayed.next (0, x') = (F.next x').map fun x => (0, x) from rfl, one] at stopped
        cases stopped
    | succ j => cases stopped

end Steps

end Mettapedia.Machines.CreditSimulation

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.SharedContinuation (Arena)
open Mettapedia.Machines.CreditSimulation

/-! ## A step of the machine with one arena -/

section Arenas

variable {L N B : Type → Type} [Scoped L] [Scoped N] [Scoped B] {α ε : Type}

/-- Every step of the machine with one arena is one step of the machine with stacks. -/
theorem shared_step {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (rules : List α → StackRules L N α ε) {m : SharedStack L N α ε}
    {p : Option (α ⊕ L Height × ℕ)} {below : List (Option (α ⊕ L Height × ℕ))}
    (shape : m.places = p :: below) :
    StepsAs (stackMachine fun found => (rules found).own) 1 (fun _ m y => m.Fits ∧ m.own = y)
      (· = 1) m (sharedStep keep rules m) := by
  rintro κ _ ⟨fits, rfl⟩
  obtain ⟨same, fits'⟩ := own_sharedStep enough rules fits
  refine ⟨1, _, κ, rfl, ?_, ⟨fits', rfl⟩, by omega⟩
  rw [Machine.run_one, same]
  simp only [stackMachine, SharedStack.own, shape, List.map_cons]

/-- A step of the stack is one step of the search, if no dead place is on top. -/
theorem stack_step {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {nested : ℕ → B Height → Prop} (nesting : ∀ found, Nesting (rules found) nested)
    {m : Stack α (B Height) ε} {x : α ⊕ B Height} {below : List (Option (α ⊕ B Height))}
    (shape : m.places = some x :: below) :
    StepsAs (searchMachine rules) 2 (fun k m v =>
      Stacked nested m.search.pending ∧ heights.view m.search = v ∧ dead m.places ≤ k) (· = 1) m
        (stackStep rules m) := by
  rintro κ _ ⟨stacked, rfl, enough⟩
  have searched := search_stackStep rules m
  have busy : m.idle = false := by simp only [Stack.idle, shape]
  rw [busy] at searched
  simp only [Bool.false_eq_true, ite_false] at searched
  have keeps := heights_keep nesting
  refine ⟨1, viewStep rules (heights.view m.search), dead (stackStep rules m).places, rfl, ?_,
    ⟨searched ▸ keeps.step m.search stacked, ?_, le_rfl⟩, ?_⟩
  · rw [Machine.run_one]
    simp only [searchMachine, Naming.view, Stack.search, shape, tagged, Naming.viewPending]
  · rw [searched, view_step heights_lawful natural m.search (keeps.fits m.search stacked)]
  · have := dead_stackStep_le rules m
    omega

/-- Steps of the search without names are steps of the search under a naming. -/
theorem search_lockstep {T S : Type} {N : Naming T S} (lawful : N.Lawful)
    {rules : List α → Rules B α ε} (natural : ∀ found, (rules found).Natural)
    {Good : Progress T α (B S) ε → Prop} (keeps : N.Keeps rules Good) {v v' : Seen B α ε}
    {c : Progress T α (B S) ε} {n : ℕ} (related : Good c ∧ N.view c = v)
    (ran : (searchMachine rules).run n v = some v') :
    ∃ c', (progressMachine N rules).run n c = some c' ∧ Good c' ∧ N.view c' = v' := by
  induction n generalizing v c with
  | zero =>
      obtain rfl := Option.some.inj ran
      exact ⟨c, rfl, related⟩
  | succ n ih =>
      obtain ⟨good, rfl⟩ := related
      obtain ⟨v₁, one, rest⟩ := Option.bind_eq_some_iff.mp ran
      rcases shape : c.pending with _ | ⟨e, pending⟩
      · simp [searchMachine, Naming.view, shape, Naming.viewPending] at one
      · have moved : (progressMachine N rules).next c = some (step N rules c) := by
          simp only [progressMachine, shape]
        have same : N.view (step N rules c) = v₁ := by
          rw [view_step lawful natural c (keeps.fits c good)]
          simpa [searchMachine, Naming.view, shape, Naming.viewPending] using one
        obtain ⟨c', ran', related'⟩ := ih ⟨keeps.step c good, same⟩ rest
        exact ⟨c', by rw [Machine.run_succ, moved]; exact ran', related'⟩

end Arenas

/-! ## A step of the first branch -/

section Branches

variable {B' B : Type → Type} [Scoped B'] [Scoped B] {α ε : Type}
  {stands : ∀ S : Type, B' S → List (α ⊕ B S) → Prop} {credit : ∀ S : Type, B' S → ℕ} {s : ℕ}

/-- **The same move on both sides leads to states that belong together.** -/
theorem matches_act
    (renamed : ∀ {S T : Type} (f : S → T) {b : B' S} {xs : List (α ⊕ B S)}, stands S b xs →
      stands T (rename f b) (xs.map (renameItem f)))
    (found : List α) (raised : Option ε) {move : Move B' α ε Cover} {move' : Move B α ε Cover}
    (same : move.Matches stands move') {rest : List (α ⊕ B' Cover)} {sizes : List ℕ}
    {ys : List (α ⊕ B Cover)} (waits : Waits (stands Cover) rest sizes ys) :
    (Seen.act found raised rest move).found =
        (Seen.act found raised ys (move'.rename (Cover.spread sizes))).found ∧
      (Seen.act found raised rest move).raised =
        (Seen.act found raised ys (move'.rename (Cover.spread sizes))).raised ∧
      ∃ sizes', Waits (stands Cover) (Seen.act found raised rest move).waiting sizes'
        (Seen.act found raised ys (move'.rename (Cover.spread sizes))).waiting := by
  obtain ⟨left, right⟩ := waits.lengths
  have alone : ∀ {b' : B' Cover} {b : B Cover}, stands Cover b' [.inr b] →
      Waits (stands Cover) (.inr b' :: rest) (1 :: sizes)
        (.inr (rename (Cover.spread sizes) b) :: ys) := by
    intro b' b here
    have := Waits.branch here waits
    rwa [splitSeen_one] at this
  cases same with
  | answer a => exact ⟨rfl, rfl, _, waits⟩
  | raise e => exact ⟨rfl, rfl, _, .nil⟩
  | next here => exact ⟨rfl, rfl, _, alone here⟩
  | split blocks =>
      obtain ⟨more, -, -, waits'⟩ := waits.split renamed blocks
      exact ⟨rfl, rfl, _, waits'⟩
  | @fork b₁' b₂' b₁ b₂ first second =>
      refine ⟨rfl, rfl, 1 :: 1 :: sizes, ?_⟩
      have waits' := Waits.branch (renamed (forkCover rest.length) first) (alone second)
      rw [show [Sum.inr b₁].map (renameItem (α := α) (forkCover rest.length)) =
          [.inr (rename (forkCover rest.length) b₁)] from rfl, splitSeen_one,
        Scoped.rename_rename] at waits'
      simp only [Seen.act, Move.rename, Scoped.rename_rename]
      rw [show forkCover ys.length ∘ Inside.map (Cover.spread sizes) =
          Cover.spread (1 :: sizes) ∘ forkCover rest.length from
        funext fun o => (spread_forkCover left right o).symm]
      exact waits'
  | @commit c b' b₁ here =>
      refine ⟨rfl, rfl, 1 :: strike c.2 sizes, ?_⟩
      have waits' := Waits.branch (renamed (Cover.strike c.2) here) (waits.strike renamed c.2)
      rw [show [Sum.inr b₁].map (renameItem (α := α) (Cover.strike c.2)) =
          [.inr (rename (Cover.strike c.2) b₁)] from rfl, splitSeen_one, Scoped.rename_rename]
        at waits'
      simp only [Seen.act, Move.rename, Scoped.rename_rename]
      rw [show Cover.strike (Cover.spread sizes c).2 ∘ Cover.spread sizes =
          Cover.spread (strike c.2 sizes) ∘ Cover.strike c.2 from
        funext fun c' => Cover.strike_spread sizes c.2 c']
      exact waits'

variable {fast : List α → Rules B' α ε} {rules : List α → Rules B α ε}

/-- The first branch makes a move that is some steps of the branch that it stands for. -/
theorem first_advances (sim : BranchSimulation fast rules stands credit s) {v : Seen B' α ε}
    {b : B' Cover} {rest : List (α ⊕ B' Cover)} (shape : v.waiting = .inr b :: rest)
    (follows : ∀ xs, stands Cover b xs →
      (fast v.found Cover b).Follows stands rules v.found xs 1)
    (cost : (fast v.found Cover b).credit credit + 1 ≤ credit Cover b + s) :
    StepsAs (searchMachine rules) s (fun k v' v => v'.found = v.found ∧ v'.raised = v.raised ∧
      (∃ sizes, Waits (stands Cover) v'.waiting sizes v.waiting) ∧
        credits credit v'.waiting ≤ k) (0 < ·) v (viewStep fast v) := by
  obtain ⟨found, _, raised⟩ := v
  dsimp only at shape follows cost
  subst shape
  rintro κ ⟨_, waiting, _⟩ ⟨rfl, rfl, ⟨sizes, waits⟩, enough⟩
  dsimp only at waits enough
  cases waits with
  | @branch _ zs _ sizes ys here waits =>
      obtain ⟨n, v', more, ran, sameFound, sameRaised, waits'⟩ :=
        follows_act sim.renamed raised (follows zs here) waits
      refine ⟨n, v', _, more, ran, ⟨sameFound, sameRaised, waits', le_rfl⟩, ?_⟩
      have kept := credits_act sim.credit_renamed found raised rest (fast found Cover b)
      have paid := Nat.mul_le_mul_left s more
      rw [credits_cons, show credits (α := α) credit [.inr b] = credit Cover b by
        simp [credits]] at enough
      change credits credit (Seen.act found raised rest (fast found Cover b)).waiting + 1 ≤ _
      omega

/-- The first branch makes the move of the branch that it stands for: this is one step. -/
theorem first_step (sim : BranchSimulation fast rules stands credit s)
    (natural : ∀ found, (rules found).Natural) {v : Seen B' α ε} {b : B' Cover}
    {rest : List (α ⊕ B' Cover)} (shape : v.waiting = .inr b :: rest)
    (same : ∀ xs, stands Cover b xs → ∃ b₁, xs = [.inr b₁] ∧
      (fast v.found Cover b).Matches stands (rules v.found Cover b₁))
    (cost : (fast v.found Cover b).credit credit + 1 ≤ credit Cover b + s) :
    StepsAs (searchMachine rules) s (fun k v' v => v'.found = v.found ∧ v'.raised = v.raised ∧
      (∃ sizes, Waits (stands Cover) v'.waiting sizes v.waiting) ∧
        credits credit v'.waiting ≤ k) (· = 1) v (viewStep fast v) := by
  obtain ⟨found, _, raised⟩ := v
  dsimp only at shape same cost
  subst shape
  rintro κ ⟨_, waiting, _⟩ ⟨rfl, rfl, ⟨sizes, waits⟩, enough⟩
  dsimp only at waits enough
  cases waits with
  | @branch _ zs _ sizes ys here waits =>
      obtain ⟨b₁, rfl, same⟩ := same zs here
      obtain ⟨sameFound, sameRaised, waits'⟩ :=
        matches_act sim.renamed found raised same waits
      refine ⟨1, _, _, rfl, ?_, ⟨sameFound, sameRaised, waits', le_rfl⟩, ?_⟩
      · rw [Machine.run_one, splitSeen_one]
        exact congrArg (fun move => some (Seen.act found raised ys move))
          (natural found _ _ (Cover.spread sizes) b₁)
      · have kept := credits_act sim.credit_renamed found raised rest (fast found Cover b)
        rw [credits_cons, show credits (α := α) credit [.inr b] = credit Cover b by
          simp [credits]] at enough
        change credits credit (Seen.act found raised rest (fast found Cover b)).waiting + 1 ≤ _
        omega

end Branches

/-! ## The whole way -/

section Whole

variable {L N B : Type → Type} [Scoped L] [Scoped N] [Scoped B] {α ε : Type}
  {stands : ∀ S : Type, Framed L N S → List (α ⊕ B S) → Prop}
  {credit : ∀ S : Type, Framed L N S → ℕ} {nested : ℕ → Framed L N Height → Prop} {s : ℕ}

/-- **A step of the machine is as many steps of the search as the move of its first branch is.** -/
theorem arena_steps {keep : ℕ → ℕ → ℕ} (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    {fast : List α → StackRules L N α ε} {rules : List α → Rules B α ε}
    (natural : ∀ found, (fast found).Natural) (nesting : ∀ found, Nesting (fast found).own nested)
    (names : ∀ found, (rules found).Natural) {P : ℕ → Prop} {m : SharedStack L N α ε}
    {l : L Height} {root : ℕ} {below : List (Option (α ⊕ L Height × ℕ))}
    (shape : m.places = some (.inr (l, root)) :: below)
    (first : ∀ (g : Height → Cover) (rest : List (α ⊕ Framed L N Cover)),
      StepsAs (searchMachine rules) s (fun k v' v => v'.found = v.found ∧ v'.raised = v.raised ∧
        (∃ sizes, Waits (stands Cover) v'.waiting sizes v.waiting) ∧
          credits credit v'.waiting ≤ k) P
            ⟨m.found, .inr (rename g ⟨l, m.arena.expand root⟩) :: rest, m.raised⟩
            (viewStep (fun found => (fast found).own)
              ⟨m.found, .inr (rename g ⟨l, m.arena.expand root⟩) :: rest, m.raised⟩)) :
    StepsAs (progressMachine addresses rules) (2 * s) (ArenaStands stands credit nested s) P m
      (sharedStep keep fast m) := by
  have chain : StepsAs (progressMachine addresses rules) (1 * (2 * s))
      (ArenaStands stands credit nested s) P m (sharedStep keep fast m) := by
    refine (shared_step enough fast shape).through ?_
    rintro κ _ y' ⟨fits, rfl⟩ moved
    have top : m.own.places = some (.inr ⟨l, m.arena.expand root⟩) ::
        below.map (Option.map (withFrames m.arena)) := by
      simp only [SharedStack.own, shape, List.map_cons, Option.map_some, withFrames, Sum.map_inr]
    have here : stackStep (fun found => (fast found).own) m.own = y' := by
      simpa only [stackMachine, top, Option.some.injEq] using moved
    subst here
    refine (stack_step (fun found => (natural found).own) nesting top).through ?_
    rintro κ' _ v' ⟨stacked, rfl, -⟩ moved'
    have view : heights.view m.own.search = ⟨m.found, .inr (rename (heights.cover
        (below.map (Option.map (withFrames m.arena))).length
          ((tagged (below.map (Option.map (withFrames m.arena)))).map Prod.fst))
        ⟨l, m.arena.expand root⟩) ::
          heights.viewPending (tagged (below.map (Option.map (withFrames m.arena)))),
        m.raised⟩ := by
      simp only [Naming.view, Stack.search, top, tagged, Naming.viewPending, renameItem_inr]
      rfl
    have step : viewStep (fun found => (fast found).own) (heights.view m.own.search) = v' := by
      rw [view] at moved' ⊢
      exact Option.some.inj moved'
    subst step
    rw [view]
    exact (first _ _).lockstep fun related ran =>
      search_lockstep addresses_lawful names (addresses_keep names) related ran
  rwa [Nat.one_mul] at chain

omit [Scoped L] [Scoped N] in
/-- What waits after the first branch of the machine, and what this branch stands for. -/
theorem Waits.first {stands : Framed L N Cover → List (α ⊕ B Cover) → Prop} {b : Framed L N Cover}
    {xs : List (α ⊕ Framed L N Cover)} {sizes : List ℕ} {zs : List (α ⊕ B Cover)}
    (waits : Waits stands (.inr b :: xs) sizes zs) :
    ∃ here ys sizes', stands b here ∧
      zs = splitSeen ys.length (here.map (renameItem (some ∘ Cover.spread sizes'))) ++ ys := by
  cases waits with
  | branch here _ => exact ⟨_, _, _, here, rfl⟩

/-- **The same branch, but for the names of its scopes**: `b'` at the node `u` of a search, and `b` at
the height `j` of a stack. A scope covers the branch itself in the one if it does so in the other. So
a commitment to it takes away in both what the branch leaves waiting, or in neither. -/
def SameBranch (u : List ℕ) (b' : B (List ℕ)) (j : ℕ) (b : B Height) : Prop :=
  ∃ (f : List ℕ → Cover) (g : Height → Cover), (∀ s, (f s).1 = addresses.covers s u) ∧
    (∀ s, (g s).1 = heights.covers s j) ∧ rename f b' = rename g b

/-- **The first branch of the machine stands for the first branch of the search**, but for the names
of scopes. -/
theorem arena_top {κ : ℕ} {m : SharedStack L N α ε} {x : Progress (List ℕ) α (B (List ℕ)) ε}
    (related : ArenaStands stands credit nested s κ m x)
    {l : L Height} {root : ℕ} {below : List (Option (α ⊕ L Height × ℕ))}
    (shape : m.places = some (.inr (l, root)) :: below) {b : B Height}
    (one : ∀ (g : Height → Cover) (xs : List (α ⊕ B Cover)),
      stands Cover (rename g ⟨l, m.arena.expand root⟩) xs → xs = [.inr (rename g b)]) :
    ∃ u b' rest, x = ⟨m.found, (u, .inr b') :: rest, m.raised⟩ ∧
      SameBranch u b' below.length b := by
  obtain ⟨_, _, _, ⟨-, rfl⟩, ⟨_, _, _, ⟨-, rfl, -⟩, ⟨_, _, _,
    ⟨sameFound, sameRaised, ⟨sizes, waits⟩, -⟩, ⟨-, rfl⟩, -⟩, -⟩, -⟩ := related
  have top : m.own.places = some (.inr ⟨l, m.arena.expand root⟩) ::
      below.map (Option.map (withFrames m.arena)) := by
    simp only [SharedStack.own, shape, List.map_cons, Option.map_some, withFrames, Sum.map_inr]
  simp only [Naming.view, Stack.search, top, tagged, Naming.viewPending, renameItem_inr]
    at sameFound sameRaised waits
  obtain ⟨here, ys, sizes', stood, whole⟩ := waits.first
  obtain rfl := one _ _ stood
  rw [splitSeen_one, Scoped.rename_rename] at whole
  obtain ⟨found, pending, raised⟩ := x
  dsimp only at sameFound sameRaised whole
  subst sameFound sameRaised
  cases pending with
  | nil => cases whole
  | cons e rest =>
      obtain ⟨u, a | b'⟩ := e
      · cases whole
      · refine ⟨u, b', rest, rfl, _, _, fun _ => rfl, fun s => ?_,
          Sum.inr.inj (List.cons.inj whole).1⟩
        change heights.covers s (below.map (Option.map (withFrames m.arena))).length = _
        rw [List.length_map]

end Whole

/-! ## Goals by reference -/

namespace CompiledClauses

variable {R G : Type → Type} [Scoped R] [Scoped G] {Env Call Rule σ ω ε : Type}

section Running

variable {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε}
  {written : ∀ S : Type, R S → List (Use S)} {uses : ∀ S : Type, G S → List (Use S)}
  [Inhabited Env] {most : ℕ} {keep : ℕ → ℕ → ℕ}
  {m : SharedStack (Activity Call Rule σ (EitherForm R G)) (GoalFrame Env (EitherForm R G)) ω ε}
  {τ : σ} {K : List (EitherForm R G Height)} {root : ℕ}
  {below : List (Option (ω ⊕ Activity Call Rule σ (EitherForm R G) Height × ℕ))}

/-- **A step on a goal is a step of the search**, or several, whatever is compiled. Only the steps
that try rules, or take a dead place away, are none. -/
theorem running_advances (ok : C.Admissible L written uses most)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (shape : m.places = some (.inr (.run τ K, root)) :: below) :
    Advances (progressMachine addresses L.rules) (2 * (most + 2)) (C.Related written uses most) m
      (sharedStep keep (C.rules L) m) := by
  refine (arena_steps enough (fun found => rules_natural ok.language ok.names found)
    (fun found => rules_nesting ok.languageNests ok.nests found)
    (fun found => ok.language.rules found) shape fun g rest => ?_).advances
  refine first_advances (simulates ok.language ok.sound ok.bounded) rfl ?_ ?_
  · rintro _ rfl
    exact run_follows ok.language ok.sound m.found τ (K.map (rename g))
      ((m.arena.expand root).map (rename g))
  · have cost := run_credit (L := L) ok.bounded m.found τ (K.map (rename g))
      ((m.arena.expand root).map (rename g))
    change (((C.rules L m.found).own Cover ⟨.run τ (K.map (rename g)),
      (m.arena.expand root).map (rename g)⟩).credit triesLeft) + 1 ≤ 0 + (most + 2)
    simp only [StackRules.own, credit_onto, CompiledClauses.rules]
    omega

/-- When the clauses rest, the search does the first goal. -/
theorem resting_run_matches {S : Type} (found : List ω) (τ : σ) (K : List (EitherForm R G S))
    (frames : List (GoalFrame Env (EitherForm R G) S)) :
    ((C.resting.run L found τ K frames).2.onto
        (frames.drop (C.resting.run L found τ K frames).1)).Matches C.resting.Stands
      (L.rules found S ⟨C.resting.readAll K frames, τ⟩) := by
  rw [← C.resting.readAll_settle K frames]
  simp only [run]
  cases left : (settle K frames).2 with
  | nil =>
      rw [settle_done left]
      exact .split (.answer .nil)
  | cons a K' =>
      rw [← List.drop_drop]
      have there := perform_matches (Sound.resting C L) found τ a K'
        (frames.drop (settle K frames).1)
      cases a <;> exact there

/-- **When the clauses rest, a step on a goal is one step of the search.** -/
theorem resting_step (ok : C.resting.Admissible L written uses most)
    (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (shape : m.places = some (.inr (.run τ K, root)) :: below) :
    StepsAs (progressMachine addresses L.rules) (2 * (most + 2)) (C.Related written uses most)
      (· = 1) m (sharedStep keep (C.resting.rules L) m) := by
  rw [Related, ← C.stands_selecting (fun _ _ _ _ _ => none) fun _ _ _ _ _ => none]
  refine arena_steps enough (fun found => rules_natural ok.language ok.names found)
    (fun found => rules_nesting ok.languageNests ok.nests found)
    (fun found => ok.language.rules found) shape fun g rest => ?_
  refine first_step (simulates ok.language ok.sound ok.bounded)
    (fun found => ok.language.rules found) rfl ?_ ?_
  · rintro _ rfl
    exact ⟨_, rfl, resting_run_matches m.found τ (K.map (rename g))
      ((m.arena.expand root).map (rename g))⟩
  · have cost := run_credit (L := L) ok.bounded m.found τ (K.map (rename g))
      ((m.arena.expand root).map (rename g))
    change (((C.resting.rules L m.found).own Cover ⟨.run τ (K.map (rename g)),
      (m.arena.expand root).map (rename g)⟩).credit triesLeft) + 1 ≤ 0 + (most + 2)
    simp only [StackRules.own, credit_onto, CompiledClauses.rules]
    omega

/-- **What the machine is about to do is what the search is about to do**: the goals of its first
branch, read in their frames, are those of the first branch of the search, in the same store, but
for the names of scopes. -/
theorem related_top {κ : ℕ} {x : Progress (List ℕ) ω (Agenda G σ (List ℕ)) ε}
    (related : C.Related written uses most κ m x)
    (shape : m.places = some (.inr (.run τ K, root)) :: below) :
    ∃ u goals rest, x = ⟨m.found, (u, .inr ⟨goals, τ⟩) :: rest, m.raised⟩ ∧
      SameBranch u (⟨goals, τ⟩ : Agenda G σ (List ℕ)) below.length
        ⟨C.readAll K (m.arena.expand root), τ⟩ := by
  obtain ⟨u, ⟨goals, τ'⟩, rest, same, f, g, own, own', equal⟩ := arena_top
    (b := (⟨C.readAll K (m.arena.expand root), τ⟩ : Agenda G σ Height)) related shape
    fun g xs here => by
      refine (show xs = [Sum.inr ⟨C.readAll (K.map (rename g))
        ((m.arena.expand root).map (rename g)), τ⟩] from here).trans ?_
      rw [readAll_rename]
      rfl
  obtain ⟨-, rfl⟩ := Agenda.mk.inj equal
  exact ⟨u, goals, rest, same, f, g, own, own', equal⟩

end Running

end CompiledClauses

/-! ## Goals of which it is known what they come to -/

section Known

variable {G : Type → Type} [Scoped G] {σ ω ε : Type}

/-- **The same goals, but of some of them it is known what they come to** in a store: another store,
or no answer. They are done at once. -/
def GoalLanguage.knowing (L : GoalLanguage G σ ω ε)
    (known : ∀ S : Type, G S → σ → Option (Option σ)) : GoalLanguage G σ ω ε where
  answer := L.answer
  act found S a τ :=
    match known S a τ with
    | some (some τ') => .next ⟨[], τ'⟩
    | some none => .split []
    | none => L.act found S a τ
  catches := L.catches

variable {L : GoalLanguage G σ ω ε} {known : ∀ S : Type, G S → σ → Option (Option σ)}
  {uses : ∀ S : Type, G S → List (Use S)}

theorem GoalLanguage.Natural.knowing (natural : L.Natural)
    (blind : ∀ {S T : Type} (f : S → T) (a : G S) (τ : σ),
      known T (rename f a) τ = known S a τ) : (L.knowing known).Natural where
  act found S T f a τ := by
    simp only [GoalLanguage.knowing, blind]
    cases known S a τ with
    | none => exact natural.act found f a τ
    | some o => cases o <;> rfl
  catches := natural.catches

theorem GoalLanguage.Nests.knowing (nests : L.Nests uses) : (L.knowing known).Nests uses where
  renamed := nests.renamed
  mentions := nests.mentions
  act := by
    intro found τ j a rest nested
    simp only [GoalLanguage.knowing]
    cases known Height a τ with
    | none => exact nests.act found τ nested
    | some o =>
        cases o with
        | none =>
            intro b member
            simp at member
        | some τ' => exact nested.later
  catches := nests.catches

/-- In the search such a goal is one step. -/
theorem knowing_next {found : List ω} {u : List ℕ} {a : G (List ℕ)} {K : List (G (List ℕ))} {τ : σ}
    {rest : List (List ℕ × (ω ⊕ Agenda G σ (List ℕ)))} {raised : Option ε} {o : Option σ}
    (is : known (List ℕ) a τ = some o) :
    (progressMachine addresses (L.knowing known).rules).next
        ⟨found, (u, .inr ⟨a :: K, τ⟩) :: rest, raised⟩ =
      some (match (generalizing := false) o with
        | some τ' => ⟨found, (u, .inr ⟨K, τ'⟩) :: rest, raised⟩
        | none => ⟨found, rest, raised⟩) := by
  simp only [progressMachine, step, GoalLanguage.rules, GoalLanguage.knowing, is]
  cases o <;> rfl

end Known

namespace CompiledClauses

section After

variable {R G : Type → Type} [Scoped R] [Scoped G] {Env Call Rule σ ω ε : Type}
  {C : CompiledClauses R G Env Call Rule σ ω ε} {L : GoalLanguage G σ ω ε}
  {written : ∀ S : Type, R S → List (Use S)} {uses : ∀ S : Type, G S → List (Use S)}
  {known : ∀ S : Type, G S → σ → Option (Option σ)} [Inhabited Env] {most : ℕ} {keep : ℕ → ℕ → ℕ}
  {m : SharedStack (Activity Call Rule σ (EitherForm R G)) (GoalFrame Env (EitherForm R G)) ω ε}
  {τ : σ} {a : EitherForm R G Height} {K : List (EitherForm R G Height)} {root : ℕ}
  {below : List (Option (ω ⊕ Activity Call Rule σ (EitherForm R G) Height × ℕ))} {o : Option σ}

omit [Inhabited Env] in
theorem Admissible.knowing (ok : C.Admissible L written uses most)
    (blind : ∀ {S T : Type} (f : S → T) (a : G S) (τ : σ),
      known T (rename f a) τ = known S a τ) :
    C.resting.Admissible (L.knowing known) written uses most where
  language := ok.language.knowing blind
  languageNests := ok.languageNests.knowing
  names := ok.resting.names
  nests := ok.resting.nests
  sound := .resting C _
  bounded := ok.resting.bounded

variable (C) in
/-- **The state after the first goal was done** outside of the machine: it came to the store `τ'`,
or, with `none`, to no answer. The goal is gone. If nothing else is left to do for the clause, its
frame goes, too, and the arena is cut back as after any step. -/
def afterGoal (keep : ℕ → ℕ → ℕ) (o : Option σ)
    (m : SharedStack (Activity Call Rule σ (EitherForm R G)) (GoalFrame Env (EitherForm R G)) ω ε) :
    SharedStack (Activity Call Rule σ (EitherForm R G)) (GoalFrame Env (EitherForm R G)) ω ε :=
  match m.places with
  | some (.inr (.run _ (a :: K), root)) :: below =>
      let left := settle (C.afterFirst (envOf (m.arena.expand root)) a K) (m.arena.expand root)
      sharedAct keep m.found m.raised below m.arena (m.arena.pop left.1 root)
        (match o with
          | some τ' => .next ⟨.run τ' left.2, []⟩
          | none => .split [])
  | _ => m

/-- It is the state to which the machine comes by itself, if it knows what the goal comes to. -/
theorem afterGoal_eq (shape : m.places = some (.inr (.run τ (a :: K), root)) :: below)
    (is : known Height ((C.known (envOf (m.arena.expand root))).read a).first τ = some o) :
    sharedStep keep (C.resting.rules (L.knowing known)) m = C.afterGoal keep o m := by
  have still : settle (a :: K) (m.arena.expand root) = (0, a :: K) := by
    cases m.arena.expand root <;> rfl
  have performed : C.resting.run (L.knowing known) m.found τ (a :: K) (m.arena.expand root) =
      ((settle (C.afterFirst (envOf (m.arena.expand root)) a K) (m.arena.expand root)).1,
        match (generalizing := false) o with
        | some τ' => .next ⟨.run τ'
            (settle (C.afterFirst (envOf (m.arena.expand root)) a K) (m.arena.expand root)).2, []⟩
        | none => .split []) := by
    have one : C.resting.first (L.knowing known) m.found τ a K (m.arena.expand root) =
        C.resting.perform (L.knowing known) m.found τ a K (m.arena.expand root) := by
      cases a <;> rfl
    simp only [run, still, List.drop_zero, Nat.zero_add, one, perform]
    change C.resting.goOn (L.knowing known) (((L.knowing known).act m.found Height
      ((C.known (envOf (m.arena.expand root))).read a).first τ).map _ id) _ _ _ = _
    simp only [GoalLanguage.knowing, is]
    cases o <;> rfl
  simp only [sharedStep, afterGoal, shape, rules, performed]

/-- **The outcome of a goal may be used in the machine.** The state after the goal is, for every
state of the search that the machine stands for, one step further in the search that knows the
outcome. -/
theorem known_step (ok : C.Admissible L written uses most) (enough : ∀ n l, n ≤ l → n ≤ keep n l)
    (blind : ∀ {S T : Type} (f : S → T) (a : G S) (τ : σ), known T (rename f a) τ = known S a τ)
    (shape : m.places = some (.inr (.run τ (a :: K), root)) :: below)
    (is : known Height ((C.known (envOf (m.arena.expand root))).read a).first τ = some o) :
    StepsAs (progressMachine addresses (L.knowing known).rules) (2 * (most + 2))
      (C.Related written uses most) (· = 1) m (C.afterGoal keep o m) := by
  rw [← afterGoal_eq (L := L) (keep := keep) shape is]
  exact resting_step (ok.knowing blind) enough shape

end After

end CompiledClauses

/-! ## Axioms -/

#print axioms StepsAs.through
#print axioms Attempt.Right.of_steps
#print axioms Machine.Saves.earlier
#print axioms arena_steps
#print axioms arena_top
#print axioms CompiledClauses.running_advances
#print axioms CompiledClauses.related_top
#print axioms CompiledClauses.known_step

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment
