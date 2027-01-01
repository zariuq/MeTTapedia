module

public import Mettapedia.Machines.MixedExecution.WorkOnStacks
public import Mettapedia.Machines.VersionedValidation.WholeRuns

/-!
# The machine on two stacks, with a memory at each place

Two changes together. Goals that the fast machine does not know are handed over, one at a time
(`Machines.MixedExecution.WorkOnStacks`). And whenever something is decided by reading the program, how a goal
is begun or what the general evaluator does at a call, the decision is remembered at its place, with the
counters of what was read, and used again as long as none of them has moved
(`Machines.VersionedValidation.WholeRuns`). The program that is read is changed by the effects of the run
itself.

* **`remembering_on_two_stacks`**: nobody who watches can tell this machine from the general evaluator alone,
  which reads everything anew.

What has to be true is what each of the two changes needs by itself: the native way of each goal agrees with the
general one (`Program.Agrees`), and the counters tell of every change that an effect makes (`Reads.Told`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation
open Mettapedia.Machines.VersionedValidation (Deciding)

section Runs

variable {Y Z A E X : Type*}

/-- **If one machine stands where the other stands after any number of steps**, nobody can tell the two
apart. -/
theorem same_of_runs {M : Machine Y (List (Shown A E) × Option X)}
    {N : Machine Z (List (Shown A E) × Option X)} {f : Y → Z} (seen : ∀ y, M.seen y = N.seen (f y)) {y : Y}
    (runs : ∀ n, (M.run n y).map f = N.run n (f y)) : SameToWhoeverWatches M y N (f y) := by
  have there {n : ℕ} {y' : Y} (ran : M.run n y = some y') : N.run n (f y) = some (f y') := by
    rw [← runs, ran]; rfl
  have back {n : ℕ} {z : Z} (ran : N.run n (f y) = some z) : ∃ y', M.run n y = some y' ∧ f y' = z :=
    Option.map_eq_some_iff.mp ((runs n).trans ran)
  have stops {n : ℕ} {y' : Y} (ran : M.run n y = some y') : M.next y' = none ↔ N.next (f y') = none := by
    have more := runs (n + 1)
    rw [Machine.run_add, Machine.run_add, ran, there ran] at more
    simp only [Option.bind_some, Machine.run_one] at more
    rw [← more, Option.map_eq_none_iff]
  refine ⟨fun xs => ⟨?_, ?_⟩, fun s => ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨n, y', ran, holds⟩
    exact ⟨n, f y', there ran, seen y' ▸ holds⟩
  · rintro ⟨n, z, ran, holds⟩
    obtain ⟨y', ran', rfl⟩ := back ran
    exact ⟨n, y', ran', (seen y').symm ▸ holds⟩
  · rintro ⟨n, y', ran, stopped, same⟩
    exact ⟨n, f y', there ran, (stops ran).mp stopped, (seen y').symm.trans same⟩
  · rintro ⟨n, z, ran, stopped, same⟩
    obtain ⟨y', ran', rfl⟩ := back ran
    exact ⟨n, y', ran', (stops ran').mpr stopped, (seen y').trans same⟩
  · intro ever n
    obtain ⟨y', ran⟩ := ever n
    exact ⟨f y', there ran⟩
  · intro ever n
    obtain ⟨z, ran⟩ := ever n
    obtain ⟨y', ran', -⟩ := back ran
    exact ⟨y', ran'⟩

end Runs

variable {G K B S A E X σ : Type*} {P : Program G K B S A E X} {I : Stacks σ (Waiting G K B S A E X)}

/-! ## A step shows one thing at most -/

theorem begin_shown (w : Work G K B S A E X) (c : Holding G K B S A E X σ) (dest : Receiver K) :
    (begin I c w dest).shown = c.shown := by
  induction w generalizing c dest with
  | andThen w k ih => exact ih c _
  | within w b ih => exact ih { c with waiting := I.put (.box c.names b dest) c.waiting, names := c.names + 1 } _
  | either w v ih _ => exact ih { c with waiting := I.put (.alternative v dest) c.waiting } _
  | _ => rfl

/-- At most one more has been shown. -/
def OneMore (c c' : Holding G K B S A E X σ) : Prop :=
  c'.shown = c.shown ∨ ∃ x, c'.shown = c.shown ++ [x]

theorem goBack_shown {c c' : Holding G K B S A E X σ} (step : goBack P I c = some c') : OneMore c c' := by
  obtain ⟨⟨y, st⟩, -, rfl⟩ := Option.map_eq_some_iff.mp step
  cases y <;> exact .inl (begin_shown (I := I) _ _ _)

theorem fail_shown {c c' : Holding G K B S A E X σ} {x : X} {dest : Receiver K}
    (step : fail P I c x dest = some c') : OneMore c c' := by
  unfold fail at step
  split at step
  · cases step; exact .inl rfl
  · split at step
    · cases step; exact .inl (begin_shown (I := I) _ _ _)
    · cases step

theorem receive_shown {sides : K → Side} {c c' : Holding G K B S A E X σ} {a : A} {dest : Receiver K}
    (step : receive P I sides c a dest = some c') : OneMore c c' := by
  unfold receive at step
  split at step
  · cases step; exact .inl (begin_shown (I := I) _ _ _)
  · dsimp only at step
    split at step
    · split at step <;> cases step <;> exact .inl (begin_shown (I := I) _ _ _)
    · cases step
  · cases step; exact .inr ⟨_, rfl⟩

theorem cutTo_shown {c c' : Holding G K B S A E X σ} {dest : Receiver K}
    (step : cutTo I c dest = some c') : c'.shown = c.shown := by
  unfold cutTo at step
  split at step
  · cases step; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp step; rfl

theorem evaluated_shown {sides : K → Side} {c c' : Holding G K B S A E X σ} {d : Does S A E X}
    (step : evaluated P I sides c d = some c') : OneMore c c' := by
  cases d with
  | works s => cases step; exact .inl rfl
  | shows e s => cases step; exact .inr ⟨_, rfl⟩
  | answers a s =>
      have step : receive P I sides { c with waiting := I.put (.alternative (.asked s) c.dest) c.waiting }
        a c.dest = some c' := step
      have shown := receive_shown step
      exact shown
  | cuts s =>
      obtain ⟨c₁, cut, rfl⟩ := Option.map_eq_some_iff.mp step
      exact .inl (show c₁.shown = c.shown from cutTo_shown cut)
  | raises x => exact fail_shown step
  | ends => exact goBack_shown step

theorem onStacks_shown {sides : K → Side} {enter : List E → G → Side × Work G K B S A E X}
    {c c' : Holding G K B S A E X σ} (step : onStacks P I sides enter c = some c') : OneMore c c' := by
  unfold onStacks at step
  split at step
  · cases step; exact .inl (begin_shown (I := I) _ _ _)
  · exact evaluated_shown step
  · exact receive_shown step
  · exact goBack_shown step
  · cases step; exact .inr ⟨_, begin_shown (I := I) _ _ _⟩
  · obtain ⟨c₁, cut, rfl⟩ := Option.map_eq_some_iff.mp step
    exact .inl ((begin_shown (I := I) _ _ _).trans (cutTo_shown cut))
  · exact fail_shown step
  · cases step
  · cases step
  · cases step

/-! ## What a program reads -/

variable {Place Key Value C : Type*} {D : Place → Type*}

/-- **A program that says what it reads**, when a goal is begun, and when an evaluator makes a step. The store
that it reads is what the effects so far have made of it. -/
structure Program.Reads (P : Program G K B S A E X) (Key Value C : Type*) {Place : Type*}
    (D : Place → Type*) where
  store : List E → Key → Value
  asks : (p : Place) → ReadOnlyQuery.Program Key Value (D p)
  /-- The counter that tells of changes of a key, and the counters now. -/
  cls : Key → C
  counter : List E → C → ℕ
  /-- Where it is decided how a goal is begun, and the general and the native way, as the decision says. -/
  goalAt : G → Place
  ways : (g : G) → D (goalAt g) → Work G K B S A E X × Option (Work G K B S A E X)
  ways_right : ∀ past g, ways g (ReadOnlyQuery.run (store past) (asks (goalAt g))).answer =
    (P.general past g, P.native past g)
  /-- Where it is decided what an evaluator does next, and what, as the decision says. -/
  stepAt : S → Place
  next : (s : S) → D (stepAt s) → Does S A E X
  next_right : ∀ past s, next s (ReadOnlyQuery.run (store past) (asks (stepAt s))).answer = P.ask past s

namespace Program.Reads

variable (R : P.Reads Key Value C D)

/-- **The counters tell of every change that an effect makes**: none goes back, and if a key gets another value,
its counter moves. -/
structure Told : Prop where
  forward : ∀ past e k, R.counter past k ≤ R.counter (past ++ [e]) k
  moved : ∀ past e key, R.store (past ++ [e]) key ≠ R.store past key →
    R.counter past (R.cls key) < R.counter (past ++ [e]) (R.cls key)

variable {N : Type*}

variable (N σ) in
/-- What the decisions of the whole machine read. -/
def deciding : Deciding (N × Holding G K B S A E X σ) Key Value C D where
  store z := R.store (effects z.2.shown)
  asks := R.asks
  cls := R.cls
  counter z := R.counter (effects z.2.shown)

/-- The native way, if it is known and wanted, and otherwise the general one. -/
def chosen (use : Bool) (ways : Work G K B S A E X × Option (Work G K B S A E X)) :
    Side × Work G K B S A E X :=
  match use, ways.2 with
  | true, some w => (.fast, w)
  | _, _ => (.general, ways.1)

/-- **A step of the machine on stacks, with its decisions.** -/
def step (I : Stacks σ (Waiting G K B S A E X)) (sides : K → Side)
    (use : N → Holding G K B S A E X σ → Bool) (note : N → Holding G K B S A E X σ → N)
    (z : N × Holding G K B S A E X σ) : Option (Deciding.Step (N × Holding G K B S A E X σ) D) :=
  match z.2.todo with
  | .call g => some (.decides (R.goalAt g) fun d =>
      let begun := chosen (use z.1 z.2) (R.ways g d)
      some (note z.1 z.2, begin I { z.2 with waiting := I.goOn begun.1 z.2.waiting } begun.2 z.2.dest))
  | .asked s => some (.decides (R.stepAt s) fun d =>
      (evaluated P I sides z.2 (R.next s d)).map fun c => (note z.1 z.2, c))
  | _ => (onStacks P I sides (P.enter (use z.1 z.2)) z.2).map fun c => .goes (note z.1 z.2, c)

/-- What is seen of it. -/
def seen (z : N × Holding G K B S A E X σ) : List (Shown A E) × Option X := (z.2.shown, z.2.error)

variable [DecidableEq C] {sides : K → Side} {use : N → Holding G K B S A E X σ → Bool}
  {note : N → Holding G K B S A E X σ → N}

/-- If it decides everything anew, it is the machine on stacks. -/
theorem anew_eq : (R.deciding σ N).anew (R.step I sides use note) seen = P.stackMachine I sides use note := by
  have same : ∀ z, ((R.deciding σ N).anew (R.step I sides use note) seen).next z =
      (P.stackMachine I sides use note).next z := by
    rintro ⟨n, c⟩
    simp only [Deciding.anew, Program.stackMachine, step]
    cases todo : c.todo with
    | call g =>
        have right : R.ways g ((R.deciding σ N).fresh (n, c) (R.goalAt g)).decision =
          (P.general (effects c.shown) g, P.native (effects c.shown) g) := R.ways_right (effects c.shown) g
        simp only [Option.bind_some, onStacks, todo, Option.map_some, right]
        rfl
    | asked s =>
        have right : R.next s ((R.deciding σ N).fresh (n, c) (R.stepAt s)).decision =
          P.ask (effects c.shown) s := R.next_right (effects c.shown) s
        simp only [Option.bind_some, onStacks, todo, right]
    | _ =>
        cases onStacks P I sides (P.enter (use n c)) c with
        | none => rfl
        | some c' => rfl
  exact congrArg (Machine.mk · seen) (funext same)

omit [DecidableEq C] in
/-- The counters tell of the changes in every step. -/
theorem Told.step (told : R.Told) {z z' : N × Holding G K B S A E X σ}
    (next : (P.stackMachine I sides use note).next z = some z') : (R.deciding σ N).Told z z' := by
  obtain ⟨c', step, rfl⟩ := Option.map_eq_some_iff.mp next
  have more : effects c'.shown = effects z.2.shown ∨ ∃ e, effects c'.shown = effects z.2.shown ++ [e] := by
    rcases onStacks_shown step with same | ⟨x, one⟩
    · exact .inl (congrArg effects same)
    · rw [one, effects_append]
      cases x with
      | effect e => exact .inr ⟨e, rfl⟩
      | answer a => exact .inl (List.append_nil _)
  rcases more with same | ⟨e, one⟩
  · exact ⟨fun k => (congrFun (congrArg R.counter same) k).ge,
      fun key changed => absurd (congrFun (congrArg R.store same) key) changed⟩
  · refine ⟨fun k => ?_, fun key changed => ?_⟩
    · exact (told.forward _ e k).trans (congrFun (congrArg R.counter one) k).ge
    · have moved := told.moved _ e key fun same => changed ((congrFun (congrArg R.store one) key).trans same)
      exact moved.trans_le (congrFun (congrArg R.counter one) (R.cls key)).ge

/-- **The machine on two stacks that remembers its decisions does what the general evaluator alone does**, which
reads everything anew: the same effects, answers and error, and it runs for ever exactly if the other does.
Whoever does a goal, chosen anew at every step; at any depth; and although the run itself changes what has been
read. It may forget anything at any time. -/
theorem remembering_on_two_stacks [DecidableEq Place] (agrees : P.Agrees) (told : R.Told) (sides : K → Side)
    (use : N → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → Bool)
    (note : N → Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → N)
    {forget : N × Holding G K B S A E X (TwoStacks (Waiting G K B S A E X)) → Deciding.Memory C D →
      Deciding.Memory C D}
    (forgets : ∀ z memory p kept, forget z memory p = some kept → memory p = some kept) (n : N) (s : Side)
    (w : Work G K B S A E X) :
    SameToWhoeverWatches
      ((R.deciding _ N).remembering (R.step (twoStacks _) sides use note) seen forget)
      ((n, w.startOn (twoStacks _) ⟨s, [], []⟩), fun _ => none) (P.machine P.general) w.start := by
  refine SameToWhoeverWatches.trans ?_ (same_on_two_stacks agrees sides use note n s w)
  refine same_of_runs (f := Prod.fst) (fun _ => rfl) fun m => ?_
  have runs := (R.deciding _ N).remembering_from_nothing (R.step (twoStacks _) sides use note) seen
    (fun z z' next => Told.step R told (by rw [anew_eq] at next; exact next)) forgets m
    (n, w.startOn (twoStacks _) ⟨s, [], []⟩)
  rw [anew_eq] at runs
  exact runs

end Program.Reads

end Mettapedia.Machines.MixedExecution
