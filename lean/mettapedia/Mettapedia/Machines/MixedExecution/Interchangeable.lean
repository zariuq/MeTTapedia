module

public import Mettapedia.Machines.MixedExecution.AnyChoice

/-!
# Work that is interchangeable, and work whose answers are known

`StandsFor` has a direction, since it counts steps. Often it is enough to know that two pieces of work
show the same, whichever of them is faster.

## What is proved

* `StandsFor.back`: if the one stands for the other with a number of steps as credit, then the other
  stands for the one, if nobody counts.
* `Interchangeable`: each stands for the other, if nobody counts. It may be used wherever the work occurs
  (`Interchangeable.andThen`, `Interchangeable.within`, `Interchangeable.either`), and nobody who watches a
  whole program can tell the two apart (`Interchangeable.sameToWhoeverWatches`).
* `Gives`: some work shows no effect, raises no error, comes to an end, and gives just these answers in
  this order, whatever others do in between. **Then it is worth its answers** (`Gives.interchangeable`,
  `Gives.andThen`, `Gives.flatMap`), and a whole program that does it shows them and nothing else
  (`Gives.shows_only`, `Gives.comes_to_end`).
* `StandsFor.leftover`: what is left of a goal that has nothing more to give does no harm.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.MixedExecution

open Mettapedia.Machines.CreditSimulation

attribute [local enat_to_nat_top] add_top

/-- Sums and comparisons of credits, which are numbers or `⊤`. -/
local macro "credits" : tactic => `(tactic| (enat_to_nat <;> omega))

variable {G K B S A E X : Type*}

/-! ## The other way round -/

section Back

variable {one other : Way G K B S A E X}

/-- Quiet steps may be made before, if nobody counts. -/
theorem Follows.quietly {R : ℕ∞ → List E → Work G K B S A E X → Work G K B S A E X → Prop}
    {past : List E} {d : Does (Work G K B S A E X) A E X} {w w' : Work G K B S A E X} {n : ℕ}
    (ran : Quietly (other past) n w w') (follows : Follows other R ⊤ past d w') :
    Follows other R ⊤ past d w := by
  cases follows with
  | works ran' related paid => exact .works (ran.trans ran') related (by credits)
  | shows ran' next related paid => exact .shows (ran.trans ran') next related (by credits)
  | answers ran' next related paid => exact .answers (ran.trans ran') next related (by credits)
  | cuts ran' next related paid => exact .cuts (ran.trans ran') next related (by credits)
  | raises ran' next => exact .raises (ran.trans ran') next
  | ends ran' next => exact .ends (ran.trans ran') next

/-- Some work, and what it comes to after some quiet steps, for which the other one stands. -/
def Ahead (one other : Way G K B S A E X) (k : ℕ∞) (past : List E) (w v : Work G K B S A E X) : Prop :=
  k = ⊤ ∧ ∃ (n : ℕ) (w' : Work G K B S A E X) (j : ℕ), Quietly (other past) n w w' ∧
    StandsFor one other j past v w'

theorem numeral_of_le {j : ℕ∞} {k n : ℕ} (le : j ≤ k + n) : ∃ i : ℕ, j = i := by
  obtain ⟨i, same, -⟩ := ENat.le_natCast_iff.mp (show j ≤ ((k + n : ℕ) : ℕ∞) from (by credits))
  exact ⟨i, same⟩

theorem ahead_kept : Kept other one (Ahead one other) := by
  have now : ∀ (j : ℕ) {past : List E} {w v : Work G K B S A E X}, StandsFor one other j past v w →
      Follows one (Ahead one other) ⊤ past (other past w) v := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
        intro past w v stands
        have follows := stands.kept
        generalize next : one past v = d at follows
        cases follows with
        | @works n j' v' _ w' ran related paid =>
            cases ran with
            | stay _ =>
                obtain ⟨i, rfl⟩ := numeral_of_le (n := 0) (show j' ≤ j + (0 : ℕ) from (by credits))
                exact .quietly (.step next (.stay _)) (ih i (by
                  have := paid
                  exact_mod_cast (by credits : (i : ℕ∞) + 1 ≤ j)) related)
            | @step n _ w₁ _ first rest =>
                obtain ⟨i, rfl⟩ := numeral_of_le (n := n + 1) (show j' ≤ j + (n + 1 : ℕ) from (by credits))
                rw [first]
                exact .works (k' := ⊤) (.step next (.stay _)) ⟨rfl, n, w', i, rest, related⟩ (by credits)
        | @shows n j' e v' _ w₁ w' ran visible related paid =>
            obtain ⟨i, rfl⟩ := numeral_of_le paid
            cases ran with
            | stay _ =>
                rw [visible]
                exact .shows (k' := ⊤) (.stay _) next ⟨rfl, 0, w', i, .stay _, related⟩ (by credits)
            | @step n _ w₂ _ first rest =>
                rw [first]
                refine .works (k' := ⊤) (.stay _) ⟨rfl, n, w₁, i, rest, .of_step ?_⟩ (by credits)
                rw [next]
                exact .shows (.stay _) visible related (by credits)
        | @answers n j' a v' _ w₁ w' ran visible related paid =>
            obtain ⟨i, rfl⟩ := numeral_of_le paid
            cases ran with
            | stay _ =>
                rw [visible]
                exact .answers (k' := ⊤) (.stay _) next
                  (fun later h => ⟨rfl, 0, w', i, .stay _, related later h⟩) (by credits)
            | @step n _ w₂ _ first rest =>
                rw [first]
                refine .works (k' := ⊤) (.stay _) ⟨rfl, n, w₁, i, rest, .of_step ?_⟩ (by credits)
                rw [next]
                exact .answers (.stay _) visible related (by credits)
        | @cuts n j' v' _ w₁ w' ran visible related paid =>
            obtain ⟨i, rfl⟩ := numeral_of_le paid
            cases ran with
            | stay _ =>
                rw [visible]
                exact .cuts (k' := ⊤) (.stay _) next ⟨rfl, 0, w', i, .stay _, related⟩ (by credits)
            | @step n _ w₂ _ first rest =>
                rw [first]
                refine .works (k' := ⊤) (.stay _) ⟨rfl, n, w₁, i, rest, .of_step ?_⟩ (by credits)
                rw [next]
                exact .cuts (.stay _) visible related (by credits)
        | @raises n x _ w₁ ran visible =>
            cases ran with
            | stay _ =>
                rw [visible]
                exact .raises (.stay _) next
            | @step n _ w₂ _ first rest =>
                rw [first]
                refine .works (k' := ⊤) (.stay _) ⟨rfl, n, w₁, 0, rest, .of_step ?_⟩ (by credits)
                rw [next]
                exact .raises (.stay _) visible
        | @ends n _ w₁ ran visible =>
            cases ran with
            | stay _ =>
                rw [visible]
                exact .ends (.stay _) next
            | @step n _ w₂ _ first rest =>
                rw [first]
                refine .works (k' := ⊤) (.stay _) ⟨rfl, n, w₁, 0, rest, .of_step ?_⟩ (by credits)
                rw [next]
                exact .ends (.stay _) visible
  rintro k past w v ⟨rfl, n, w', j, ran, stands⟩
  cases ran with
  | stay _ => exact now j stands
  | @step n _ w₁ _ first rest =>
      rw [first]
      exact .works (k' := ⊤) (.stay _) ⟨rfl, n, w', j, rest, stands⟩ (by credits)

/-- **If the one stands for the other, the other stands for the one**, if nobody counts. -/
theorem StandsFor.back {k : ℕ} {past : List E} {v w : Work G K B S A E X}
    (stands : StandsFor one other k past v w) : StandsFor other one ⊤ past w v :=
  ⟨_, ahead_kept, rfl, 0, w, k, .stay w, stands⟩

end Back

/-! ## Interchangeable work -/

/-- **Each of the two stands for the other**, if nobody counts. -/
def Interchangeable (step : Way G K B S A E X) (past : List E) (v w : Work G K B S A E X) : Prop :=
  StandsFor step step ⊤ past v w ∧ StandsFor step step ⊤ past w v

namespace Interchangeable

section General

variable {step : Way G K B S A E X} {past : List E} {u v w : Work G K B S A E X}

variable (step) (past) (w) in
theorem refl : Interchangeable step past w w :=
  ⟨(StandsFor.refl step past w).mono le_top, (StandsFor.refl step past w).mono le_top⟩

theorem symm (same : Interchangeable step past v w) : Interchangeable step past w v := ⟨same.2, same.1⟩

theorem trans (first : Interchangeable step past u v) (second : Interchangeable step past v w) :
    Interchangeable step past u w :=
  ⟨(first.1.trans second.1).mono le_top, (second.2.trans first.2).mono le_top⟩

theorem of_standsFor {k : ℕ} (stands : StandsFor step step k past v w) :
    Interchangeable step past v w :=
  ⟨stands.mono le_top, stands.back⟩

/-- Some work, and what it comes to by steps that nobody sees. -/
theorem of_quietly {n : ℕ} (ran : Quietly (step past) n v w) : Interchangeable step past v w := by
  refine of_standsFor (k := n) ?_
  have stands := (StandsFor.refl step past w).after ran
  rwa [zero_add] at stands

end General

variable {P : Program G K B S A E X} {enter : List E → G → Work G K B S A E X} {past : List E}
  {v w v' w' : Work G K B S A E X}

theorem andThen (same : Interchangeable (P.does enter) past v w) (k : K) :
    Interchangeable (P.does enter) past (.andThen v k) (.andThen w k) :=
  ⟨same.1.andThen k, same.2.andThen k⟩

theorem within (same : Interchangeable (P.does enter) past v w) (b : B) :
    Interchangeable (P.does enter) past (.within v b) (.within w b) :=
  ⟨same.1.within b, same.2.within b⟩

theorem either (same : Interchangeable (P.does enter) past v w)
    (waiting : ∀ later, past <+: later → Interchangeable (P.does enter) later v' w') :
    Interchangeable (P.does enter) past (.either v v') (.either w w') :=
  ⟨(same.1.either fun later h => (waiting later h).1).mono le_top,
    (same.2.either fun later h => (waiting later h).2).mono le_top⟩

/-- **Nobody who watches a whole program can tell the two apart.** -/
theorem sameToWhoeverWatches {shown : List (Shown A E)}
    (same : Interchangeable (P.does enter) (effects shown) v w) (error : Option X) :
    SameToWhoeverWatches (P.machine enter) ⟨shown, v, error⟩ (P.machine enter) ⟨shown, w, error⟩ where
  shown _ := ⟨same.1.shows, same.2.shows⟩
  ended _ := ⟨same.1.comes_to, same.2.comes_to⟩
  forEver := by
    rw [runsForEver_iff, runsForEver_iff]
    exact not_congr ⟨same.1.comes_to, same.2.comes_to⟩

end Interchangeable

/-! ## Work whose answers are known -/

/-- **Some work gives just these answers**, in this order: it shows no effect and raises no error, it comes
to an end, and what others do between two answers does not matter. -/
inductive Gives (step : Way G K B S A E X) : List E → Work G K B S A E X → List A → Prop
  | ends {past : List E} {n : ℕ} {w w' : Work G K B S A E X} :
      Quietly (step past) n w w' → step past w' = .ends → Gives step past w []
  | answers {past : List E} {n : ℕ} {a : A} {as : List A} {w w' left : Work G K B S A E X} :
      Quietly (step past) n w w' → step past w' = .answers a left →
        (∀ later, past <+: later → Gives step later left as) → Gives step past w (a :: as)

/-- The answers `as`, and after each of them its own work. -/
def eachOf (f : A → Work G K B S A E X) : List A → Work G K B S A E X
  | [] => .ends
  | a :: as => .either (f a) (eachOf f as)

section Known

variable {P : Program G K B S A E X} {enter : List E → G → Work G K B S A E X} {past : List E}

/-- An alternative that has ended is passed. -/
theorem ended_first (past : List E) (v : Work G K B S A E X) :
    Interchangeable (P.does enter) past (.either .ends v) v :=
  .of_quietly (.step rfl (.stay _))

/-- **Some work is worth its answers.** -/
theorem Gives.interchangeable {w : Work G K B S A E X} {as : List A}
    (gives : Gives (P.does enter) past w as) :
    Interchangeable (P.does enter) past w (eachOf .answer as) := by
  induction gives with
  | @ends past n w w' ran stopped =>
      refine (Interchangeable.of_quietly ran).trans ⟨.of_step ?_, .of_step ?_⟩
      · rw [stopped]
        exact .ends (.stay _) rfl
      · exact .ends (.stay _) stopped
  | @answers past n a as w w' left ran next _ ih =>
      refine (Interchangeable.of_quietly ran).trans ⟨.of_step ?_, .of_step ?_⟩
      · rw [next]
        exact .answers (k' := ⊤) (.stay _) rfl
          (fun later h => ((ih later h).trans (ended_first later _).symm).1) le_top
      · exact .answers (k' := ⊤) (.stay _) next
          (fun later h => ((ih later h).trans (ended_first later _).symm).2) le_top

theorem eachOf_andThen (as : List A) (k : K) (past : List E) :
    Interchangeable (P.does enter) past (.andThen (eachOf .answer as) k) (eachOf (P.after k) as) := by
  induction as generalizing past with
  | nil =>
      refine ⟨.of_step ?_, .of_step ?_⟩
      · exact .ends (.stay _) rfl
      · exact .ends (.stay _) rfl
  | cons a as ih =>
      refine (Interchangeable.of_quietly (.step rfl (.stay _))).trans
        ((Interchangeable.refl _ past _).either fun later _ => ?_)
      exact ((ended_first later _).andThen k).trans (ih later)

/-- **Then the goals that come after it are done once for each answer**, and nothing else happens. -/
theorem Gives.andThen {w : Work G K B S A E X} {as : List A} (gives : Gives (P.does enter) past w as)
    (k : K) : Interchangeable (P.does enter) past (.andThen w k) (eachOf (P.after k) as) :=
  (gives.interchangeable.andThen k).trans (eachOf_andThen as k past)

/-- A whole program that only gives answers shows nothing else. -/
theorem Gives.shows_only {shown : List (Shown A E)} {w : Work G K B S A E X} {as : List A}
    (gives : Gives (P.does enter) (effects shown) w as) {error : Option X} {n : ℕ}
    {c : Stand G K B S A E X}
    (ran : (P.machine enter).run n ⟨shown, w, error⟩ = some c) :
    c.error = error ∧ ∃ as₁, as₁ <+: as ∧ c.shown = shown ++ as₁.map .answer := by
  have kept : ∀ (n : ℕ) (c c' : Stand G K B S A E X) (as : List A),
      Gives (P.does enter) (effects c.shown) c.todo as → (P.machine enter).run n c = some c' →
        c'.error = c.error ∧ ∃ as₁, as₁ <+: as ∧ c'.shown = c.shown ++ as₁.map .answer := by
    intro n
    induction n with
    | zero =>
        intro c c' as _ ran
        obtain rfl := Option.some.inj ran
        exact ⟨rfl, [], List.nil_prefix, by simp⟩
    | succ n ih =>
        intro c c' as gives ran
        obtain ⟨c₁, next, rest⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨shown, w, error⟩ := c
        dsimp only at gives
        cases gives with
        | ends ran' stopped =>
            cases ran' with
            | stay _ => simp [Program.machine, machineOf, stopped, Stand.after] at next
            | @step _ _ w₁ _ first others =>
                simp only [Program.machine, machineOf, first, Stand.after, Option.some.injEq] at next
                subst next
                exact ih ⟨shown, w₁, error⟩ c' [] (.ends others stopped) rest
        | @answers _ m a as _ w' left ran' visible later =>
            cases ran' with
            | stay _ =>
                simp only [Program.machine, machineOf, visible, Stand.after, Option.some.injEq] at next
                subst next
                obtain ⟨same, as₁, first, grown⟩ := ih _ c' as
                  (later _ (by simp only [effects_append]; exact List.prefix_append ..)) rest
                refine ⟨same, a :: as₁, List.cons_prefix_cons.mpr ⟨rfl, first⟩, ?_⟩
                rw [grown]
                simp
            | @step _ _ w₁ _ first others =>
                simp only [Program.machine, machineOf, first, Stand.after, Option.some.injEq] at next
                subst next
                exact ih ⟨shown, w₁, error⟩ c' (a :: as) (.answers others visible later) rest
  exact kept n ⟨shown, w, error⟩ c as gives ran

/-- And it comes to an end, having shown all of them. -/
theorem Gives.comes_to_end {past : List E} {w : Work G K B S A E X} {as : List A}
    (gives : Gives (P.does enter) past w as) : ∀ {shown : List (Shown A E)}, effects shown = past →
      ∀ error : Option X, (P.machine enter).Ends ⟨shown, w, error⟩
        (· = (shown ++ as.map .answer, error)) := by
  induction gives with
  | ends ran stopped =>
      rintro shown rfl error
      refine ⟨_, _, ran.run error, congrArg (Stand.after shown error) stopped, ?_⟩
      simp [Program.machine, machineOf]
  | @answers past n a as w w' left ran next _ ih =>
      rintro shown rfl error
      have same : effects (shown ++ [Shown.answer (E := E) a]) = effects shown := by
        simp [effects_append, effects]
      obtain ⟨m, c, ran', stopped, seen⟩ := ih _ List.prefix_rfl same error
      have one : (P.machine enter).next ⟨shown, w', error⟩ = some ⟨shown ++ [.answer a], left, error⟩ :=
        congrArg (Stand.after shown error) next
      refine ⟨n + 1 + m, c, Machine.run_trans (Machine.run_trans (ran.run error)
        ((Machine.run_one ..).trans one)) ran', stopped, ?_⟩
      rw [seen]
      simp

/-- **One after the other**: if some work gives answers, and the goals that come after give theirs for each of
them, all together give these, in order. -/
theorem Gives.flatMap {past : List E} {w : Work G K B S A E X} {as : List A}
    (gives : Gives (P.does enter) past w as) {k : K} {f : A → List A}
    (each : ∀ a ∈ as, ∀ later, Gives (P.does enter) later (P.after k a) (f a)) :
    Gives (P.does enter) past (.andThen w k) (as.flatMap f) := by
  induction gives with
  | ends ran stopped =>
      exact .ends (ran.andThen k) (by simp only [Program.does, stopped, Program.thenGoals])
  | @answers past n a as w w' left ran next _ ih =>
      have others := fun later h => ih later h fun b member => each b (List.mem_cons_of_mem _ member)
      have first : ∀ {past' : List E} {u : Work G K B S A E X} {bs : List A},
          Gives (P.does enter) past' u bs → past <+: past' →
            Gives (P.does enter) past' (.either u (.andThen left k)) (bs ++ as.flatMap f) := by
        intro past' u bs gives' after
        induction gives' with
        | ends ran' stopped' =>
            have on := others _ after
            rw [List.nil_append]
            generalize as.flatMap f = rest at on ⊢
            cases on with
            | ends ran'' stopped'' =>
                exact .ends (((ran'.either _).last (by simp only [Program.does, stopped', orElse])).trans
                  ran'') stopped''
            | answers ran'' next'' later'' =>
                exact .answers (((ran'.either _).last (by
                  simp only [Program.does, stopped', orElse])).trans ran'') next'' later''
        | answers ran' next' _ ih' =>
            exact .answers (ran'.either _) (by simp only [Program.does, next', orElse])
              fun later h => ih' later h (after.trans h)
      have here := first (each a (List.mem_cons_self ..) past) List.prefix_rfl
      have step : P.does enter past (.andThen w' k) = .works (.either (P.after k a) (.andThen left k)) := by
        simp only [Program.does, next, Program.thenGoals]
      rw [List.flatMap_cons]
      generalize f a ++ as.flatMap f = all at here
      cases here with
      | ends ran' stopped' => exact .ends (((ran.andThen k).last step).trans ran') stopped'
      | answers ran' next' later' =>
          exact .answers (((ran.andThen k).last step).trans ran') next' later'

/-! ### What is left over -/

/-- **What is left over does no harm**: if an alternative that waits has nothing more to give, some work
stands for the same work with this alternative after it. -/
theorem StandsFor.leftover {v : Work G K B S A E X} (nothing : ∀ past, P.does enter past v = .ends)
    (past : List E) (w : Work G K B S A E X) :
    StandsFor (P.does enter) (P.does enter) 0 past w (.either w v) := by
  refine ⟨fun _ _ a b => b = .either a v ∨ a = b, ?_, .inl rfl⟩
  rintro k past a _ (rfl | rfl)
  · have second : P.does enter past (.either a v) = orElse v (P.does enter past a) := rfl
    cases next : P.does enter past a with
    | works a' =>
        exact .works (k' := k) (.step (second.trans (by rw [next]; rfl)) (.stay _)) (.inl rfl)
          (by credits)
    | shows e a' =>
        exact .shows (k' := k) (.stay _) (second.trans (by rw [next]; rfl)) (.inl rfl) (by credits)
    | answers x a' =>
        exact .answers (k' := k) (.stay _) (second.trans (by rw [next]; rfl)) (fun _ _ => .inl rfl)
          (by credits)
    | cuts a' =>
        exact .cuts (k' := k) (.stay _) (second.trans (by rw [next]; rfl)) (.inr rfl) (by credits)
    | raises x => exact .raises (.stay _) (second.trans (by rw [next]; rfl))
    | ends => exact .ends (.step (second.trans (by rw [next]; rfl)) (.stay _)) (nothing past)
  · cases next : P.does enter past a with
    | works a' => exact .works (k' := k) (.step next (.stay _)) (.inr rfl) (by credits)
    | shows e a' => exact .shows (k' := k) (.stay _) next (.inr rfl) (by credits)
    | answers x a' => exact .answers (k' := k) (.stay _) next (fun _ _ => .inr rfl) (by credits)
    | cuts a' => exact .cuts (k' := k) (.stay _) next (.inr rfl) (by credits)
    | raises x => exact .raises (.stay _) next
    | ends => exact .ends (.stay _) next

end Known

end Mettapedia.Machines.MixedExecution
