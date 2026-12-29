module

public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Behaviour
public import Mettapedia.GSLT.Dynamics.RuleChange.Histories

/-!
# What becomes of the log of the six-rule loop

The loop keeps a log, the name of each rule that has fired. While it runs, its rules are changed.

* `calm` takes the place of `core`. It can replay the whole log exactly if the loop was never reminded before the change
  (`calm_replays_iff`).
* `pause` is split into `record` and `doze`. Then every old log can be translated: write `record`, `doze` where `pause`
  was (`split_log`).
* What the removed rule has written into the state stays there. `calm` writes no reminder into the history, but it may
  find some that `nag` has left (`reminders_stay`). So whoever reads the history still has to know what a reminder is,
  long after the last rule that wrote one is gone.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop

open SixRuleLoop.Fact

/-- **`calm` can replay the log exactly if `nag` has not fired before the change.** -/
theorem calm_replays_iff {s m t : Multiset Fact} {v w : FreeMonoid Name}
    (before : loop.recorded.Reach (core ∪ world) (s, 1) (m, v))
    (after : loop.recorded.Reach (calm ∪ world) (m, v) (t, w)) :
    loop.recorded.Reach (calm ∪ world) (s, 1) (t, w) ↔ Name.nag ∉ v.toList := by
  refine (Book.replay_iff before after).trans ⟨fun all there => ?_, fun never r there => ?_⟩
  · exact absurd (all _ there) (by simp [calm, shared, world])
  · obtain ⟨w', same, all, -⟩ := Book.recorded_reach_iff.mp before
    obtain rfl : v = w' := by simpa using same
    have old := all r there
    cases r <;> simp [calm, shared, core, world] at old ⊢
    exact never there

/-- What is written for each rule when `pause` is split. -/
def inTwo : Name → FreeMonoid Name
  | .pause => .of .record * .of .doze
  | r => .of r

/-- **Every log of `core` can be translated into one of `split`.** -/
theorem split_log {x y : Multiset Fact × FreeMonoid Name} (run : loop.recorded.Reach (core ∪ world) x y) :
    loop.recorded.Reach (split ∪ world) (x.1, FreeMonoid.lift inTwo x.2) (y.1, FreeMonoid.lift inTwo y.2) := by
  refine Book.migrate inTwo ?_ ?_ run
  · intro r inCore r' there
    have among : r' ∈ (match r with | .pause => [Name.record, .doze] | r => [r]) := by cases r <;> exact there
    cases r <;> simp [core, world] at inCore among
    case pause => rcases among with rfl | rfl <;> simp [split]
    all_goals subst among; simp [split, core, world]
  · rintro r inCore _ _ ⟨takes, makes, rest, row, rfl, rfl⟩
    cases row with
    | pause n h =>
        refine ⟨{past (.rested :: h), turn .think} + rest, ⟨_, _, rest, .record n h, rfl, rfl⟩, _,
          ⟨_, _, past (.rested :: h) ::ₘ rest, .doze, by simp, rfl⟩, ?_⟩
        rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.singleton_add,
          Multiset.cons_swap]
        rfl
    | _ => exact ⟨_, ⟨_, _, rest, by constructor, rfl, rfl⟩, rfl⟩

/-- `calm` and the world write no reminder. -/
theorem calm_never_reminds : loop.Keeps (calm ∪ world) fun s => total reminders s = 0 := by
  refine Table.keeps_iff.mpr fun r inNew takes makes row rest => ?_
  cases row <;> simp [calm, shared, core, world, reminders] at inNew ⊢

/-- **But after the change there may be some**, although `calm` writes none and at the start there was none. The loop has
to know what a reminder is as long as it reads its history. -/
theorem reminders_stay : total reminders said = 0 ∧
    ¬ ∀ m, loop.Reach (core ∪ world) said m → loop.Never (calm ∪ world) (fun t => ¬ total reminders t = 0) m := by
  refine ⟨by simp [said, reminders], fun never => ?_⟩
  refine (Book.kept_whenever_iff calm_never_reminds).mp never _
    (.single ⟨.nag, by simp [core], _, _, 0, .nag 0 "all done" [], by simp [said], rfl⟩) ?_
  simp [reminders]

#print axioms calm_replays_iff
#print axioms split_log
#print axioms reminders_stay

end Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop
