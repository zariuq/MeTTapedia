module

public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Behaviour
public import Mettapedia.GSLT.Dynamics.RuleChange.OpenFacts

/-!
# The six-rule loop loses its tools while one of them runs

The loop is to do without tools. `act` goes, which calls a tool, and `note` goes, which writes down what came out. Then
`refuse` comes: if the model wants a tool, it is told that there is none (`toolless`).

**All at once** this goes wrong if a tool is running. It returns, and the result is an orphan: only `note` used it up
(`result_orphan`). The loop never gets the turn again. The facts that could lead there are a siphon now, and none of
them is there (`turn_never_comes`). In the end nothing can fire at all (`stuck_with_result`).

**With a hand-over** it goes well. First `act` goes and `refuse` comes, and `note` stays until the last result is written
down.

* There is little to check. `note` is a rule of the old loop, and only `refuse` is new. The loop gets the turn in the end
  (`comes_back_without_tools`), and it still doesn't rest without having said so (`never_silent_without_tools`).
* The hand-over ends (`handed_over`), after at most two firings (`at_most_two`): the tool returns, and the result is
  written down.
* From then on `note` has nothing to do, and can go: all is the same with it and without it (`note_can_go`).

So the rule that makes open facts goes first, and the one that uses them up goes last.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop

open SixRuleLoop.Fact

/-- Without tools: nothing calls one, and if the model wants one, it is told that there is none. -/
def toolless : Set Name := insert .refuse (core \ {.act, .note})

/-! ## All at once -/

/-- **The change at once.** -/
def toolsGo : Change (core ∪ world) (toolless ∪ world) := .keepAll _ _

theorem toolsGo_added : toolsGo.added = {.refuse} := by
  ext r; cases r <;> simp [toolsGo, Change.added, Change.keepAll, core, toolless, world]

theorem toolsGo_removed : toolsGo.removed = {.act, .note} := by
  ext r; cases r <;> simp [toolsGo, Change.removed, Change.keepAll, core, toolless, world]

/-- **The result of a tool is an orphan**: only `note` used it up. -/
theorem result_orphan (n : ℕ) (c o : String) : Table.Orphan Row toolsGo (result n c o) := by
  refine ⟨⟨.note, by simp [core], _, _, .note n c o [], by simp, by simp⟩, ?_⟩
  rintro r inNew ⟨takes, makes, row, taken, -⟩
  cases row <;> simp [toolless, core, world] at inNew taken

/-- The facts that can lead to the loop's turn without `note`. -/
def onTheWay : Set Fact := {f | match f with | turn _ | askModel _ _ | answer _ _ => True | _ => False}

/-- Nothing of them comes from elsewhere. -/
theorem onTheWay_siphon : Table.Siphon Row (toolless ∪ world) onTheWay := by
  rintro r inNew takes makes row ⟨g, made, inG⟩
  cases row <;> simp [toolless, core, world, onTheWay] at inNew made inG ⊢
  case returns => subst made; exact inG.elim

/-- The model wanted a tool, and the tool runs. -/
def running : Multiset Fact := {runTool 0 "search", past []}

/-- **If a tool is running when the change comes, the loop never gets the turn again.** -/
theorem turn_never_comes : loop.Never (toolless ∪ world) HasTurn running := by
  refine Book.never_of_keeps (Table.never_comes_iff.mpr onTheWay_siphon) ?_ ?_
  · intro g there inG
    simp [running] at there
    rcases there with rfl | rfl <;> exact inG
  · rintro t none ⟨m, there⟩
    exact none _ there trivial

/-- **And when the tool has returned, nothing can fire at all**: each rule waits for a fact that is not there. -/
theorem stuck_with_result : ∀ t, ¬ loop.Step (toolless ∪ world) {result 0 "search" "found", past []} t := by
  refine Table.deadlock (G := onTheWay ∪ {f | ∃ n c, f = runTool n c}) ?_ ?_
  · intro r inNew takes makes row
    cases row <;> simp [toolless, core, world, onTheWay] at inNew ⊢
  · intro g there inG
    simp [onTheWay] at there inG
    rcases there with rfl | rfl <;> simp at inG

/-! ## With a hand-over -/

/-- The new loop, with the model that answers. -/
def others : Set Name := toolless ∪ {.answers}

/-- What brings the last tool to its end: it returns, and `note` writes the result down. -/
def handing : Set Name := {.note, .returns}

/-- How much is still open: a tool that runs has to return, and a result has to be written down. -/
def toDo : Fact → ℕ
  | runTool _ _ => 2
  | result _ _ _ => 1
  | _ => 0

/-- **`note` and the tool are a hand-over.** Nothing else opens anything, now that `act` is gone. -/
theorem tools_handOver : Table.HandOver Row others handing toDo := by
  constructor <;> intro r among takes makes row <;>
    cases row <;> simp [others, handing, toolless, core, toDo] at among ⊢

/-- Who has the word is the only one that something can be open with. -/
theorem toDo_le (s : Multiset Fact) : total toDo s ≤ 2 * total word s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons f s ih =>
      have one : toDo f ≤ 2 * word f := by cases f <;> simp [toDo, word]
      simp only [total_cons]
      omega

/-- **The two fire at most twice**, whatever else fires in between. -/
theorem at_most_two [DecidablePred (· ∈ handing)] {s t : Multiset Fact} {v w : FreeMonoid Name} (orderly : Orderly s)
    (run : loop.recorded.Reach (others ∪ handing) (s, v) (t, v * w)) : w.toList.countP (· ∈ handing) ≤ 2 := by
  have bound := (tools_handOver.firings_le run).trans (toDo_le s)
  rwa [orderly.1] at bound

/-- While something is open, the others have to wait. -/
theorem others_wait {s : Multiset Fact} (orderly : Orderly s) (open_ : total toDo s ≠ 0) :
    ∀ t, ¬ loop.Step others s t := by
  rintro t ⟨r, among, takes, makes, rest, row, rfl, -⟩
  have words := orderly.1
  have few := toDo_le rest
  simp only [total_add] at words open_ few
  have quiet : total toDo takes = 0 ∧ 1 ≤ total word takes := by
    cases row <;> simp [others, toolless, core, toDo, word] at among ⊢
  omega

/-- While something is open, the tool can return or `note` can write. -/
theorem handing_goes_on : loop.GoesOn (others ∪ handing) Orderly (total toDo · = 0) := by
  intro s orderly open_
  obtain ⟨f, h, rest, heavy, rfl⟩ := split_orderly orderly
  have quiet : total toDo rest = 0 := by
    have words := orderly.1
    have few := toDo_le rest
    simp only [Multiset.insert_eq_cons, total_add, total_cons, total_singleton] at words
    omega
  cases f with
  | runTool n c =>
      refine ⟨_, .returns, by simp [handing], _, _, past h ::ₘ rest, .returns n c "", ?_, rfl⟩
      rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.singleton_add]
  | result n c o => exact ⟨_, .note, by simp [handing], _, _, rest, .note n c o h, rfl, rfl⟩
  | event _ | turn _ | number _ | past _ | askModel _ _ | answer _ _ => simp [toDo, quiet] at open_

/-- **The hand-over ends**, whenever the change comes. -/
theorem handed_over {s : Multiset Fact} (orderly : Orderly s) :
    loop.Eventually (others ∪ handing) (total toDo · = 0) s :=
  tools_handOver.ends_beside (fun r _ => keeps_orderly r trivial) handing_goes_on
    (fun s inside => .intro s fun t ⟨open_, step⟩ => (others_wait inside open_ t step).elim) orderly

/-- **Then `note` can go**: nothing is changed by that, now and later. -/
theorem note_can_go : loop.SameSteps others (others ∪ handing) (total toDo · = 0) := tools_handOver.can_go

/-! ## What had to be checked -/

/-- The first part of the change: `refuse` in the place of `act`. -/
def toolsStop : Change (core ∪ world) (others ∪ handing) := .keepAll _ _

theorem toolsStop_added : toolsStop.added = {.refuse} := by
  ext r; cases r <;> simp [toolsStop, Change.added, Change.keepAll, core, others, handing, toolless, world]

theorem toolsStop_removed : toolsStop.removed = {.act} := by
  ext r; cases r <;> simp [toolsStop, Change.removed, Change.keepAll, core, others, handing, toolless, world]

/-- **The loop gets the turn in the end**: `refuse` brings it nearer, and it can fire where `act` could. -/
theorem comes_back_without_tools {s : Multiset Fact} (orderly : Orderly s) :
    loop.Eventually (others ∪ handing) HasTurn s := by
  refine Book.eventually_after toolsStop core_lowers ?_ ((Book.goesOn_new_iff toolsStop core_goes_on).mpr ?_) orderly
  · rw [toolsStop_added]
    refine Table.lowers_iff.mpr fun r isNew takes makes row rest inside _ =>
      ⟨Table.keeps_iff.mp keeps_orderly r trivial _ _ row rest inside, ?_⟩
    cases row <;> simp [wait] at isNew ⊢
  · rw [toolsStop_added, toolsStop_removed]
    rintro s orderly - ⟨t, r, rfl, takes, makes, rest, row, rfl, -⟩ -
    cases row with
    | act n c =>
        obtain ⟨p, there, heavy⟩ := exists_of_total_pos (weight := histories) (orderly.2 ▸ Nat.one_pos)
        cases p <;> simp [histories] at heavy
        case past h =>
          have beside : past h ∈ rest := (Multiset.mem_add.mp there).resolve_left (by simp)
          obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem beside
          refine ⟨_, .refuse, rfl, _, _, rest, .refuse n c h, ?_, rfl⟩
          rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.singleton_add]

/-- **It still doesn't rest without having said so**: `refuse` keeps the invariant. -/
theorem never_silent_without_tools {start s : Multiset Fact} (honest : Honest start)
    (ran : loop.Reach (core ∪ world) start s) : loop.Never (others ∪ handing) SilentRest s := by
  refine Book.never_after_running toolsStop core_honest ?_ honest ran fun _ inside => inside.2
  rw [toolsStop_added]
  exact Table.keeps_iff.mpr fun r isNew _ _ row _ => honest_of_row row (by cases row <;> simp [word] at isNew ⊢)
    (by cases row <;> simp [histories] at isNew ⊢)

/-- **After the hand-over the loop works without `note`**, too. -/
theorem comes_back_after_hand_over {s : Multiset Fact} (orderly : Orderly s) (done : total toDo s = 0) :
    loop.Eventually others HasTurn s :=
  (Book.eventually_iff_of_sameSteps note_can_go HasTurn done).mpr (comes_back_without_tools orderly)

#print axioms turn_never_comes
#print axioms at_most_two
#print axioms handed_over
#print axioms note_can_go
#print axioms comes_back_without_tools
#print axioms never_silent_without_tools

end Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop
