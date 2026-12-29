module

public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Rules

/-!
# The six-rule loop: what is asked again after a change, and what comes out

| statement | `core` | `lazy` | `shared` | `calm` |
|---|---|---|---|---|
| the loop never rests without having said so in the history | holds | fails, `doze` breaks the invariant | holds, nothing to check | holds, `hush` keeps the invariant |
| in the end the loop has the turn again | holds | holds, `doze` can't fire before | fails, stuck at an answer that `nag` took | holds, `hush` lowers the measure and fires where `nag` did |
| after an answer that only says something, the loop can think on without a new message | holds | holds, growth | fails | fails, the run used `nag` |

In each case only the rule that is new, or the place where the old one is missing, is looked at.

Four more changes show the other cases:

* `pause` is split in two, `record` writes "rested" and gives the turn to think, and `doze` makes it the turn to rest. The
  loop can rest as before, in two steps instead of one (`split_can_rest`). But `ask` can come in between, and then it does
  not (`split_may_not_rest`).
* `merge` makes one turn of two. In an orderly state there is only one, so nothing changes there, and every modal
  statement is kept (`merge_keeps_all`).
* `forget` drops the latest entry of the history. It leaves the measure as it is, but it comes to an end by itself. So
  the loop still gets the turn in the end (`forgetful_comes_back`).
* Changes while the loop runs. Whatever rules come and go, the state stays orderly (`orderly_whatever_changes`); and
  whenever `calm` takes the place of `core`, the loop gets the turn in the end (`comes_back_whenever`).
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop

open Mettapedia.GSLT.IndexedOperational
open SixRuleLoop.Fact

/-! ## The change from `core` to `calm` -/

/-- **The change**, with the world around it: what both have stays. -/
def calmDown : Change (core ∪ world) (calm ∪ world) := .keepAll _ _

theorem calmDown_added : calmDown.added = {.hush} := by
  ext r; cases r <;> simp [calmDown, Change.added, Change.keepAll, core, calm, shared, world]

theorem calmDown_removed : calmDown.removed = {.nag} := by
  ext r; cases r <;> simp [calmDown, Change.removed, Change.keepAll, core, calm, shared, world]

/-- **It is `nag` going and `hush` coming, one after the other.** -/
theorem calmDown_eq : calmDown = (Change.keepAll (core ∪ world) (shared ∪ world)).andThen (.keepAll _ (calm ∪ world)) := by
  apply Change.ext
  ext r; cases r <;> simp [calmDown, Change.andThen, Change.keepAll, core, calm, shared, world]

/-! ## One of them has the word -/

/-- The facts that say who has the word. -/
def word : Fact → ℕ
  | turn _ | askModel _ _ | answer _ _ | runTool _ _ | result _ _ _ => 1
  | _ => 0

/-- The history. -/
def histories : Fact → ℕ
  | past _ => 1
  | _ => 0

/-- Exactly one has the word, and there is one history. -/
def Orderly (s : Multiset Fact) : Prop := total word s = 1 ∧ total histories s = 1

/-- **Each rule keeps the state orderly**, old or new. -/
theorem keeps_orderly : loop.Keeps Set.univ Orderly := by
  refine Table.keeps_iff.mpr fun r _ takes makes row rest => ?_
  cases row <;> simp [Orderly, word, histories]
  case merge => omega

/-! ## "Never": the loop does not rest without having said so -/

/-- The loop rests, and the latest entry of the history does not say so. -/
def SilentRest (s : Multiset Fact) : Prop := turn .rest ∈ s ∧ ∃ h, past h ∈ s ∧ h.head? ≠ some .rested

/-- The invariant: an orderly state, and no silent rest. -/
def Honest (s : Multiset Fact) : Prop := Orderly s ∧ ¬ SilentRest s

theorem not_mem_of_total_zero {weight : Fact → ℕ} {f : Fact} {s : Multiset Fact} (none : total weight s = 0)
    (heavy : weight f ≠ 0) : f ∉ s := fun inS => heavy (Nat.le_zero.mp (none ▸ weight_le_total inS))

/-- A row that takes who has the word keeps it, when it does not make the turn to rest, or takes the history and says so
in the new one. -/
theorem honest_of_row {r : Name} {takes makes rest : Multiset Fact} (row : Row r takes makes)
    (one : 1 ≤ total word takes)
    (written : turn .rest ∈ makes → total histories takes = 1 ∧ ∀ h, past h ∈ makes → h.head? = some .rested)
    (before : Honest (takes + rest)) : Honest (makes + rest) := by
  refine ⟨Table.keeps_iff.mp keeps_orderly r trivial _ _ row rest before.1, fun ⟨rests, h, inS, silent⟩ => ?_⟩
  obtain ⟨⟨words, books⟩, -⟩ := before
  simp only [total_add] at words books
  have noWord : total word rest = 0 := by omega
  have made := (Multiset.mem_add.mp rests).resolve_right (not_mem_of_total_zero noWord (by simp [word]))
  obtain ⟨book, all⟩ := written made
  have noBook : total histories rest = 0 := by omega
  exact silent (all h ((Multiset.mem_add.mp inS).resolve_right (not_mem_of_total_zero noBook (by simp [histories]))))

/-- **`core` keeps it.** -/
theorem core_honest : loop.Keeps (core ∪ world) Honest :=
  Table.keeps_iff.mpr fun r inCore _ _ row _ => honest_of_row row
    (by cases row <;> simp [core, world, word] at inCore ⊢) (by cases row <;> simp [core, world, histories] at inCore ⊢)

/-- **`hush` keeps it.** This is all there is to check for the change to `calm`. -/
theorem hush_honest : loop.Keeps {.hush} Honest :=
  Table.keeps_iff.mpr fun r isHush _ _ row _ => honest_of_row row (by cases row <;> simp [word] at isHush ⊢)
    (by cases row <;> simp [histories] at isHush ⊢)

/-- **After the change to `calm`, whenever it comes**, the loop never rests without having said so. -/
theorem calm_never_silent {start s : Multiset Fact} (honest : Honest start) (ran : loop.Reach (core ∪ world) start s) :
    loop.Never (calm ∪ world) SilentRest s :=
  Book.never_after_running calmDown core_honest (calmDown_added ▸ hush_honest) honest ran fun _ inside => inside.2

/-- Without `nag` there is nothing to check. -/
theorem shared_never_silent {s : Multiset Fact} (honest : Honest s) : loop.Never (shared ∪ world) SilentRest s :=
  Book.never_anti (Set.union_subset_union_left _ Set.sdiff_subset)
    (Book.never_of_keeps core_honest honest fun _ inside => inside.2)

/-- The loop has the turn to think, and nothing has happened yet. -/
def fresh : Multiset Fact := {turn .think, number 0, past []}

theorem fresh_honest : Honest fresh := by simp [Honest, Orderly, SilentRest, fresh, word, histories]

/-- **`doze` breaks it**: the lazy loop rests, and the history does not say so. -/
theorem lazy_rests_silently : ¬ loop.Never (lazy ∪ world) SilentRest fresh := fun never =>
  never {turn .rest, number 0, past []}
    (.single ⟨.doze, by simp [lazy], _, _, {number 0, past []}, .doze, rfl, rfl⟩) (by simp [SilentRest])

/-! ## "In the end": the loop gets the turn again -/

/-- The loop has the turn. -/
def HasTurn (s : Multiset Fact) : Prop := ∃ m, turn m ∈ s

/-- How many steps it takes, at most, until the loop has the turn. -/
def wait : Fact → ℕ
  | result _ _ _ => 1
  | runTool _ _ => 2
  | answer _ _ => 3
  | askModel _ _ => 4
  | _ => 0

/-- Each rule of `core`, and each move of the world, brings the loop's turn nearer. -/
theorem core_lowers : loop.Lowers (core ∪ world) Orderly HasTurn (total wait) := by
  refine Table.lowers_iff.mpr fun r inCore takes makes row rest inside missing =>
    ⟨Table.keeps_iff.mp keeps_orderly r trivial _ _ row rest inside, ?_⟩
  cases row <;> simp [core, world, HasTurn, wait] at inCore missing ⊢

/-- An orderly state: who has the word, the history, and other facts. -/
theorem split_orderly {s : Multiset Fact} (orderly : Orderly s) :
    ∃ f h rest, 0 < word f ∧ s = {f, past h} + rest := by
  obtain ⟨f, inS, heavy⟩ := exists_of_total_pos (weight := word) (s := s) (orderly.1 ▸ Nat.one_pos)
  obtain ⟨p, inS', heavy'⟩ := exists_of_total_pos (weight := histories) (s := s) (orderly.2 ▸ Nat.one_pos)
  cases p <;> simp [histories] at heavy'
  case past h =>
    obtain ⟨others, rfl⟩ := Multiset.exists_cons_of_mem inS
    have inOthers : past h ∈ others := (Multiset.mem_cons.mp inS').resolve_left fun same => by
      simp [← same, word] at heavy
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem inOthers
    exact ⟨f, h, rest, heavy, by simp⟩

/-- Until the loop has the turn, `core` or the world can go on. -/
theorem core_goes_on : loop.GoesOn (core ∪ world) Orderly HasTurn := by
  intro s orderly missing
  obtain ⟨f, h, rest, heavy, rfl⟩ := split_orderly orderly
  have step : ∀ {r takes makes others}, r ∈ core ∪ world → Row r takes makes → {f, past h} + rest = takes + others →
      ∃ t, loop.Step (core ∪ world) ({f, past h} + rest) t := fun inCore row same =>
    ⟨_, _, inCore, _, _, _, row, same, rfl⟩
  have alone : {f, past h} + rest = {f} + (past h ::ₘ rest) := by
    rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add, Multiset.singleton_add]
  cases f with
  | turn m => exact (missing ⟨m, by simp⟩).elim
  | askModel n h' => exact step (by simp [world]) (.answers n h' .rests) alone
  | runTool n c => exact step (by simp [world]) (.returns n c "") alone
  | result n c o => exact step (by simp [core]) (.note n c o h) rfl
  | answer n reply =>
      cases reply with
      | wants c => exact step (by simp [core]) (.act n c) alone
      | tells t => exact step (by simp [core]) (.nag n t h) rfl
      | rests => exact step (by simp [core]) (.pause n h) rfl
  | event _ | number _ | past _ => simp [word] at heavy

/-- **With `core` the loop gets the turn again**, whatever the model and the tools say. -/
theorem core_comes_back {s : Multiset Fact} (orderly : Orderly s) : loop.Eventually (core ∪ world) HasTurn s :=
  Book.eventually_of_lowers core_lowers core_goes_on orderly

/-- The model has only said something. -/
def said : Multiset Fact := {answer 0 (.tells "all done"), past []}

/-- **Without `nag` it may not**: when the model only says something, no rule can fire. `nag` was the only one there. -/
theorem shared_stuck : Orderly said ∧ ¬ loop.Eventually (shared ∪ world) HasTurn said := by
  refine ⟨by simp [Orderly, said, word, histories],
    Book.not_eventually_of_trap (· = said) (by rintro _ rfl; simp [HasTurn, said]) ?_ rfl⟩
  rintro _ rfl
  refine .inl ?_
  rintro t ⟨r, inShared, takes, makes, rest, row, same, -⟩
  have inside : ∀ f ∈ takes, f ∈ said := fun f inTakes => same ▸ Multiset.mem_add.mpr (.inl inTakes)
  cases row <;> simp [shared, core, world, said] at inShared inside

/-- `hush` brings the turn nearer. The other rules of `calm` are not looked at. -/
theorem calm_lowers : loop.Lowers (calm ∪ world) Orderly HasTurn (total wait) := by
  refine (Book.lowers_new_iff calmDown core_lowers).mpr ?_
  rw [calmDown_added]
  refine Table.lowers_iff.mpr fun r isHush takes makes row rest inside _ =>
    ⟨Table.keeps_iff.mp keeps_orderly r trivial _ _ row rest inside, ?_⟩
  cases row <;> simp [wait] at isHush ⊢

/-- `hush` can fire where `nag` did. The other states are not looked at. -/
theorem calm_goes_on : loop.GoesOn (calm ∪ world) Orderly HasTurn := by
  refine (Book.goesOn_new_iff calmDown core_goes_on).mpr ?_
  rw [calmDown_added, calmDown_removed]
  rintro s - - ⟨t, r, rfl, takes, makes, rest, row, rfl, -⟩ -
  cases row with
  | nag n t h => exact ⟨_, .hush, rfl, _, _, rest, .hush n t h, rfl, rfl⟩

/-- **With `hush` in its place it does.** -/
theorem calm_comes_back {s : Multiset Fact} (orderly : Orderly s) : loop.Eventually (calm ∪ world) HasTurn s :=
  Book.eventually_of_lowers calm_lowers calm_goes_on orderly

/-- **With `doze` it does as well.** Nothing is removed, and `doze` can fire only when the loop has the turn. -/
theorem lazy_comes_back {s : Multiset Fact} (orderly : Orderly s) : loop.Eventually (lazy ∪ world) HasTurn s := by
  have more : core ∪ world ⊆ lazy ∪ world := Set.union_subset_union_left _ (Set.subset_insert _ _)
  refine Book.eventually_after ⟨core ∪ world, subset_rfl, more⟩ core_lowers ?_ (fun s inside missing => ?_) orderly
  · refine Table.lowers_iff.mpr fun r isNew takes makes row rest inside missing => ?_
    cases row <;> simp [Change.added, lazy, core, world, HasTurn] at isNew missing
  · obtain ⟨t, step⟩ := core_goes_on inside missing
    exact ⟨t, Book.Step.mono more step⟩

/-- The turn to think. -/
def thinks : Fact → ℕ
  | turn .think => 1
  | _ => 0

/-- **More rules can break it, too.** With `core` a loop that has the turn to think asks the model in the end. The lazy
loop may doze off instead. -/
theorem lazy_may_not_ask : loop.Eventually (core ∪ world) (fun s => ∃ n h, askModel n h ∈ s) fresh ∧
    ¬ loop.Eventually (lazy ∪ world) (fun s => ∃ n h, askModel n h ∈ s) fresh := by
  constructor
  · refine Book.eventually_of_lowers (μ := total thinks) (I := fun s => s = fresh ∨ ∃ n h, askModel n h ∈ s)
      (Table.lowers_iff.mpr ?_) ?_ (.inl rfl)
    · intro r inCore takes makes row rest inside missing
      have same := inside.resolve_right missing
      have among : ∀ f ∈ takes, f ∈ fresh := fun f inTakes => same ▸ Multiset.mem_add.mpr (.inl inTakes)
      cases row <;> simp [core, world, fresh, thinks] at inCore among ⊢
      case ask n h => exact .inr ⟨n, h, .inl ⟨rfl, rfl⟩⟩
    · intro s inside missing
      obtain rfl := inside.resolve_right missing
      exact ⟨_, .ask, by simp [core], _, _, 0, .ask 0 [], by simp [fresh], rfl⟩
  · refine Book.not_eventually_of_trap (fun s => s = fresh ∨ s = {turn .rest, number 0, past []}) ?_ ?_ (.inl rfl)
    · rintro _ (rfl | rfl) <;> simp [fresh]
    · rintro _ (rfl | rfl)
      · exact .inr ⟨_, ⟨.doze, by simp [lazy], _, _, {number 0, past []}, .doze, rfl, rfl⟩, .inr rfl⟩
      · refine .inl ?_
        rintro t ⟨r, inLazy, takes, makes, rest, row, same, -⟩
        have among : ∀ f ∈ takes, f ∈ ({turn .rest, number 0, past []} : Multiset Fact) :=
          fun f inTakes => same ▸ Multiset.mem_add.mpr (.inl inTakes)
        cases row <;> simp [lazy, core, world] at inLazy among

/-! ## "Can": the loop can think on -/

/-- The loop can think on after an answer that only says something, thanks to `nag`. -/
theorem core_thinks_on : loop.Can (core ∪ world) (turn .think ∈ ·) said :=
  ⟨_, .single ⟨.nag, by simp [core], _, _, 0, .nag 0 "all done" [], by simp [said], rfl⟩, by simp⟩

/-- **Growth keeps it.** -/
theorem lazy_thinks_on : loop.Can (lazy ∪ world) (turn .think ∈ ·) said :=
  Book.can_mono (Set.union_subset_union_left _ (Set.subset_insert _ _)) core_thinks_on

/-- The facts from which the loop can come to think without `nag`. -/
def wakes : Fact → ℕ
  | event _ | turn .think | askModel _ _ | answer _ (.wants _) | runTool _ _ | result _ _ _ => 1
  | _ => 0

/-- **The change to `calm` does not**: the run used `nag`, and there is no way round. -/
theorem calm_does_not_think_on : ¬ loop.Can (calm ∪ world) (turn .think ∈ ·) said := by
  refine Book.never_iff_not_can.mp (Book.never_of_keeps (I := (total wakes · = 0)) (Table.keeps_iff.mpr ?_)
    (by simp [said, wakes]) fun t none inT => not_mem_of_total_zero none (by simp [wakes]) inT)
  intro r inCalm takes makes row rest
  cases row <;> simp [calm, shared, core, world, wakes] at inCalm ⊢

/-- Without `nag` and without `hush` all the less. -/
theorem shared_does_not_think_on : ¬ loop.Can (shared ∪ world) (turn .think ∈ ·) said := fun can =>
  calm_does_not_think_on (Book.can_mono (Set.union_subset_union_left _ (Set.subset_insert _ _)) can)

/-- **For the goal "has the turn" nothing is lost**: `hush` leads there from where `nag` did. -/
theorem calm_turn_kept (s : Multiset Fact) (can : loop.Can (core ∪ world) HasTurn s) :
    loop.Can (calm ∪ world) HasTurn s := by
  refine (Book.can_goal_kept_iff calmDown HasTurn).mpr ?_ s can
  rw [calmDown_removed]
  rintro r rfl _ _ ⟨takes, makes, rest, row, rfl, rfl⟩ - -
  cases row with
  | nag n t h => exact ⟨_, .single ⟨.hush, by simp [calm], _, _, rest, .hush n t h, rfl, rfl⟩, .rest, by simp⟩

/-! ## A rule in two halves -/

/-- `pause` in two halves: `record` writes "rested", and `doze` gives the turn to rest. -/
def split : Set Name := insert .doze (insert .record (core \ {.pause}))

/-- **What `core` can do in `n` steps, `split` can do in twice as many.** -/
theorem split_can_rest {n : ℕ} {s t : Multiset Fact} (run : loop.Within (core ∪ world) n s t) :
    loop.Within (split ∪ world) (n * 2) s t := by
  refine Book.within_of_split (.keepAll _ _) one_le_two ?_ run
  rintro r goes _ _ ⟨takes, makes, rest, row, rfl, rfl⟩
  cases row <;> simp [Change.removed, Change.keepAll, core, split, world] at goes
  case pause n h =>
    exact .inr ⟨{past (.rested :: h), turn .think} + rest, ⟨.record, by simp [split], _, _, rest, .record n h, rfl, rfl⟩,
      .inr ⟨_, ⟨.doze, by simp [split], _, _, past (.rested :: h) ::ₘ rest, .doze, by simp, by simp⟩, rfl⟩⟩

/-- The same bag, written in another order. -/
local macro "reorder" : tactic =>
  `(tactic| (simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero] <;> abel))

/-- The model wants to rest. -/
def tired : Multiset Fact := {answer 0 .rests, past [], number 0}

/-- Who has the word goes on, and it can lead back to the turn to think. -/
def Busy : Fact → Prop
  | turn .think | askModel _ _ | answer _ (.wants _) | runTool _ _ | result _ _ _ => True
  | _ => False

/-- **But another rule can come in between.** With `core` the loop rests in the end. With `split` it has the turn to
think for a moment, and then `ask` can fire. From there it can go on for ever without a rest. -/
theorem split_may_not_rest : loop.Eventually (core ∪ world) (turn .rest ∈ ·) tired ∧
    ¬ loop.Eventually (split ∪ world) (turn .rest ∈ ·) tired := by
  constructor
  · refine Book.eventually_of_lowers (μ := total wait) (I := fun s => s = tired ∨ turn .rest ∈ s)
      (Table.lowers_iff.mpr ?_) ?_ (.inl rfl)
    · intro r inCore takes makes row rest inside missing
      have same := inside.resolve_right missing
      have among : ∀ f ∈ takes, f ∈ tired := fun f inTakes => same ▸ Multiset.mem_add.mpr (.inl inTakes)
      cases row <;> simp [core, world, tired, wait] at inCore among ⊢
    · intro s inside missing
      obtain rfl := inside.resolve_right missing
      exact ⟨_, .pause, by simp [core], _, _, {number 0}, .pause 0 [], by simp [tired], rfl⟩
  · refine Book.not_eventually_of_trap
      (fun s => s = tired ∨ ∃ f n h, Busy f ∧ s = {f, number n, past h}) ?_ ?_ (.inl rfl)
    · rintro _ (rfl | ⟨f, n, h, busy, rfl⟩)
      · simp [tired]
      · cases f <;> simp [Busy] at busy ⊢
        case turn m => cases m <;> simp at busy ⊢
    · have step : ∀ {r takes makes s}, r ∈ split ∪ world → Row r takes makes → ∀ rest, s = takes + rest →
          loop.Step (split ∪ world) s (makes + rest) := fun inSplit row rest same =>
        ⟨_, inSplit, _, _, rest, row, same, rfl⟩
      rintro _ (rfl | ⟨f, n, h, busy, rfl⟩)
      · exact .inr ⟨_, step (by simp [split]) (.record 0 []) {number 0} (by rw [tired]; reorder),
          .inr ⟨turn .think, 0, [.rested], trivial, by reorder⟩⟩
      · refine .inr ?_
        match f, busy with
        | turn .think, _ =>
            exact ⟨_, step (by simp [split, core]) (.ask n h) 0 (by reorder), .inr ⟨askModel n h, n + 1, h, trivial, by reorder⟩⟩
        | askModel n' h', _ =>
            exact ⟨_, step (by simp [world]) (.answers n' h' (.wants "")) {number n, past h} (by reorder),
              .inr ⟨answer n' (.wants ""), n, h, trivial, by reorder⟩⟩
        | answer n' (.wants c), _ =>
            exact ⟨_, step (by simp [split, core]) (.act n' c) {number n, past h} (by reorder),
              .inr ⟨runTool n' c, n, h, trivial, by reorder⟩⟩
        | runTool n' c, _ =>
            exact ⟨_, step (by simp [world]) (.returns n' c "") {number n, past h} (by reorder),
              .inr ⟨result n' c "", n, h, trivial, by reorder⟩⟩
        | result n' c o, _ =>
            exact ⟨_, step (by simp [split, core]) (.note n' c o h) {number n} (by reorder),
              .inr ⟨turn .think, n, .did c o :: h, trivial, by reorder⟩⟩

/-! ## A rule that finds nothing to do -/

/-- **`merge` changes nothing**: at the orderly states no step comes and none goes. -/
theorem merge_sameSteps : loop.SameSteps (core ∪ world) (insert .merge core ∪ world) Orderly := by
  refine Book.sameSteps_of_growth (Set.union_subset_union_left _ (Set.subset_insert _ _))
    (fun r _ => keeps_orderly r trivial) ?_
  rintro r isNew _ _ orderly ⟨takes, makes, rest, row, rfl, rfl⟩
  cases row <;> simp [core, world] at isNew
  case merge m m' => exact absurd orderly.1 (by simp [word]; omega)

/-- **So every modal statement about an orderly state is kept**, whatever is observed there. -/
theorem merge_keeps_all {Atom : Type} (V : Atom → Multiset Fact → Prop) (φ : HennessyMilner.Formula Atom Unit)
    {s : Multiset Fact} (orderly : Orderly s) :
    loop.Sat (core ∪ world) V φ s ↔ loop.Sat (insert .merge core ∪ world) V φ s :=
  Book.sat_iff_of_sameSteps merge_sameSteps V φ orderly

/-! ## A rule that leaves the measure as it is -/

/-- How long the histories are. -/
def lengths : Fact → ℕ
  | past h => h.length
  | _ => 0

/-- **`forget` does not bring the turn nearer, but it comes to an end by itself.** That is enough. -/
theorem forgetful_comes_back {s : Multiset Fact} (orderly : Orderly s) :
    loop.Eventually (insert .forget core ∪ world) HasTurn s := by
  have more : core ∪ world ⊆ insert .forget core ∪ world := Set.union_subset_union_left _ (Set.subset_insert _ _)
  let c : Change (core ∪ world) (insert .forget core ∪ world) := ⟨core ∪ world, subset_rfl, more⟩
  have added : c.added = {.forget} := by ext r; cases r <;> simp [c, Change.added, core, world]
  refine Book.eventually_after_of_ends c core_lowers ?_ ?_ (fun s inside missing => ?_) orderly
  · rw [added]
    rintro r rfl _ _ ⟨takes, makes, rest, row, rfl, rfl⟩ inside -
    refine ⟨Table.keeps_iff.mp keeps_orderly _ trivial _ _ row rest inside, ?_⟩
    cases row; simp [wait]
  · rw [added]
    refine fun s _ => Subrelation.accessible (fun {t s} step => ?_)
      ((InvImage.wf (total lengths) Nat.lt_wfRel.wf).apply s)
    obtain ⟨-, r, rfl, takes, makes, rest, row, rfl, rfl⟩ := step
    change total lengths _ < total lengths _
    cases row; simp [lengths]
  · obtain ⟨t, step⟩ := core_goes_on inside missing
    exact ⟨t, Book.Step.mono more step⟩

/-- **It breaks "never rests silently"**, though: it can forget that the loop has said so. -/
theorem forget_not_honest : ¬ loop.Keeps {.forget} Honest := fun keeps =>
  (Table.keeps_iff.mp keeps .forget rfl _ _ (.forget .rested []) {turn .rest}
    (by simp [Honest, Orderly, SilentRest, word, histories])).2 (by simp [SilentRest])

/-! ## Changes while the loop runs -/

/-- **Whatever rules of the table come and go, and whenever, the state stays orderly.** -/
theorem orderly_whatever_changes {A : Set Name} {s : Multiset Fact} (orderly : Orderly s) :
    (evolving loop fun _ _ _ _ => True).Never Set.univ (fun x => ¬ Orderly x.2) (A, s) :=
  Evolving.never_evolving (fun _ _ _ _ _ _ _ r _ => keeps_orderly r trivial) (fun r _ => keeps_orderly r trivial) orderly

/-- The one change that is admitted: `calm` for `core`. -/
def ToCalm ⦃A B : Set Name⦄ (_ : Change A B) (_ : Multiset Fact) : Prop := A = core ∪ world ∧ B = calm ∪ world

/-- **Whenever `calm` takes the place of `core`, the loop gets the turn in the end**: at whatever moment of the wait the
change comes. -/
theorem comes_back_whenever {s : Multiset Fact} (orderly : Orderly s) :
    (evolving loop ToCalm).Eventually Set.univ (fun x => HasTurn x.2) (core ∪ world, s) := by
  have differ : calm ∪ world ≠ core ∪ world := fun same =>
    absurd (same ▸ (by simp [core] : Name.nag ∈ core ∪ world)) (by simp [calm, shared, world])
  refine Evolving.eventually_evolving ?_ (fun _ A => ?_) core_lowers core_goes_on orderly
  · rintro A B c s ⟨rfl, rfl⟩ - - -
    exact ⟨fun r isNew => calm_lowers r isNew.1, calm_goes_on⟩
  · refine .intro A ?_
    rintro _ ⟨_, -, rfl⟩
    exact .intro _ fun _ ⟨_, same, _⟩ => (differ same).elim

#print axioms calm_never_silent
#print axioms calm_comes_back
#print axioms shared_stuck
#print axioms calm_does_not_think_on
#print axioms calm_turn_kept
#print axioms split_may_not_rest
#print axioms merge_keeps_all
#print axioms forgetful_comes_back
#print axioms comes_back_whenever

end Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop
