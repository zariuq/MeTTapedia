module

public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory
public import Mathlib.Data.Nat.Count

/-!
# When a rule that only reads fires again

A rule that stays and takes nothing leaves everything as it was. What it found once it would find for ever, so it has to
remember for what it fired. A *choice* is what one firing reads; `holds n c` says that at the time `n` the choice `c`
can be made (what it reads is there, and what must be absent is absent), `looks n` that the rule looks then, and `fired
n c` that it fires with it. The memory is that of `StandingRuleMemory.Remembered`: a choice that fired stays in it until
a look doesn't find it.

Two conditions, one for each direction:

* `Sparing`: the rule doesn't fire with a choice that it remembers;
* `Prompt`: at a look it fires with every choice that it finds and doesn't remember.

and the laws

* **ended and holds again** (`fires_again`): if a look didn't find the choice, and a later look finds it, then the rule
  has fired with it in between or fires now. This is `Prompt`;
* **as long as every look finds it, it doesn't fire again** (`not_again`), whatever happens between the looks. So a
  choice that ends and holds again between two looks isn't noticed (`unseen`). This is `Sparing`;
* with both, `fires` is the only possibility: a rule fires at a look with what it finds there and didn't find at the
  look before (`fired_iff`). For a rule that looks at every state this is "once each time it becomes applicable"
  (`looks_always`; P. Van Weert, *Extension and optimising compilation of Constraint Handling Rules*, 2010, section
  6.3.1);
* **who looks less often doesn't fire more often** (`looks_less_fires_less`). When a rule looks decides what it fires
  with, so it belongs to the meaning of a program that asks for an absence. That is different for a rule that goes by
  what has happened, and not by what its looks have found (`HoldingAnew`).

## Who keeps them

* A rule that remembers what it found at its last look (`memory`, `memory_sparing`, `memory_prompt`), as a `whenever`
  that takes nothing (`whenever_fires_again`, `whenever_unseen`).
* A rule with a propagation history, which never forgets, is sparing (`history_sparing`), and prompt exactly if no
  choice that has ended ever holds again (`history_prompt_iff`). That is so without absences
  (`StandingRuleMemory.forgetting_is_exact`), and with one the two differ (`standing_rule_refuses`). So Constraint
  Handling Rules with a history fire once for each choice of constraints, and with absences they need the other memory.

`Controls` has a rule for each condition that is left out, and the program of a server that is down, comes up and goes
down again.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.FiringAgain

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory (Ever Remembered remembered_iff
  ever_of_remembered)

universe u v

variable {Choice : Type u}

/-! ## Two conditions -/

/-- **It doesn't fire with what it remembers.** -/
def Sparing (holds fired : ℕ → Choice → Prop) (looks : ℕ → Prop) : Prop :=
  ∀ ⦃n c⦄, fired n c → ¬ Remembered holds fired looks n c

/-- **At a look it fires with all that it finds and doesn't remember.** -/
def Prompt (holds fired : ℕ → Choice → Prop) (looks : ℕ → Prop) : Prop :=
  ∀ ⦃n c⦄, looks n → holds n c → ¬ Remembered holds fired looks n c → fired n c

variable {holds fired : ℕ → Choice → Prop} {looks : ℕ → Prop}

/-- **What has ended and holds again is fired again.** The look at the time `j` didn't find the choice, and that at the
time `n` does. Then the rule fires with it at some time after `j`, and not later than `n`. -/
theorem fires_again (prompt : Prompt holds fired looks) (sound : ∀ n c, fired n c → holds n c) {j n : ℕ} {c : Choice}
    (later : j < n) (look : looks j) (ended : ¬ holds j c) (look' : looks n) (again : holds n c) :
    ∃ k, j < k ∧ k ≤ n ∧ fired k c := by
  by_contra never
  push Not at never
  refine never n later le_rfl (prompt look' again fun remembered => ?_)
  obtain ⟨m, before, fires, found⟩ := (remembered_iff n c).mp remembered
  rcases Nat.lt_trichotomy m j with earlier | rfl | after
  · exact ended (found j earlier later.le look)
  · exact ended (sound m c fires)
  · exact never m after before.le fires

/-- **As long as every look finds the choice, the rule doesn't fire with it again.** -/
theorem not_again (sparing : Sparing holds fired looks) {m n : ℕ} {c : Choice} (fires : fired m c) (later : m < n)
    (found : ∀ j, m < j → j ≤ n → looks j → holds j c) : ¬ fired n c := fun again =>
  sparing again ((remembered_iff n c).mpr ⟨m, later, fires, found⟩)

/-- **What no look sees isn't noticed.** The rule fired, and the next time that it looks the choice holds. Then it
doesn't fire, though the choice may have ended and begun again in the meantime. -/
theorem unseen (sparing : Sparing holds fired looks) {m n : ℕ} {c : Choice} (fires : fired m c) (later : m < n)
    (nobody : ∀ j, m < j → j < n → ¬ looks j) (here : holds n c) : ¬ fired n c :=
  not_again sparing fires later fun j after upTo look => by
    rcases Nat.lt_or_ge j n with before | last
    · exact absurd look (nobody j after before)
    · obtain rfl : j = n := le_antisymm upTo last
      exact here

/-- **When a rule fires that keeps both conditions**: at a look, with what it finds there and what the look before it,
if there was one, didn't find. -/
theorem fired_iff (sparing : Sparing holds fired looks) (prompt : Prompt holds fired looks)
    (sound : ∀ n c, fired n c → looks n ∧ holds n c) {n : ℕ} {c : Choice} :
    fired n c ↔ looks n ∧ holds n c ∧ ∀ m < n, looks m → (∀ j, m < j → j < n → ¬ looks j) → ¬ holds m c := by
  constructor
  · intro fires
    refine ⟨(sound n c fires).1, (sound n c fires).2, fun m before look last found => ?_⟩
    have here : ∀ j, m < j → j ≤ n → looks j → holds j c := fun j after upTo look' => by
      rcases Nat.lt_or_ge j n with between | same
      · exact absurd look' (last j after between)
      · obtain rfl : j = n := le_antisymm upTo same
        exact (sound j c fires).2
    by_cases remembered : Remembered holds fired looks m c
    · obtain ⟨k, earlier, fires', found'⟩ := (remembered_iff m c).mp remembered
      refine sparing fires ((remembered_iff n c).mpr ⟨k, by omega, fires', fun j after upTo look' => ?_⟩)
      rcases Nat.lt_or_ge m j with new | old
      · exact here j new upTo look'
      · exact found' j after old look'
    · exact sparing fires ((remembered_iff n c).mpr ⟨m, before, prompt look found remembered, here⟩)
  · rintro ⟨look, found, ended⟩
    refine prompt look found fun remembered => ?_
    obtain ⟨m, before, fires, found'⟩ := (remembered_iff n c).mp remembered
    -- the last look before `n`
    classical
    have some_ : ∃ k, k < n ∧ looks k := ⟨m, before, (sound m c fires).1⟩
    have bounded : ∀ k, k < n ∧ looks k → k ≤ n := fun k inside => inside.1.le
    let last := Nat.findGreatest (fun k => k < n ∧ looks k) n
    have isLast : last < n ∧ looks last := by
      obtain ⟨k, inside⟩ := some_
      exact Nat.findGreatest_spec (P := fun k => k < n ∧ looks k) (bounded k inside) inside
    refine ended last isLast.1 isLast.2 (fun j after between look' => absurd
      (Nat.le_findGreatest (P := fun k => k < n ∧ looks k) between.le ⟨between, look'⟩) (Nat.not_le.mpr after)) ?_
    have notBefore : m ≤ last :=
      Nat.le_findGreatest (P := fun k => k < n ∧ looks k) before.le ⟨before, (sound m c fires).1⟩
    rcases Nat.lt_or_ge m last with after | same
    · exact found' last after isLast.1.le isLast.2
    · obtain rfl : m = last := le_antisymm notBefore same
      exact (sound _ c fires).2

/-! ## A rule that remembers what it found at its last look -/

section Memory

variable (holds looks)

/-- What it remembers: what the last look before this time found. -/
def memory : ℕ → Choice → Prop
  | 0, _ => False
  | n + 1, c => (looks n ∧ holds n c) ∨ (¬ looks n ∧ memory n c)

/-- **It fires** at a look with all that it finds and doesn't remember. -/
def fires (n : ℕ) (c : Choice) : Prop := looks n ∧ holds n c ∧ ¬ memory holds looks n c

variable {holds looks}

/-- For a choice that a look finds, this memory is the one of the conditions. -/
theorem memory_iff {n : ℕ} {c : Choice} : memory holds looks n c ↔
    ∃ m < n, fires holds looks m c ∧ ∀ j, m < j → j < n → looks j → holds j c := by
  induction n with
  | zero => simp [memory]
  | succ n ih =>
      rw [memory]
      constructor
      · rintro (⟨look, found⟩ | ⟨rest, kept⟩)
        · by_cases old : memory holds looks n c
          · obtain ⟨m, before, fired, found'⟩ := ih.mp old
            refine ⟨m, by omega, fired, fun j after upTo look' => ?_⟩
            rcases Nat.lt_or_ge j n with between | last
            · exact found' j after between look'
            · obtain rfl : j = n := by omega
              exact found
          · exact ⟨n, by omega, ⟨look, found, old⟩, fun j after upTo => by omega⟩
        · obtain ⟨m, before, fired, found'⟩ := ih.mp kept
          refine ⟨m, by omega, fired, fun j after upTo look' => ?_⟩
          rcases Nat.lt_or_ge j n with between | last
          · exact found' j after between look'
          · obtain rfl : j = n := by omega
            exact absurd look' rest
      · rintro ⟨m, before, fired, found⟩
        by_cases look : looks n
        · refine .inl ⟨look, ?_⟩
          rcases Nat.lt_or_ge m n with earlier | last
          · exact found n earlier (by omega) look
          · obtain rfl : m = n := by omega
            exact fired.2.1
        · refine .inr ⟨look, ih.mpr ?_⟩
          rcases Nat.lt_or_ge m n with earlier | last
          · exact ⟨m, earlier, fired, fun j after between => found j after (by omega)⟩
          · obtain rfl : m = n := by omega
            exact absurd fired.1 look

theorem remembered_iff_memory {n : ℕ} {c : Choice} (here : looks n → holds n c) :
    Remembered holds (fires holds looks) looks n c ↔ memory holds looks n c := by
  rw [remembered_iff, memory_iff]
  constructor
  · rintro ⟨m, before, fired, found⟩
    exact ⟨m, before, fired, fun j after between => found j after between.le⟩
  · rintro ⟨m, before, fired, found⟩
    refine ⟨m, before, fired, fun j after upTo look => ?_⟩
    rcases Nat.lt_or_ge j n with between | last
    · exact found j after between look
    · obtain rfl : j = n := by omega
      exact here look

theorem memory_sparing : Sparing holds (fires holds looks) looks := fun _ _ fired remembered =>
  fired.2.2 ((remembered_iff_memory fun _ => fired.2.1).mp remembered)

theorem memory_prompt : Prompt holds (fires holds looks) looks := fun _ _ look here new =>
  ⟨look, here, fun old => new ((remembered_iff_memory fun _ => here).mpr old)⟩

/-- The first look fires with all that it finds. -/
theorem fires_first {c : Choice} : fires holds looks 0 c ↔ looks 0 ∧ holds 0 c := by simp [fires, memory]

/-- **A rule that looks at every state** fires with a choice each time that it becomes possible. -/
theorem looks_always {n : ℕ} {c : Choice} :
    fires holds (fun _ => True) (n + 1) c ↔ holds (n + 1) c ∧ ¬ holds n c := by simp [fires, memory]

open Classical in
/-- **Who looks less often doesn't fire more often** with a choice. -/
theorem looks_less_fires_less {more : ℕ → Prop} (often : ∀ n, looks n → more n) (n : ℕ) (c : Choice) :
    Nat.count (fires holds looks · c) n ≤ Nat.count (fires holds more · c) n := by
  suffices both : Nat.count (fires holds looks · c) n ≤ Nat.count (fires holds more · c) n ∧
      (Nat.count (fires holds looks · c) n = Nat.count (fires holds more · c) n →
        memory holds more n c → memory holds looks n c) from both.1
  induction n with
  | zero => simp [memory]
  | succ n ih =>
      obtain ⟨le, kept⟩ := ih
      rw [Nat.count_succ, Nat.count_succ, memory, memory]
      by_cases look : looks n
      · have look' := often n look
        refine ⟨?_, fun _ => by simp [look, look']⟩
        by_cases one : fires holds looks n c
        · by_cases other : fires holds more n c
          · simp [one, other, le]
          · have old : memory holds more n c := by
              by_contra new
              exact other ⟨look', one.2.1, new⟩
            have : Nat.count (fires holds looks · c) n ≠ Nat.count (fires holds more · c) n := fun same =>
              one.2.2 (kept same old)
            simp only [one, other, ite_true, ite_false]
            omega
        · simp only [one, ite_false]
          omega
      · have one : ¬ fires holds looks n c := fun fired => look fired.1
        simp only [one, ite_false, look, false_and, not_false_eq_true, true_and, false_or]
        by_cases look' : more n
        · by_cases other : fires holds more n c
          · simp only [other, ite_true]
            exact ⟨by omega, fun same => by omega⟩
          · simp only [other, ite_false, look', true_and, not_true_eq_false, false_and, or_false]
            exact ⟨by omega, fun same here => kept (by omega) (by_contra fun new => other ⟨look', here, new⟩)⟩
        · have other : ¬ fires holds more n c := fun fired => look' fired.1
          simp only [other, ite_false, look', false_and, not_false_eq_true, true_and, false_or]
          exact ⟨by omega, fun same => kept (by omega)⟩

end Memory

/-! ## A rule that never forgets -/

section History

/-- It fires at a look with all that it finds and never fired with. -/
def IsHistory (holds fired : ℕ → Choice → Prop) (looks : ℕ → Prop) : Prop :=
  ∀ n c, fired n c ↔ looks n ∧ holds n c ∧ ¬ Ever fired n c

theorem history_sparing (history : IsHistory holds fired looks) :
    Sparing holds fired looks := fun _ _ fires remembered =>
  ((history _ _).mp fires).2.2 (ever_of_remembered remembered)

/-- The firings of a rule with a history. -/
theorem history_exists (holds : ℕ → Choice → Prop) (looks : ℕ → Prop) : ∃ fired, IsHistory holds fired looks := by
  refine ⟨fun n c => looks n ∧ holds n c ∧ ∀ m < n, ¬ (looks m ∧ holds m c), fun n c => ?_⟩
  constructor
  · rintro ⟨look, here, never⟩
    exact ⟨look, here, fun ⟨m, before, look', here', _⟩ => never m before ⟨look', here'⟩⟩
  · rintro ⟨look, here, never⟩
    refine ⟨look, here, fun m => ?_⟩
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        exact fun before both => never ⟨m, before, both.1, both.2, fun k earlier => ih k earlier (by omega)⟩

/-- **A history serves as well as the memory exactly if no choice that has ended ever holds again.** -/
theorem history_prompt_iff (holds : ℕ → Choice → Prop) :
    (∀ fired looks, IsHistory holds fired looks → Prompt holds fired looks) ↔
      ∀ c i j l, i ≤ j → j ≤ l → holds i c → holds l c → holds j c := by
  constructor
  · intro prompt c i j l first second atFirst atLast
    by_contra ended
    have before : i < j := lt_of_le_of_ne first fun same => ended (same ▸ atFirst)
    have after : j < l := lt_of_le_of_ne second fun same => ended (same ▸ atLast)
    obtain ⟨fired, history⟩ := history_exists holds fun n => n = i ∨ n = j ∨ n = l
    have sound : ∀ n c, fired n c → holds n c := fun n c fires => ((history n c).mp fires).2.1
    have once : fired i c := (history i c).mpr ⟨.inl rfl, atFirst, fun ⟨m, earlier, fires⟩ => by
      rcases ((history m c).mp fires).1 with rfl | rfl | rfl <;> omega⟩
    obtain ⟨k, afterEnd, _, fires⟩ := fires_again (prompt fired _ history) sound after (.inr (.inl rfl)) ended
      (.inr (.inr rfl)) atLast
    exact ((history k c).mp fires).2.2 ⟨i, by omega, once⟩
  · intro between fired looks history n c look here new
    refine (history n c).mpr ⟨look, here, fun ⟨m, before, fires⟩ => new ?_⟩
    exact (remembered_iff n c).mpr ⟨m, before, fires, fun j after upTo _ =>
      between c m j n after.le upTo ((history m c).mp fires).2.1 here⟩

end History

/-! ## The machine of standing rules, with its propagation history -/

section Machine

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open StandingRuleMachine (system Allowed)
open StandingRuleMemory (firedIn holdsIn history_iff_ever)

universe uT uS uO

variable {T : Type uT} {A : Type uS} {O : Type uO} [DecidableEq O] {action : SubstitutionAction T A} {label : O → T}
  {decode : T → Option (StandingRuleRows.Definition T)}
  {index : Configuration T O → ConditionalSchedule.Firing T O → O → Prop}

/-- **An installed rule that takes nothing is sparing**, whenever it looks: its history lets no choice fire twice. -/
theorem standing_rule_sparing (run : Liveness.Run (system action label decode index))
    (empty : (run.state 0).history = [])
    {installation : O} {definition : StandingRuleRows.Definition T}
    (decoded : decode (label installation) = some definition)
    (once : definition.mode = .perSelection) (looks : ℕ → Prop) :
    Sparing (holdsIn run installation definition.body) (firedIn run installation) looks := by
  intro n reads fires remembered
  have old := (history_iff_ever run empty decoded once n reads).mpr (ever_of_remembered remembered)
  obtain ⟨picked, event, readOnly, rfl⟩ := fires
  have allowed := run.allowed n
  rw [event] at allowed
  obtain ⟨theirs, otherDecoded, _, _, _, fresh⟩ := allowed
  obtain rfl : definition = theirs := Option.some.inj (decoded.symm.trans otherDecoded)
  exact fresh ((PropagationHistory.tracked_iff _).mpr ⟨by simp [StandingRuleRows.event, once], readOnly⟩) old

/-- **And with an absence it isn't prompt**: in the run of `StandingRuleMemory.Controls` the atom that must be absent
comes and goes. The choice holds again, the rule has looked in between, and the machine doesn't allow the firing. -/
theorem standing_rule_refuses :
    let run := StandingRuleMemory.Controls.run true
    let body := StandingRuleMemory.Controls.body true
    ¬ holdsIn run 0 body 2 [1] ∧ holdsIn run 0 body 3 [1] ∧
      ¬ Remembered (holdsIn run 0 body) (firedIn run 0) (fun _ => True) 3 [1] ∧
      ¬ Allowed StandingRuleMemory.Controls.A StandingRuleMemory.Controls.label
        (StandingRuleMemory.Controls.decode true) (run.state 3) (.run 0 ⟨[], [1], [4]⟩) := by
  obtain ⟨valid, refused, forgotten⟩ := StandingRuleMemory.Controls.absence_fires_again
  refine ⟨StandingRuleMemory.Controls.ended_at_two, ?_, forgotten, ?_⟩
  · exact ((StandingRuleMemory.valid_iff_satisfied (picked := StandingRuleRows.selection 0 ⟨[], [1], [4]⟩) rfl).mp
      valid).1
  · rintro ⟨definition, decoded, _, _, _, fresh⟩
    obtain rfl : StandingRuleMemory.Controls.definition true = definition := Option.some.inj decoded
    exact refused fresh

end Machine

/-! ## A `whenever` that takes nothing -/

section Whenever

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

variable {D : Type v} {T : Type u} [DecidableEq D] [DecidableEq T] (rows : T → Rule (Lbl D T) → Prop)

/-- The rows with which the rule `t` could fire, taking nothing, in the store at each time. -/
def possible (stores : ℕ → Multiset (Lbl D T)) (t : T) (n : ℕ) (r : Rule (Lbl D T)) : Prop :=
  rows t r ∧ r.take = 0 ∧ (wheneverRule t r).Enabled (stores n)

variable {rows} {stores : ℕ → Multiset (Lbl D T)} {t : T}

/-- Each such firing is a step of the store, which takes nothing and leaves the rule there. -/
theorem fires_step {n : ℕ} {r : Rule (Lbl D T)} (fired : fires (possible rows stores t) looks n r) :
    ∃ N, (WaitingRules.stores rows).Step (stores n) (wheneverRule t r) N ∧ stores n ≤ N :=
  ⟨_, ⟨.whenever fired.2.1.1, fired.2.1.2.2, rfl⟩, by
    change _ ≤ stores n - r.take + r.make
    rw [fired.2.1.2.1, tsub_zero]
    exact Multiset.le_add_right _ _⟩

/-- **It fires again when what it had found has ended and holds once more**, whether an atom went and an equal one came,
or one came that must be absent and went again. -/
theorem whenever_fires_again {j n : ℕ} {r : Rule (Lbl D T)} (row : rows t r) (reads : r.take = 0) (later : j < n)
    (look : looks j) (ended : ¬ (wheneverRule t r).Enabled (stores j)) (look' : looks n)
    (again : (wheneverRule t r).Enabled (stores n)) : ∃ k, j < k ∧ k ≤ n ∧ fires (possible rows stores t) looks k r :=
  fires_again memory_prompt (fun _ _ fired => fired.2.1) later look (fun here => ended here.2.2) look'
      ⟨row, reads, again⟩

/-- **And not if it holds each time that it looks**: what comes and goes between two looks isn't seen. -/
theorem whenever_unseen {m n : ℕ} {r : Rule (Lbl D T)} (fired : fires (possible rows stores t) looks m r)
    (later : m < n)
    (nobody : ∀ j, m < j → j < n → ¬ looks j) (here : (wheneverRule t r).Enabled (stores n)) :
    ¬ fires (possible rows stores t) looks n r :=
  unseen memory_sparing fired later nobody ⟨fired.2.1.1, fired.2.1.2.1, here⟩

end Whenever

/-! ## A server that comes and goes, and what happens without the conditions -/

namespace Controls

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

/-- `(server a)` is the atom `0`, `(alive a)` is `1`, and `(down a)` is `2`. -/
def isDown : Rule (Lbl ℕ Unit) := ⟨0, {.data 0}, {.data 2}, fun x => decide (x = .data 1)⟩

/-- `(whenever (transform &net (, (read (server a)) (absent (alive a))) (add-atom &log (down a))))`. -/
def watches (_ : Unit) (r : Rule (Lbl ℕ Unit)) : Prop := r = isDown

/-- The server is down, alive at the time `1`, and down again. -/
def net (n : ℕ) : Multiset (Lbl ℕ Unit) :=
  if n = 1 then {.data 0, .data 1, .agent (.whenever ())} else {.data 0, .agent (.whenever ())}

theorem possible_iff {n : ℕ} : possible watches net () n isDown ↔ n ≠ 1 := by
  by_cases one : n = 1
  · subst one
    exact ⟨fun possible => absurd possible.2.2 (by decide), fun other => absurd rfl other⟩
  · exact ⟨fun _ => one, fun _ => ⟨rfl, rfl, by rw [net, ite_eq_right one]; decide⟩⟩

/-- **A rule that looks each time says twice that the server is down**: at the beginning, and when it is down again. -/
theorem says_it_again : ∀ n, fires (possible watches net ()) (fun _ => True) n isDown ↔ n = 0 ∨ n = 2
  | 0 => by simp [fires_first, possible_iff]
  | n + 1 => by
      rw [looks_always, possible_iff, possible_iff]
      omega

/-- **A rule that doesn't look while the server is alive says it once.** -/
theorem does_not_notice : ∀ n, fires (possible watches net ()) (· ≠ 1) n isDown ↔ n = 0 := by
  intro n
  constructor
  · intro fired
    by_contra later
    refine not_again (m := 0) memory_sparing ⟨by decide, possible_iff.mpr (by decide), id⟩ (Nat.pos_of_ne_zero later)
      (fun j _ _ look => possible_iff.mpr look) fired
  · rintro rfl
    exact ⟨by decide, possible_iff.mpr (by decide), id⟩

/-- **Without `Prompt`**: a rule with a history says it once, however often it looks. It is sparing, and fires only with
what it finds. -/
theorem again_needs_prompt {fired : ℕ → Rule (Lbl ℕ Unit) → Prop}
    (history : IsHistory (possible watches net ()) fired fun _ => True) :
    Sparing (possible watches net ()) fired (fun _ => True) ∧
      fired 0 isDown ∧ ¬ possible watches net () 1 isDown ∧ possible watches net () 2 isDown ∧ ¬ fired 2 isDown := by
  have first : fired 0 isDown := (history 0 _).mpr ⟨trivial, possible_iff.mpr (by decide), fun ⟨_, no, _⟩ => by omega⟩
  exact ⟨history_sparing history, first, fun now => possible_iff.mp now rfl, possible_iff.mpr (by decide), fun again =>
    ((history 2 _).mp again).2.2 ⟨0, by omega, first⟩⟩

/-- **If a rule may fire with what it doesn't find**, it can have fired just when the choice had ended, and doesn't fire
when it holds again. -/
theorem again_needs_sound : ∃ (holds fired : ℕ → Unit → Prop), Prompt holds fired (fun _ => True) ∧ ¬ holds 0 () ∧
    holds 1 () ∧ fired 0 () ∧ ¬ fired 1 () := by
  refine ⟨fun n _ => n ≠ 0, fun n _ => n = 0, fun n _ _ here new => absurd ((remembered_iff n ()).mpr ?_) new, by simp,
    by simp, rfl, by simp⟩
  exact ⟨0, Nat.pos_of_ne_zero here, rfl, fun j after _ _ => Nat.pos_iff_ne_zero.mp after⟩

/-- **Without `Sparing`**: a rule without a memory fires each time that it looks. It is prompt, and nothing has ended.
-/
theorem once_needs_sparing : ∃ (holds fired : ℕ → Unit → Prop), Prompt holds fired (fun _ => True) ∧
    (∀ n c, holds n c) ∧ fired 0 () ∧ fired 1 () :=
  ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ _ _ => trivial, fun _ _ => trivial, trivial, trivial⟩

end Controls

#print axioms fires_again
#print axioms not_again
#print axioms unseen
#print axioms fired_iff
#print axioms memory_sparing
#print axioms memory_prompt
#print axioms looks_always
#print axioms looks_less_fires_less
#print axioms history_sparing
#print axioms history_prompt_iff
#print axioms standing_rule_sparing
#print axioms standing_rule_refuses
#print axioms whenever_fires_again
#print axioms whenever_unseen
#print axioms Controls.says_it_again
#print axioms Controls.does_not_notice
#print axioms Controls.again_needs_prompt

end Mettapedia.GSLT.Coordination.InteractionLaws.FiringAgain
