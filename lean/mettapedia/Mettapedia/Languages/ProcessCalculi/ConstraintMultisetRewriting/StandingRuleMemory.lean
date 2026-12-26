module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMachine
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects

/-!
# What a standing rule may forget

A rule that stays and takes nothing fires once for each choice of the atoms it reads. The propagation
history of Constraint Handling Rules keeps every choice that fired, for ever. A smaller memory keeps
the ones that every later look of the rule still found. This file compares the two.

* `remembered_iff_ever_iff`: **the two memories let the same choices fire, for all firings and all
  times of looking, exactly when no choice that has ended ever holds again.**
* `satisfied_between`: a choice of a rule whose checks are equations never does, in a run that uses no
  identity twice. What it reads stays gone once it is gone, and equations are only added.
* `forgetting_is_exact`: so at every state of such a run the forgetting memory and the propagation
  history allow the same firings of the installed rule, whenever it looks.
* `Controls.absence_fires_again`: with an absence the two differ. The atom that must be absent comes and
  goes, the choice ends and holds once more; the history refuses it for ever, the memory of what holds
  lets it fire again. `Controls.unseen_flicker`: without a look in between it does not fire again.
  `Controls.reading_fires_once`: the same run without the absence, where neither lets it.
* `remembered_antitone`: a look left out can only withhold a firing. So with an absence what a rule does
  depends on when it looks, unless its memory is brought up to date at every state.

So "once each time it becomes applicable" is a conservative extension of the propagation history: it
is the same law for rules without absence, and gives absence a meaning.

P. Van Weert, *Extension and optimising compilation of Constraint Handling Rules*, 2010, section 6.3.1
(negation as absence: "once each time it becomes applicable") and section 6.4.1 (removal of the history's
tuples that are no longer applicable).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
open StandingRuleMachine (State Label Allowed advance baseNext next system)

universe u uT uS uO

/-! ## Two memories of the same firings -/

section Memory

variable {Choice : Type u}

/-- **The propagation history**: every choice that fired before time `n`. -/
def Ever (fired : ℕ → Choice → Prop) (n : ℕ) (choice : Choice) : Prop := ∃ m < n, fired m choice

/-- **The forgetting memory**: a look drops the choices that it does not find. -/
def Remembered (holds fired : ℕ → Choice → Prop) (looks : ℕ → Prop) : ℕ → Choice → Prop
  | 0, _ => False
  | n + 1, choice => (Remembered holds fired looks n choice ∨ fired n choice) ∧ (looks (n + 1) → holds (n + 1) choice)

variable {holds fired : ℕ → Choice → Prop} {looks : ℕ → Prop}

theorem remembered_iff (n : ℕ) (choice : Choice) :
    Remembered holds fired looks n choice ↔
      ∃ m < n, fired m choice ∧ ∀ j, m < j → j ≤ n → looks j → holds j choice := by
  induction n with
  | zero => simp [Remembered]
  | succ n ih =>
      rw [Remembered, ih]
      constructor
      · rintro ⟨⟨m, before, fires, found⟩ | fires, here⟩
        · refine ⟨m, by omega, fires, fun j after upTo look => ?_⟩
          rcases Nat.lt_or_ge n j with last | earlier
          · obtain rfl : j = n + 1 := by omega
            exact here look
          · exact found j after earlier look
        · refine ⟨n, by omega, fires, fun j after upTo look => ?_⟩
          obtain rfl : j = n + 1 := by omega
          exact here look
      · rintro ⟨m, before, fires, found⟩
        refine ⟨?_, found (n + 1) (by omega) le_rfl⟩
        rcases Nat.lt_or_ge m n with earlier | last
        · exact Or.inl ⟨m, earlier, fires, fun j after upTo => found j after (by omega)⟩
        · obtain rfl : m = n := by omega
          exact Or.inr fires

theorem ever_of_remembered {n : ℕ} {choice : Choice} (remembered : Remembered holds fired looks n choice) :
    Ever fired n choice := by
  obtain ⟨m, before, fires, _⟩ := (remembered_iff n choice).mp remembered
  exact ⟨m, before, fires⟩

/-- **A look left out can only withhold a firing**: who looks more often remembers less. The least memory looks
at every state, and drops a choice as soon as it has ended. -/
theorem remembered_antitone {more : ℕ → Prop} (often : ∀ n, looks n → more n) {n : ℕ} {choice : Choice}
    (remembered : Remembered holds fired more n choice) : Remembered holds fired looks n choice := by
  obtain ⟨m, before, fires, found⟩ := (remembered_iff n choice).mp remembered
  exact (remembered_iff n choice).mpr ⟨m, before, fires, fun j after upTo look => found j after upTo (often j look)⟩

/-- **The two memories agree on every choice that holds, whatever fires and whenever the rule looks,
exactly when no choice that has ended ever holds again.** -/
theorem remembered_iff_ever_iff (holds : ℕ → Choice → Prop) :
    (∀ (fired : ℕ → Choice → Prop) (looks : ℕ → Prop), (∀ n choice, fired n choice → holds n choice) →
        ∀ n choice, holds n choice → (Remembered holds fired looks n choice ↔ Ever fired n choice)) ↔
      ∀ choice i j l, i ≤ j → j ≤ l → holds i choice → holds l choice → holds j choice := by
  constructor
  · intro agree choice i j l first second atFirst atLast
    by_contra ended
    have firstLess : i < j := lt_of_le_of_ne first fun same => ended (same ▸ atFirst)
    have fires : Ever (fun n other => n = i ∧ other = choice) l choice := ⟨i, by omega, rfl, rfl⟩
    have remembered := (agree (fun n other => n = i ∧ other = choice) (· = j)
      (by rintro n other ⟨rfl, rfl⟩; exact atFirst) l choice atLast).mpr fires
    obtain ⟨m, _, ⟨rfl, _⟩, found⟩ := (remembered_iff l choice).mp remembered
    exact ended (found j firstLess second rfl)
  · intro between fired looks sound n choice here
    refine ⟨ever_of_remembered, ?_⟩
    rintro ⟨m, before, fires⟩
    exact (remembered_iff n choice).mpr ⟨m, before, fires, fun j after upTo _ =>
      between choice m j n after.le upTo (sound m choice fires) here⟩

end Memory

/-! ## A choice of a rule that takes nothing -/

section Rules

variable {T : Type uT} {S : Type uS} {O : Type uO} [DecidableEq O]

/-- What such a rule asks of the atoms it reads, without the atoms it makes. -/
structure Satisfied (A : SubstitutionAction T S) (label : O → T) (rule : RuleInstance T) (reads : List O)
    (world : Configuration T O) : Prop where
  takes_nothing : rule.take = []
  read_length : rule.read.length = reads.length
  present : ∀ o ∈ reads, o ∈ world.present
  consistent : A.Consistent ((⟨[], reads, []⟩ : Selection O).problem label rule world)
  checks : ∀ check ∈ rule.checks, A.Entails ((⟨[], reads, []⟩ : Selection O).problem label rule world)
    (fun σ => check.Holds A σ label world.present)

variable {A : SubstitutionAction T S} {label : O → T}

/-- **A firing of a rule that takes nothing is a satisfied choice with new atoms.** -/
theorem valid_iff_satisfied {rule : RuleInstance T} {picked : Selection O} {world : Configuration T O}
    (readOnly : picked.taken = []) :
    picked.Valid A label rule world ↔ Satisfied A label rule picked.read world ∧ picked.made.Nodup ∧
      picked.made.map label = rule.produce ∧ Disjoint picked.made.toFinset world.present := by
  obtain ⟨taken, read, made⟩ := picked
  obtain rfl : taken = [] := readOnly
  constructor
  · intro valid
    exact ⟨⟨List.length_eq_zero_iff.mp valid.take_length, valid.read_length,
      fun o member => valid.occurrences.kept_subset (List.mem_toFinset.mpr member), valid.consistent, valid.checks⟩,
      valid.output_distinct, valid.outputs, valid.occurrences.fresh⟩
  · rintro ⟨satisfied, distinct, outputs, fresh⟩
    exact ⟨List.nodup_nil, distinct, by simp [satisfied.takes_nothing], satisfied.read_length, outputs,
      ⟨by simp [Selection.commit], fun o member => satisfied.present o (List.mem_toFinset.mp member),
        by simp [Selection.commit], fresh, by simp [Selection.commit]⟩, satisfied.consistent, satisfied.checks⟩

/-- A rule whose checks ask nothing of the population: no presence, absence or count. -/
def AsksEquations (rule : RuleInstance T) : Prop := ∀ check ∈ rule.checks, ∃ left right, check = .equal left right

omit [DecidableEq O] in
theorem problem_refines {rule : RuleInstance T} {reads : List O} {earlier later : Configuration T O}
    (refines : A.Refines later.equations earlier.equations) :
    A.Refines ((⟨[], reads, []⟩ : Selection O).problem label rule later)
      ((⟨[], reads, []⟩ : Selection O).problem label rule earlier) := by
  intro σ solved
  simp only [Selection.problem, SubstitutionAction.models_append] at solved ⊢
  exact ⟨⟨⟨refines σ solved.1.1.1, solved.1.1.2⟩, solved.1.2⟩, solved.2⟩

omit [DecidableEq O] in
/-- **A satisfied choice of such a rule holds at every state between two states at which it holds**,
when equations are only added and no atom of the first state comes back once it is gone. -/
theorem satisfied_between {rule : RuleInstance T} (asks : AsksEquations rule) {reads : List O}
    {first middle last : Configuration T O} (toMiddle : A.Refines middle.equations first.equations)
    (toLast : A.Refines last.equations middle.equations)
    (staysGone : ∀ o ∈ first.present, o ∈ last.present → o ∈ middle.present)
    (atFirst : Satisfied A label rule reads first) (atLast : Satisfied A label rule reads last) :
    Satisfied A label rule reads middle := by
  refine ⟨atFirst.takes_nothing, atFirst.read_length,
    fun o member => staysGone o (atFirst.present o member) (atLast.present o member), ?_, ?_⟩
  · obtain ⟨σ, solved⟩ := atLast.consistent
    exact ⟨σ, problem_refines toLast σ solved⟩
  · intro check member σ solved
    obtain ⟨left, right, rfl⟩ := asks check member
    exact atFirst.checks _ member σ (problem_refines toMiddle σ solved)

/-! ## Runs of installed rules -/

section Runs

variable {decode : T → Option (StandingRuleRows.Definition T)} {index : Configuration T O →
  ConditionalSchedule.Firing T O → O → Prop}

/-- What a later state of a run keeps: the equations, the identities used, and that nothing returns. -/
structure Later (earlier later : State T O) : Prop where
  refines : A.Refines later.world.equations earlier.world.equations
  born : earlier.born ⊆ later.born
  staysGone : ∀ o ∈ later.world.present, o ∈ earlier.born → o ∈ earlier.world.present
  present_born : later.world.present ⊆ later.born

theorem later_firing {state : State T O} (inside : state.world.present ⊆ state.born)
    {firing : ConditionalSchedule.Firing T O} (valid : firing.2.Valid A label firing.1 state.world)
    (fresh : Disjoint firing.2.made.toFinset state.born) (history : List (PropagationHistory.Key O O)) :
    Later (A := A) state (advance label index state firing history) := by
  have result : ∀ o, o ∈ (firing.2.result label firing.1 state.world).present ↔
      (o ∈ state.world.present ∧ o ∉ firing.2.taken) ∨ o ∈ firing.2.made := by
    intro o
    simp [Selection.result, Selection.commit, mem_fire]
  refine ⟨valid.refines, Finset.subset_union_left, ?_, ?_⟩
  · intro o present old
    rcases (result o).mp present with ⟨here, _⟩ | made
    · exact here
    · exact absurd old (Finset.disjoint_left.mp fresh (List.mem_toFinset.mpr made))
  · intro o present
    rcases (result o).mp present with ⟨here, _⟩ | made
    · exact Finset.mem_union_left _ (inside here)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr made)

theorem later_next {state : State T O} (inside : state.world.present ⊆ state.born) {event : Label T O}
    (allowed : Allowed A label decode state event) : Later (A := A) state (next label decode index state event) := by
  have still : Later (A := A) state state := ⟨A.refines_refl _, Finset.Subset.refl _, fun _ here _ => here, inside⟩
  cases event with
  | env firing => exact later_firing inside allowed.1 allowed.2 _
  | run installation picked =>
      obtain ⟨definition, decoded, _, valid, fresh, _⟩ := allowed
      simp only [next, decoded]
      exact later_firing (firing := (_, _)) inside valid fresh _
  | sleep installation => exact ⟨still.refines, still.born, still.staysGone, still.present_born⟩
  | idle => exact still

theorem later_of_le (run : Liveness.Run (system A label decode index))
    (inside : (run.state 0).world.present ⊆ (run.state 0).born) :
    ∀ {i j : ℕ}, i ≤ j → Later (A := A) (run.state i) (run.state j) := by
  have insideAll : ∀ n, (run.state n).world.present ⊆ (run.state n).born := by
    intro n
    induction n with
    | zero => exact inside
    | succ n ih =>
        rw [run.step n]
        exact (later_next ih (run.allowed n)).present_born
  intro i j order
  induction order with
  | refl => exact ⟨A.refines_refl _, Finset.Subset.refl _, fun _ here _ => here, insideAll i⟩
  | @step j _ ih =>
      have one := later_next (A := A) (index := index) (insideAll j) (run.allowed j)
      rw [show Nat.succ j = j + 1 from rfl, run.step j]
      exact ⟨A.refines_trans one.refines ih.refines, ih.born.trans one.born,
        fun o present old => ih.staysGone o (one.staysGone o present (ih.born old)) old, one.present_born⟩

/-- The choices of an installed rule that fire at each time. -/
def firedIn (run : Liveness.Run (system A label decode index)) (installation : O) (n : ℕ) (reads : List O) : Prop :=
  ∃ picked, run.label n = .run installation picked ∧ picked.taken = [] ∧ picked.read = reads

/-- The choices of an installed rule that hold at each time. -/
def holdsIn (run : Liveness.Run (system A label decode index)) (installation : O) (body : RuleInstance T) (n : ℕ)
    (reads : List O) : Prop :=
  Satisfied A label (StandingRuleRows.rule label installation body) (installation :: reads) (run.state n).world

/-- The history of the run holds exactly the choices that fired. -/
theorem history_iff_ever (run : Liveness.Run (system A label decode index)) (empty : (run.state 0).history = [])
    {installation : O} {definition : StandingRuleRows.Definition T}
    (decoded : decode (label installation) = some definition) (once : definition.mode = .perSelection)
    (n : ℕ) (reads : List O) :
    (⟨installation, reads⟩ : PropagationHistory.Key O O) ∈ (run.state n).history ↔
      Ever (firedIn run installation) n reads := by
  induction n with
  | zero => simp [empty, Ever]
  | succ n ih =>
      have split : Ever (firedIn run installation) (n + 1) reads ↔
          Ever (firedIn run installation) n reads ∨ firedIn run installation n reads := by
        constructor
        · rintro ⟨m, before, fires⟩
          rcases Nat.lt_or_ge m n with earlier | last
          · exact Or.inl ⟨m, earlier, fires⟩
          · obtain rfl : m = n := by omega
            exact Or.inr fires
        · rintro (⟨m, before, fires⟩ | fires)
          · exact ⟨m, by omega, fires⟩
          · exact ⟨n, by omega, fires⟩
      rw [split, ← ih, run.step n]
      change _ ∈ (next label decode index (run.state n) (run.label n)).history ↔ _
      cases event : run.label n with
      | env firing => simp [next, advance, baseNext, firedIn, event]
      | sleep other => simp [next, firedIn, event]
      | idle => simp [next, firedIn, event]
      | run other picked =>
          have allowed : Allowed A label decode (run.state n) (.run other picked) := event ▸ run.allowed n
          obtain ⟨theirs, otherDecoded, _⟩ := allowed
          simp only [next, otherDecoded, advance, baseNext, StandingRuleRows.record, PropagationHistory.record]
          by_cases same : other = installation
          · subst other
            obtain rfl : definition = theirs := Option.some.inj (decoded.symm.trans otherDecoded)
            by_cases readOnly : picked.taken = []
            · have tracked : (StandingRuleRows.event installation definition.mode picked).tracked = true :=
                (PropagationHistory.tracked_iff _).mpr ⟨by simp [StandingRuleRows.event, once], readOnly⟩
              rw [ite_eq_left tracked, List.mem_cons]
              have keys : (⟨installation, reads⟩ : PropagationHistory.Key O O) =
                  (StandingRuleRows.event installation definition.mode picked).key ↔ picked.read = reads := by
                simp [PropagationHistory.Event.key, StandingRuleRows.event, eq_comm]
              rw [keys, or_comm]
              simp [firedIn, event, readOnly]
            · have untracked : (StandingRuleRows.event installation definition.mode picked).tracked = false :=
                PropagationHistory.consuming_untracked readOnly
              rw [ite_eq_right (by simp [untracked])]
              simp [firedIn, event, readOnly]
          · have notFired : ¬ firedIn run installation n reads := by
              rintro ⟨chosen, label', _⟩
              rw [event] at label'
              exact same (Label.run.inj label').1
            rw [or_iff_left notFired]
            split
            · rw [List.mem_cons, or_iff_right]
              intro keyed
              exact same (congrArg PropagationHistory.Key.installation keyed).symm
            · rfl

theorem fired_holds (run : Liveness.Run (system A label decode index)) {installation : O}
    {definition : StandingRuleRows.Definition T} (decoded : decode (label installation) = some definition)
    (n : ℕ) (reads : List O) (fires : firedIn run installation n reads) :
    holdsIn run installation definition.body n reads := by
  obtain ⟨picked, event, readOnly, rfl⟩ := fires
  have allowed := run.allowed n
  rw [event] at allowed
  obtain ⟨theirs, otherDecoded, _, valid, _, _⟩ := allowed
  obtain rfl : definition = theirs := Option.some.inj (decoded.symm.trans otherDecoded)
  exact ((valid_iff_satisfied (picked := StandingRuleRows.selection installation picked) readOnly).mp valid).1

theorem holds_between (run : Liveness.Run (system A label decode index))
    (inside : (run.state 0).world.present ⊆ (run.state 0).born) {installation : O} {body : RuleInstance T}
    (asks : AsksEquations body) (reads : List O) (i j l : ℕ) (first : i ≤ j) (second : j ≤ l)
    (atFirst : holdsIn run installation body i reads) (atLast : holdsIn run installation body l reads) :
    holdsIn run installation body j reads := by
  have toMiddle := later_of_le run inside first
  have toLast := later_of_le run inside second
  refine satisfied_between (rule := StandingRuleRows.rule label installation body) asks toMiddle.refines
    toLast.refines (fun o here there => toLast.staysGone o there ?_) atFirst atLast
  exact toMiddle.born ((later_of_le run inside (Nat.zero_le i)).present_born here)

/-- **Forgetting is exact for rules that ask only equations of their atoms**: at every state of a run
that begins without a history, and for all times of looking, a firing of the installed rule is new to
the propagation history exactly when the forgetting memory does not hold its choice. -/
theorem forgetting_is_exact (run : Liveness.Run (system A label decode index))
    (inside : (run.state 0).world.present ⊆ (run.state 0).born) (empty : (run.state 0).history = [])
    {installation : O} {definition : StandingRuleRows.Definition T}
    (decoded : decode (label installation) = some definition) (once : definition.mode = .perSelection)
    (asks : AsksEquations definition.body) (looks : ℕ → Prop) (n : ℕ) {picked : Selection O}
    (readOnly : picked.taken = [])
    (valid : (StandingRuleRows.selection installation picked).Valid A label
      (StandingRuleRows.rule label installation definition.body) (run.state n).world) :
    StandingRuleRows.Fresh installation definition.mode picked (run.state n).history ↔
      ¬ Remembered (holdsIn run installation definition.body) (firedIn run installation) looks n picked.read := by
  have holds : holdsIn run installation definition.body n picked.read :=
    ((valid_iff_satisfied (picked := StandingRuleRows.selection installation picked) readOnly).mp valid).1
  rw [(remembered_iff_ever_iff _).mpr (fun reads i j l => holds_between run inside asks reads i j l) _ looks
    (fun m reads => fired_holds run decoded m reads) n picked.read holds,
    ← history_iff_ever run empty decoded once n picked.read]
  have tracked : (StandingRuleRows.event installation definition.mode picked).tracked = true :=
    (PropagationHistory.tracked_iff _).mpr ⟨by simp [StandingRuleRows.event, once], readOnly⟩
  exact ⟨fun fresh => fresh tracked, fun absent _ => absent⟩

end Runs

end Rules

/-! ## An absence ends and holds again -/

namespace Controls

/-- `rule` is the installed rule, `other` the atom that comes and goes. -/
inductive Datum where
  | rule | seed | other | made
  deriving DecidableEq

/-- Identity 0 is the rule, 1 the seed, 2 the atom that comes and goes; the others are made rows. -/
def label : ℕ → Datum
  | 0 => .rule
  | 1 => .seed
  | 2 => .other
  | _ => .made

/-- Read the seed and make a row; with `absence`, only while `other` is absent. -/
def body (absence : Bool) : RuleInstance Datum :=
  ⟨[], [.seed], [], if absence then [.predicate .none .other] else [], [.made]⟩

def definition (absence : Bool) : StandingRuleRows.Definition Datum := ⟨body absence, .perSelection⟩

def decode (absence : Bool) : Datum → Option (StandingRuleRows.Definition Datum)
  | .rule => some (definition absence)
  | _ => none

abbrev A := GroundAtomEffects.action Datum

def sys (absence : Bool) := system A label (decode absence) (fun _ _ _ => True)

def fires : Label Datum ℕ := .run 0 ⟨[], [1], [3]⟩
def comes : Label Datum ℕ := .env (⟨[], [], [], [], [.other]⟩, ⟨[], [], [2]⟩)
def goes : Label Datum ℕ := .env (⟨[.other], [], [], [], []⟩, ⟨[2], [], []⟩)

def events : ℕ → Label Datum ℕ
  | 0 => fires
  | 1 => comes
  | 2 => goes
  | _ => .idle

def states (absence : Bool) : ℕ → State Datum ℕ
  | 0 => ⟨⟨[], {0, 1}⟩, {0, 1}, [], {0}⟩
  | n + 1 => (sys absence).next (states absence n) (events n)

variable (absence : Bool)

/-- Every equation of the state pairs one label with itself. -/
def Reflexive (world : Configuration Datum ℕ) : Prop := ∀ equation ∈ world.equations, equation.1 = equation.2

theorem reflexive_models {store : EquationStore Datum} (reflexive : ∀ equation ∈ store, equation.1 = equation.2) :
    A.Models () store := reflexive

theorem reflexive_one : Reflexive (states absence 1).world := by
  simp [Reflexive, states, sys, system, next, events, fires, label, decode, definition, advance, baseNext,
    Selection.result, Selection.problem, Selection.equations, StandingRuleRows.selection, StandingRuleRows.rule, body]

theorem reflexive_two : Reflexive (states absence 2).world := by
  intro equation member
  have : equation ∈ (states absence 1).world.equations := by
    simpa [states, sys, system, next, events, comes, advance, baseNext, Selection.result, Selection.problem,
      Selection.equations] using member
  exact reflexive_one absence equation this

theorem reflexive_three : Reflexive (states absence 3).world := by
  intro equation member
  have : equation ∈ (states absence 2).world.equations ∨ equation = (.other, .other) := by
    simpa [states, sys, system, next, events, goes, advance, baseNext, Selection.result, Selection.problem,
      Selection.equations, label] using member
  rcases this with old | rfl
  · exact reflexive_two absence equation old
  · rfl

/-- The choice of the seed holds, with `absence` exactly while `other` is not there. -/
theorem seed_satisfied {world : Configuration Datum ℕ} (reflexive : Reflexive world) (rule : 0 ∈ world.present)
    (seed : 1 ∈ world.present) :
    Satisfied A label (StandingRuleRows.rule label 0 (body absence)) [0, 1] world ↔
      (absence = true → ∀ o ∈ world.present, label o ≠ .other) := by
  have solved : A.Models () ((⟨[], [0, 1], []⟩ : Selection ℕ).problem label
      (StandingRuleRows.rule label 0 (body absence)) world) := by
    apply reflexive_models
    intro equation member
    have : equation ∈ world.equations ∨ equation = (.rule, .rule) ∨ equation = (.seed, .seed) := by
      simpa [Selection.problem, Selection.equations, StandingRuleRows.rule, body, label] using member
    rcases this with old | rfl | rfl
    · exact reflexive equation old
    · rfl
    · rfl
  constructor
  · rintro satisfied rfl o present same
    exact satisfied.checks (.predicate .none .other) (by simp [StandingRuleRows.rule, body]) () solved o present
      same.symm
  · intro absent
    refine ⟨rfl, rfl, by simp [rule, seed], ⟨(), solved⟩, ?_⟩
    intro check member σ _
    obtain ⟨asked, rfl⟩ : absence = true ∧ check = .predicate .none .other := by
      cases absence <;> simp [StandingRuleRows.rule, body] at member ⊢
      exact member
    exact fun o present same => absent asked o present same.symm

theorem seed_valid {world : Configuration Datum ℕ} (reflexive : Reflexive world) (rule : 0 ∈ world.present)
    (seed : 1 ∈ world.present) (absent : absence = true → ∀ o ∈ world.present, label o ≠ .other) {fresh : ℕ}
    (made : label fresh = .made) (unused : fresh ∉ world.present) :
    (StandingRuleRows.selection 0 ⟨[], [1], [fresh]⟩).Valid A label
      (StandingRuleRows.rule label 0 (body absence)) world := by
  refine (valid_iff_satisfied (picked := StandingRuleRows.selection 0 ⟨[], [1], [fresh]⟩) rfl).mpr
    ⟨(seed_satisfied absence reflexive rule seed).mpr absent, by simp [StandingRuleRows.selection],
      by simp [StandingRuleRows.selection, StandingRuleRows.rule, body, made], ?_⟩
  simpa [StandingRuleRows.selection] using unused

theorem comes_valid : Selection.Valid A ⟨[], [], [2]⟩ label ⟨[], [], [], [], [.other]⟩ (states absence 1).world := by
  refine ⟨by simp, by simp, rfl, rfl, rfl, by cases absence <;> decide +kernel, ⟨(), reflexive_models ?_⟩, by simp⟩
  intro equation member
  exact reflexive_one absence equation (by simpa [Selection.problem, Selection.equations] using member)

theorem goes_valid : Selection.Valid A ⟨[2], [], []⟩ label ⟨[.other], [], [], [], []⟩ (states absence 2).world := by
  refine ⟨by simp, by simp, rfl, rfl, rfl, by cases absence <;> decide +kernel, ⟨(), reflexive_models ?_⟩, by simp⟩
  intro equation member
  have : equation ∈ (states absence 2).world.equations ∨ equation = (.other, .other) := by
    simpa [Selection.problem, Selection.equations, label] using member
  rcases this with old | rfl
  · exact reflexive_two absence equation old
  · rfl

/-- **The run**: the rule fires; the other atom comes and goes; nothing more happens. -/
def run : Liveness.Run (sys absence) where
  state := states absence
  label := events
  step := fun _ => rfl
  allowed := by
    intro n
    match n with
    | 0 =>
        refine ⟨definition absence, rfl, rfl, ?_, by cases absence <;> decide +kernel, PropagationHistory.fresh_empty _⟩
        exact seed_valid absence (by intro equation member; cases member) (by cases absence <;> decide +kernel)
          (by cases absence <;> decide +kernel) (fun _ => by cases absence <;> decide +kernel) rfl
          (by cases absence <;> decide +kernel)
    | 1 => exact ⟨comes_valid absence, by cases absence <;> decide +kernel⟩
    | 2 => exact ⟨goes_valid absence, by cases absence <;> decide +kernel⟩
    | _ + 3 => exact trivial

theorem valid_at_three : (StandingRuleRows.selection 0 ⟨[], [1], [4]⟩).Valid A label
    (StandingRuleRows.rule label 0 (body absence)) (states absence 3).world :=
  seed_valid absence (reflexive_three absence) (by cases absence <;> decide +kernel)
    (by cases absence <;> decide +kernel)
    (fun _ => by cases absence <;> decide +kernel) rfl (by cases absence <;> decide +kernel)

theorem ended_at_two : ¬ holdsIn (run true) 0 (body true) 2 [1] := fun holds =>
  (seed_satisfied true (reflexive_two true) (by decide +kernel) (by decide +kernel)).mp holds rfl 2
    (by decide +kernel) rfl

/-- **With the absence the choice holds again, and the two memories disagree**: the propagation history
refuses it, and the memory of what holds lets it fire once the rule has looked in between. -/
theorem absence_fires_again :
    (StandingRuleRows.selection 0 ⟨[], [1], [4]⟩).Valid A label (StandingRuleRows.rule label 0 (body true))
        ((run true).state 3).world ∧
      ¬ StandingRuleRows.Fresh 0 .perSelection ⟨[], [1], [4]⟩ ((run true).state 3).history ∧
      ¬ Remembered (holdsIn (run true) 0 (body true)) (firedIn (run true) 0) (fun _ => True) 3 [1] := by
  refine ⟨valid_at_three true, fun fresh => ?_, fun remembered => ?_⟩
  · exact fresh rfl (by decide +kernel)
  · obtain ⟨m, before, ⟨_, event, _⟩, found⟩ := (remembered_iff 3 [1]).mp remembered
    have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ended_at_two (found 2 (by omega) (by omega) trivial)
    · exact ended_at_two (found 2 (by omega) (by omega) trivial)
    · change goes = _ at event
      cases event

/-- **A coming and going that the rule did not look at is not seen**: with a look at the end only, the
choice is still remembered. -/
theorem unseen_flicker : Remembered (holdsIn (run true) 0 (body true)) (firedIn (run true) 0) (· = 3) 3 [1] := by
  refine (remembered_iff 3 [1]).mpr ⟨0, by omega, ⟨⟨[], [1], [3]⟩, rfl, rfl, rfl⟩, ?_⟩
  rintro j _ _ rfl
  exact ((valid_iff_satisfied (picked := StandingRuleRows.selection 0 ⟨[], [1], [4]⟩) rfl).mp (valid_at_three true)).1

/-- **One run, one state, two answers**: the rule may fire again if it has looked at every state, and may not if
it has looked only now. -/
theorem absence_depends_on_the_looks :
    ¬ Remembered (holdsIn (run true) 0 (body true)) (firedIn (run true) 0) (fun _ => True) 3 [1] ∧
      Remembered (holdsIn (run true) 0 (body true)) (firedIn (run true) 0) (· = 3) 3 [1] :=
  ⟨absence_fires_again.2.2, unseen_flicker⟩

/-- **Without the absence neither memory lets it fire again**, whenever the rule looks. -/
theorem reading_fires_once (looks : ℕ → Prop) :
    ¬ StandingRuleRows.Fresh 0 .perSelection ⟨[], [1], [4]⟩ ((run false).state 3).history ∧
      Remembered (holdsIn (run false) 0 (body false)) (firedIn (run false) 0) looks 3 [1] := by
  have old : ¬ StandingRuleRows.Fresh 0 .perSelection ⟨[], [1], [4]⟩ ((run false).state 3).history :=
    fun fresh => fresh rfl (by decide +kernel)
  refine ⟨old, not_not.mp fun absent => old ?_⟩
  exact (forgetting_is_exact (run false) (by decide +kernel) rfl (definition := definition false) rfl rfl
    (by intro check member; cases member) looks 3 (picked := ⟨[], [1], [4]⟩) rfl (valid_at_three false)).mpr absent

end Controls

#print axioms remembered_iff_ever_iff
#print axioms satisfied_between
#print axioms forgetting_is_exact
#print axioms Controls.absence_fires_again
#print axioms Controls.unseen_flicker
#print axioms remembered_antitone
#print axioms Controls.absence_depends_on_the_looks
#print axioms Controls.reading_fires_once

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.StandingRuleMemory
