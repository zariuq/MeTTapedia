module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Order
public import Mettapedia.Languages.CHR.FinalStates
public import Mettapedia.Languages.CHR.Declared
public import Mettapedia.Languages.CHR.Examples
public import Mettapedia.Languages.CHR.MachineTick

/-!
# Constraint Handling Rules keep the laws of interaction

The steps are those of the refined semantics (`CHR.Step`), each with what it does to the constraint store
(`Acts`, `machine_step_iff`): a firing takes the constraints that its rule removes and reads those that it keeps, a goal
that is told adds one constraint, and every other step leaves the store and the history of firings as they are. The
things are the constraints with their identities, so each is there once, and none ever comes again (`never_again`).

The machine meets the conditions on what steps do (`machine_exact`): a constraint is removed by at most one firing
(`removed_once`); a constraint that is kept stays (`kept_stays`); a rule that lacks one of its heads doesn't fire, and
has removed nothing meanwhile (`waits_for_all_heads`); and two heads of a firing are two constraints, whether they are
removed or kept (`heads_are_apart`). The last one is where CHR and `transform` differ: two reads of a `transform` may be
met by one atom (`WaitingRules.transform_reads_may_share`).

It is not open: the constraint that is active and the order of the rules decide what fires first, and between two
firings the machine works on its goals. But a run that ends has tried everything (`CHR.final_exhausted`). That is all
that the laws on meetings ask for, and so in every run that ends:

* an instance of a rule that applied at some time has fired, or somebody removed one of its heads (`overtaken`);
* the constraints of some names and those of some others, which the rules remove in pairs, meet as often as the smaller
  of the two numbers says (`names_meet`): `gate, item(X) <=> chosen(X)` takes one item for each gate, as long as both
  last (`gates_take_items`). Which item it is stays open, for the partner of the active constraint is any that matches
  (`any_partner`, `either_item`), and no order of the items is an order in which they are taken (`no_order`);
* one who waits for two kinds of constraints gets one of them (`reply_or_cancel`), and the one that is there, if the
  other isn't (`only_the_reply`);
* a rule that removes every constraint of a name serves each once (`name_served`, `jobs_are_done`).

No rule asks that a constraint is absent, but the order of the rules gives a default: the rule for the case that there
is no message is written below the other (`Controls.default_by_order`). In a semantics without this order there is none,
for the second rule applies beside a message too (`Controls.default_applies_too`).

This is the abstract semantics of CHR and not the code of a system. Literature: T. Frühwirth, *Theory and practice of
Constraint Handling Rules*, Journal of Logic Programming 37, 1998; G. J. Duck, P. J. Stuckey, M. García de la Banda and
C. Holzbaur, *The refined operational semantics of Constraint Handling Rules*, ICLP 2004.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.ConstraintHandlingRules

open Interaction
open Mettapedia.Languages
open Mettapedia.Languages.CHR (Program State Occurrence Selection Task Environment Head Goal Constraint RuleOccurrence
  Applicable initial commit occurrences guardsEval)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

/-! ## The steps, with what they do to the store -/

/-- A firing takes the constraints that the rule removes, and reads those that it keeps. What the body tells comes
later, goal by goal. -/
def firing (selection : Selection) : Rule Occurrence := ⟨selection.removed, selection.kept, 0, fun _ => false⟩

/-- A goal that is told adds one constraint. -/
def telling (occurrence : Occurrence) : Rule Occurrence := ⟨0, 0, {occurrence}, fun _ => false⟩

/-- **A step of the machine, with what it does to the store.** -/
def Acts (program : Program) (state : State) (ρ : Rule Occurrence) (state' : State) : Prop :=
  CHR.Step program state state' ∧
    ((∃ constraint, ρ = telling ⟨state.nextId, constraint⟩ ∧
        state'.store = state.store ++ [⟨state.nextId, constraint⟩] ∧ state'.nextId = state.nextId + 1) ∨
      (∃ index rule environment selection active cursor tail, ρ = firing selection ∧
        Applicable program state index rule environment selection ∧
        state' = commit state rule index environment selection active cursor tail) ∨
      (ρ = silent ∧ state'.store = state.store ∧ state'.nextId = state.nextId ∧ state'.history = state.history))

/-- The constraint stores under the refined semantics. -/
def machine (program : Program) : Interaction State Occurrence where
  holds state := state.store
  Step := Acts program

variable {program : Program}

/-- **Its steps are those of the refined semantics.** -/
theorem machine_step_iff {state state' : State} :
    CHR.Step program state state' ↔ ∃ ρ, (machine program).Step state ρ state' := by
  refine ⟨fun step => ?_, fun ⟨_, step⟩ => step.1⟩
  cases step with
  | introduce environment head goals tail constraint tasks running grounded =>
      exact ⟨_, .introduce _ _ _ _ _ _ tasks running grounded, Or.inl ⟨constraint, rfl, rfl, rfl⟩⟩
  | fire active cursor tail occurrence rule environment selection tasks running atCursor atRule matched activeHead fresh
      guarded =>
      exact ⟨_, .fire _ _ _ _ _ _ _ _ tasks running atCursor atRule matched activeHead fresh guarded,
        Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl, ⟨atRule, matched, fresh, guarded⟩, rfl⟩)⟩
  | endGoals environment tail tasks running =>
      exact ⟨_, .endGoals _ _ _ tasks running, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | tellFault environment head goals tail tasks running ungrounded =>
      exact ⟨_, .tellFault _ _ _ _ _ tasks running ungrounded, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | assign environment index expression goals tail result tasks running evaluated compatible =>
      exact ⟨_, .assign _ _ _ _ _ _ _ tasks running evaluated compatible, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | assignFailed environment index expression goals tail result old tasks running evaluated bound different =>
      exact ⟨_, .assignFailed _ _ _ _ _ _ _ _ tasks running evaluated bound different,
        Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | assignFault environment index expression goals tail reason tasks running evaluated =>
      exact ⟨_, .assignFault _ _ _ _ _ _ _ tasks running evaluated, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | fail environment goals tail tasks running =>
      exact ⟨_, .fail _ _ _ _ tasks running, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | missingActive active cursor tail tasks running missing =>
      exact ⟨_, .missingActive _ _ _ _ tasks running missing, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | endScan active cursor tail tasks running finished =>
      exact ⟨_, .endScan _ _ _ _ tasks running finished, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | skip active cursor tail occurrence rule tasks running atCursor atRule unusable =>
      exact ⟨_, .skip _ _ _ _ _ _ tasks running atCursor atRule unusable, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
  | guardFault active cursor tail occurrence rule environment selection reason tasks running atCursor atRule matched
      activeHead fresh fault =>
      exact ⟨_, .guardFault _ _ _ _ _ _ _ _ _ tasks running atCursor atRule matched activeHead fresh fault,
        Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- **Each step does to the store what its rule says.** -/
theorem machine_exact : (machine program).Exact := by
  rintro state ρ state' ⟨_, ⟨constraint, rfl, store, _⟩ |
    ⟨index, rule, environment, selection, active, cursor, tail, rfl, applicable, rfl⟩ | ⟨rfl, store, _⟩⟩
  · refine ⟨⟨Multiset.zero_le _, fun _ _ => rfl⟩, ?_⟩
    change (state'.store : Multiset Occurrence) = (state.store : Multiset Occurrence) - 0 + {_}
    rw [store, tsub_zero]
    rfl
  · have whole : (state.store : Multiset Occurrence) = selection.removed + selection.kept + selection.rest := by
      rw [Multiset.coe_eq_coe.mpr applicable.matched.1, ← Multiset.coe_add, ← Multiset.coe_add,
        add_comm (selection.kept : Multiset Occurrence)]
    refine ⟨⟨?_, fun _ _ => rfl⟩, ?_⟩
    · change (selection.removed : Multiset Occurrence) + selection.kept ≤ (state.store : Multiset Occurrence)
      rw [whole]
      exact Multiset.le_add_right _ _
    · change ((selection.kept ++ selection.rest : List Occurrence) : Multiset Occurrence) =
        (state.store : Multiset Occurrence) - selection.removed + 0
      rw [whole, add_assoc, add_tsub_cancel_left, add_zero]
      rfl
  · refine ⟨⟨Multiset.zero_le _, fun _ _ => rfl⟩, ?_⟩
    change (state'.store : Multiset Occurrence) = (state.store : Multiset Occurrence) - 0 + 0
    rw [store, tsub_zero, add_zero]

theorem run_reaches {state state' : State} {steps : List (Rule Occurrence)}
    (run : (machine program).Run state steps state') : Relation.ReflTransGen (CHR.Step program) state state' := by
  induction run with
  | nil => exact .refl
  | cons step _ ih => exact .head step.1 ih

/-- Every run of the refined semantics is one with what its steps do. -/
theorem reaches_run {state state' : State} (run : Relation.ReflTransGen (CHR.Step program) state state') :
    ∃ steps, (machine program).Run state steps state' := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _⟩
  | head step _ ih =>
      obtain ⟨steps, rest⟩ := ih
      obtain ⟨ρ, first⟩ := machine_step_iff.mp step
      exact ⟨ρ :: steps, .cons first rest⟩

/-! ## Each constraint is there once, and never comes again -/

theorem count_le_one {state : State} (formed : state.WellFormed) (x : Occurrence) :
    ((machine program).holds state).count x ≤ 1 := by
  exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr formed.1.of_map) x

theorem new_identities {state state' : State} {steps : List (Rule Occurrence)}
    (run : (machine program).Run state steps state') :
    ∀ ρ ∈ steps, ∀ x ∈ ρ.make, state.nextId ≤ x.id := by
  induction run with
  | nil => simp
  | @cons s m t ρ steps step _ ih =>
      have later : s.nextId ≤ m.nextId := by
        rcases step.2 with ⟨_, _, _, next⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, next, _⟩
        · omega
        · exact Nat.le_refl _
        · omega
      intro σ member x makes
      rcases List.mem_cons.mp member with rfl | after
      · rcases step.2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨rfl, _⟩
        · rw [Multiset.mem_singleton.mp makes]
        · exact absurd makes (Multiset.notMem_zero _)
        · exact absurd makes (Multiset.notMem_zero _)
      · exact later.trans (ih σ after x makes)

/-- **A constraint never comes again**: whoever is told gets a new identity. -/
theorem never_again {state state' : State} {steps : List (Rule Occurrence)} (formed : state.WellFormed)
    (run : (machine program).Run state steps state') {x : Occurrence} (there : x ∈ state.store) :
    ∀ ρ ∈ steps, x ∉ ρ.make := fun ρ member makes =>
  absurd (new_identities run ρ member x makes) (Nat.not_le.mpr (formed.2 x there))

/-- **A constraint is removed by at most one firing.** -/
theorem removed_once {state state' : State} {steps : List (Rule Occurrence)} (formed : state.WellFormed)
    (run : (machine program).Run state steps state') {x : Occurrence} (there : x ∈ state.store) :
    steps.Pairwise fun ρ ρ' => ¬ (x ∈ ρ.take ∧ x ∈ ρ'.take) := by
  have := (machine_exact.spends (x = ·)).one_taker run (count_le_one formed x)
    fun ρ member makes => never_again formed run there ρ member (makes_eq_iff.mp makes)
  simpa only [takes_eq_iff] using this

/-- **A constraint that a firing keeps stays**, and after one that removes it, none has it any more. -/
theorem kept_stays {state state' : State} {selection : Selection}
    (step : (machine program).Step state (firing selection) state') {x : Occurrence} (kept : x ∈ selection.kept) :
    x ∈ state'.store :=
  Multiset.mem_coe.mp (read_stays machine_exact.finds (machine_exact.leaves _) step (Multiset.mem_coe.mpr kept))

theorem none_after_removal {state state' : State} {steps : List (Rule Occurrence)} (formed : state.WellFormed)
    (run : (machine program).Run state steps state') {x : Occurrence} (there : x ∈ state.store) :
    steps.Pairwise fun ρ ρ' => x ∈ ρ.take → x ∉ ρ'.redex :=
  (machine_exact.spends _).no_use_after_take machine_exact.finds run (count_le_one formed x)
    (never_again formed run there)

/-- **A rule that lacks one of its heads doesn't fire.** Nothing is removed before all heads are there. -/
theorem waits_for_all_heads {state : State} {selection : Selection} {x : Occurrence} (head : x ∈ selection.heads)
    (missing : x ∉ state.store) : ∀ state', ¬ (machine program).Step state (firing selection) state' := by
  refine machine_exact.finds.waits (x := x) ?_ (fun there => missing (Multiset.mem_coe.mp there))
  rcases List.mem_append.mp head with kept | removed
  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr kept))
  · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr removed))

/-- **Two heads of a firing are two constraints**, be they removed or kept. -/
theorem heads_are_apart {state state' : State} (formed : state.WellFormed) {ρ : Rule Occurrence}
    (step : (machine program).Step state ρ state') (x : Occurrence) : ρ.take.count x + ρ.keep.count x ≤ 1 :=
  (machine_exact.findsEach.reads_apart step x).trans (count_le_one formed x)

/-! ## A run that ends -/

/-- **An instance that applies still does after a run that removes none of its heads**, unless its rule removes nothing
and has fired on them meanwhile. -/
theorem still_applies {state state' : State} {steps : List (Rule Occurrence)}
    (run : (machine program).Run state steps state')
    {index : ℕ} {rule : CHR.Rule} {environment : Environment} {selection : Selection}
    (applicable : Applicable program state index rule environment selection)
    (untaken : ∀ ρ ∈ steps, ∀ x ∈ selection.heads, x ∉ ρ.take)
    (unfired : rule.removed = [] → selection.key index ∉ state'.history) :
    ∃ rest, Applicable program state' index rule environment (selection.withRest rest) := by
  have there : (selection.heads : Multiset Occurrence) ≤ (state'.store : Multiset Occurrence) := by
    refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr applicable.matched.2.1.of_map)).mpr fun x member => ?_
    have inside : x ∈ (machine program).holds state :=
      Multiset.mem_coe.mpr (applicable.matched.head_mem (Multiset.mem_coe.mp member))
    exact Multiset.count_pos.mp ((Multiset.count_pos.mpr inside).trans_le
      ((machine_exact.leaves _).stays run fun ρ earlier => untaken ρ earlier x (Multiset.mem_coe.mp member)))
  obtain ⟨others, whole⟩ := Multiset.le_iff_exists_add.mp there
  refine ⟨others.toList, applicable.atRule, applicable.matched.withRest ?_, unfired, applicable.guarded⟩
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_toList]
  exact whole

/-- **Who is overtaken.** An instance of a rule applied at some state of a run that ends. Then a later firing removed
one of its heads; or the rule removes nothing, and has fired on them. So a rule that waits, or one that keeps its heads,
is in nobody's way. -/
theorem overtaken {constraints : List Constraint} {state final : State} {steps : List (Rule Occurrence)}
    (reached : Relation.ReflTransGen (CHR.Step program) (initial constraints) state)
    (run : (machine program).Run state steps final) (done : final.tasks = []) {index : ℕ} {rule : CHR.Rule}
    {environment : Environment} {selection : Selection} (headed : rule.heads ≠ [])
    (applicable : Applicable program state index rule environment selection) :
    (∃ ρ ∈ steps, ∃ x ∈ selection.heads, x ∈ ρ.take) ∨
      (rule.removed = [] ∧ selection.key index ∈ final.history) := by
  by_contra neither
  push Not at neither
  obtain ⟨_, still⟩ := still_applies run applicable neither.1 neither.2
  exact CHR.final_exhausted (reached.trans (run_reaches run)) done headed still

/-- The constraint has one of these names. -/
def Named (names : List String) (x : Occurrence) : Prop := x.constraint.name ∈ names

instance (names : List String) : DecidablePred (Named names) := fun x =>
  inferInstanceAs (Decidable (x.constraint.name ∈ names))

/-- How many constraints of these names the goals tell. -/
def tells (names : List String) : List Goal → ℕ
  | [] => 0
  | .tell head :: goals => (if head.name ∈ names then 1 else 0) + tells names goals
  | _ :: goals => tells names goals

/-- How many constraints of these names the pending goals tell. -/
def owed (names : List String) : List Task → ℕ
  | [] => 0
  | .goals _ goals :: tasks => tells names goals + owed names tasks
  | .scan _ _ :: tasks => owed names tasks

/-- The rules of the program never tell a constraint of these names. -/
def Untold (program : Program) (names : List String) : Prop := ∀ rule ∈ program.rules, tells names rule.body = 0

/-- How many of the constraints have one of these names. -/
def howMany (names : List String) (constraints : List Constraint) : ℕ := constraints.countP fun c => c.name ∈ names

theorem name_of_instance {environment : Environment} {head : Head} {constraint : Constraint}
    (grounded : head.instantiate environment = some constraint) : constraint.name = head.name := by
  simp only [Head.instantiate, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at grounded
  obtain ⟨_, _, rfl⟩ := grounded
  rfl

/-- Whoever doesn't use up an identity makes nothing. -/
theorem makes_nothing {state state' : State} {ρ : Rule Occurrence} (acts : (machine program).Step state ρ state')
    (same : state'.nextId = state.nextId) : ρ.make = 0 := by
  rcases acts.2 with ⟨_, _, _, next⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩ | ⟨rfl, _⟩
  · omega
  · rfl
  · rfl

/-- Whoever uses one up makes the constraint that gets it. -/
theorem makes_told {state state' : State} {ρ : Rule Occurrence} (acts : (machine program).Step state ρ state')
    {x : Occurrence} (next : state'.nextId = state.nextId + 1) (store : state'.store = state.store ++ [x]) :
    ρ.make = {x} := by
  rcases acts.2 with ⟨_, rfl, store', _⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, same, _⟩
  · have := List.append_cancel_left (store.symm.trans store')
    rw [List.cons.inj this |>.1]
    rfl
  · exact absurd next (by simp [commit])
  · omega

/-- **What the goals owe is told**: over a run, as many constraints of some names come as the goals of the first state
tell and those of the last have not told yet, if no rule tells any. -/
theorem told {names : List String} (untold : Untold program names) {state state' : State}
    {steps : List (Rule Occurrence)}
    (run : (machine program).Run state steps state') :
    made (Named names) steps + owed names state'.tasks = owed names state.tasks := by
  induction run with
  | nil => simp
  | @cons s m t ρ steps step _ ih =>
      suffices one : ρ.make.countP (Named names) + owed names m.tasks = owed names s.tasks by
        rw [made_cons]
        omega
      have quiet : m.nextId = s.nextId → owed names m.tasks = owed names s.tasks →
          ρ.make.countP (Named names) + owed names m.tasks = owed names s.tasks := fun next same => by
        rw [makes_nothing step next, same, Multiset.countP_zero, Nat.zero_add]
      cases step.1 with
      | introduce environment head goals tail constraint tasks running grounded =>
          rw [makes_told step rfl rfl, tasks]
          have named : constraint.name = head.name := name_of_instance grounded
          rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero]
          simp only [Named, named, owed, tells]
          omega
      | fire active cursor tail occurrence rule environment selection tasks running atCursor atRule matched activeHead
          fresh guarded =>
          refine quiet rfl ?_
          have none := untold rule (List.mem_of_getElem? atRule)
          rw [tasks]
          simp only [commit, owed, none]
          split <;> simp [owed]
      | endGoals environment tail tasks running => exact quiet rfl (by rw [tasks]; simp [owed, tells])
      | tellFault => exact quiet rfl rfl
      | assign environment index expression goals tail result tasks running evaluated compatible =>
          exact quiet rfl (by rw [tasks]; simp [owed, tells])
      | assignFailed => exact quiet rfl rfl
      | assignFault => exact quiet rfl rfl
      | fail => exact quiet rfl rfl
      | missingActive active cursor tail tasks running missing => exact quiet rfl (by rw [tasks]; simp [owed])
      | endScan active cursor tail tasks running finished => exact quiet rfl (by rw [tasks]; simp [owed])
      | skip active cursor tail occurrence rule tasks running atCursor atRule unusable =>
          exact quiet rfl (by rw [tasks]; simp [owed])
      | guardFault => exact quiet rfl rfl

/-- The initial goals tell the given constraints. -/
theorem owed_initial (names : List String) (constraints : List Constraint) :
    owed names (initial constraints).tasks = howMany names constraints := by
  change tells names (constraints.map (Goal.tell ∘ Constraint.asHead)) + 0 = _
  rw [Nat.add_zero]
  induction constraints with
  | nil => rfl
  | cons constraint rest ih =>
      rw [List.map_cons, howMany, List.countP_cons]
      change (if constraint.name ∈ names then 1 else 0) + tells names _ = _
      rw [ih, Nat.add_comm, howMany]
      simp

/-- In a run that ends, the constraints of these names that come are those that were told at the start. -/
theorem made_all {names : List String} (untold : Untold program names) {constraints : List Constraint} {final : State}
    {steps : List (Rule Occurrence)} (run : (machine program).Run (initial constraints) steps final)
    (done : final.tasks = []) : made (Named names) steps = howMany names constraints := by
  have := told untold run
  rw [done, owed_initial] at this
  simpa [owed] using this

/-- The constraints of these names that a firing removes are as many as the heads of these names that its rule removes.
-/
theorem removed_of_names (names : List String) {environment : Environment} {heads : List Head}
    {selected : List Occurrence}
    (matched : List.Forall₂ (fun head occurrence => head.instantiate environment = some occurrence.constraint)
      heads selected) :
    (selected : Multiset Occurrence).countP (Named names) = heads.countP fun head => head.name ∈ names := by
  induction matched with
  | nil => rfl
  | @cons head occurrence heads selected here _ ih =>
      rw [← Multiset.cons_coe, Multiset.countP_cons, ih, List.countP_cons]
      have named : occurrence.constraint.name = head.name := name_of_instance here
      simp only [Named, named, decide_eq_true_eq]

/-- **Constraints of two kinds meet in pairs.** `M` and `R` are lists of names. Each rule removes as many heads with a
name in `M` as with one in `R`, and tells neither; and wherever one of each is left in the store, a rule applies. Then,
in every run that ends, as many of them are removed as the smaller of the two numbers of constraints that were told, and
the others are left. -/
theorem names_meet {M R : List String} {constraints : List Constraint} {final : State} {steps : List (Rule Occurrence)}
    (run : (machine program).Run (initial constraints) steps final) (done : final.tasks = [])
    (untold : Untold program M) (untold' : Untold program R)
    (balanced : ∀ rule ∈ program.rules, (rule.removed.countP fun head => head.name ∈ M) =
      rule.removed.countP fun head => head.name ∈ R)
    (meet : ∀ x ∈ final.store, Named M x → ∀ y ∈ final.store, Named R y → ∃ index rule environment selection,
      rule.heads ≠ [] ∧ Applicable program final index rule environment selection) :
    taken (Named M) steps = min (howMany M constraints) (howMany R constraints) ∧
      (final.store : Multiset Occurrence).countP (Named M) + taken (Named M) steps = howMany M constraints := by
  have pairs : ∀ ρ ∈ steps, ρ.take.countP (Named M) = ρ.take.countP (Named R) := by
    intro ρ member
    obtain ⟨s, t, step⟩ := run.step_of_mem member
    rcases step.2 with ⟨_, rfl, _⟩ | ⟨index, rule, environment, selection, _, _, _, rfl, applicable, _⟩ | ⟨rfl, _⟩
    · rfl
    · exact (removed_of_names M applicable.matched.2.2.2.1).trans
        ((balanced rule (List.mem_of_getElem? applicable.atRule)).trans
          (removed_of_names R applicable.matched.2.2.2.1).symm)
    · rfl
  have ends : ((machine program).holds final).countP (Named M) = 0 ∨
      ((machine program).holds final).countP (Named R) = 0 := by
    by_contra both
    push Not at both
    obtain ⟨x, there, named⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero both.1)
    obtain ⟨y, there', named'⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero both.2)
    obtain ⟨_, _, _, _, headed, applicable⟩ :=
        meet x (Multiset.mem_coe.mp there) named y (Multiset.mem_coe.mp there') named'
    exact CHR.final_exhausted (run_reaches run) done headed applicable
  have empty : ∀ names, ((machine program).holds (initial constraints)).countP (Named names) = 0 := fun _ => rfl
  have meetings := meetings (machine_exact.spends _) (machine_exact.leaves _) (machine_exact.spends _)
    (machine_exact.leaves _) run pairs ends
  have spent := (machine_exact.spends (Named M)).run run
  have left := (machine_exact.leaves (Named M)).run run
  rw [empty, empty, made_all untold run done, made_all untold' run done, Nat.zero_add, Nat.zero_add] at meetings
  rw [empty, made_all untold run done, Nat.zero_add] at spent left
  exact ⟨meetings, le_antisymm spent left⟩

/-- **Rules that remove every constraint of these names serve each once.** The rules tell none of them, and wherever one
is left, a rule applies. Then, in every run that ends, none is left, and as many were removed as were told. -/
theorem name_served {M : List String} {constraints : List Constraint} {final : State} {steps : List (Rule Occurrence)}
    (run : (machine program).Run (initial constraints) steps final) (done : final.tasks = [])
    (untold : Untold program M) (serves : ∀ x ∈ final.store, Named M x → ∃ index rule environment selection,
      rule.heads ≠ [] ∧ Applicable program final index rule environment selection) :
    (∀ x ∈ final.store, ¬ Named M x) ∧ taken (Named M) steps = howMany M constraints := by
  have none : ∀ x ∈ final.store, ¬ Named M x := fun x there named => by
    obtain ⟨_, _, _, _, headed, applicable⟩ := serves x there named
    exact CHR.final_exhausted (run_reaches run) done headed applicable
  have empty : ((machine program).holds (initial constraints)).countP (Named M) = 0 := rfl
  have last : ((machine program).holds final).countP (Named M) = 0 :=
    Multiset.countP_eq_zero.mpr fun x there => none x (Multiset.mem_coe.mp there)
  have spent := (machine_exact.spends (Named M)).run run
  have left := (machine_exact.leaves (Named M)).run run
  rw [empty, last, made_all untold run done, Nat.zero_add, Nat.zero_add] at spent left
  exact ⟨none, le_antisymm spent left⟩

/-- **Of names that nobody tells no constraint is ever used**: a rule with such a head never fires. -/
theorem never_used {names : List String} {constraints : List Constraint} {state : State}
    {steps : List (Rule Occurrence)}
    (run : (machine program).Run (initial constraints) steps state) (untold : Untold program names)
    (none : howMany names constraints = 0) : ∀ ρ ∈ steps, ∀ x ∈ ρ.redex, ¬ Named names x := by
  have nothing : made (Named names) steps = 0 := by
    have := told untold run
    rw [owed_initial, none] at this
    omega
  exact Spends.unused (fun _ _ => machine_exact.spends _) machine_exact.finds run
    (fun x there => absurd there (Multiset.notMem_zero x)) (made_eq_zero_iff.mp nothing)

/-! ## Which partner -/

/-- **The partner of the active constraint is any that matches**: whichever selection the rule at the cursor matches, it
can fire on it. -/
theorem any_partner {state : State} {active cursor : ℕ} {tail : List Task} {occurrence : RuleOccurrence}
    {rule : CHR.Rule} {environment : Environment} {selection : Selection}
    (tasks : state.tasks = .scan active cursor :: tail) (running : state.status = .running)
    (atCursor : (occurrences program)[cursor]? = some occurrence)
    (applicable : Applicable program state occurrence.rule rule environment selection)
    (activeHead : selection.ActiveAt active occurrence.head) :
    (machine program).Step state (firing selection)
      (commit state rule occurrence.rule environment selection active cursor tail) :=
  ⟨.fire _ _ _ _ _ _ _ _ tasks running atCursor applicable.atRule applicable.matched activeHead applicable.fresh
    applicable.guarded, Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl, applicable, rfl⟩)⟩

/-! ## Rules with two heads -/

/-- **A rule that removes two constraints applies wherever both are there**: two different constraints that its two
heads match, with no guard to refuse them. -/
theorem pair_applies {state : State} (formed : state.WellFormed) {index : ℕ} {rule : CHR.Rule}
    (atRule : program.rules[index]? = some rule) {first second : Head} (kept : rule.kept = [])
    (removed : rule.removed = [first, second]) (guards : rule.guards = []) {x y : Occurrence} (there : x ∈ state.store)
    (there' : y ∈ state.store) (differ : y ≠ x) {environment : Environment}
    (matches_ : first.instantiate environment = some x.constraint)
    (matches' : second.instantiate environment = some y.constraint) (keys : (environment.map Prod.fst).Nodup)
    (known : ∀ entry ∈ environment, entry.1 ∈ rule.variables) :
    Applicable program state index rule environment ⟨[], [x, y], (state.store.erase x).erase y⟩ := by
  have there'' : y ∈ state.store.erase x := (List.mem_erase_of_ne differ).mpr there'
  refine ⟨atRule, ⟨?_, ?_, ?_, ?_, keys, known⟩, fun none => ?_, ?_⟩
  · exact (List.perm_cons_erase there).trans ((List.perm_cons_erase there'').cons _)
  · have ids : ∀ x ∈ state.store, ∀ y ∈ state.store, x.id = y.id → x = y := fun x hx y hy =>
      List.inj_on_of_nodup_map formed.1 hx hy
    simp only [Selection.heads, List.nil_append, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
    exact fun same => differ (ids x there y there' same).symm
  · rw [kept]
    exact .nil
  · rw [removed]
    exact .cons matches_ (.cons matches' .nil)
  · rw [removed] at none
    cases none
  · rw [guards]
    rfl

/-- **A rule that removes one constraint applies wherever it is there.** -/
theorem single_applies {state : State} {index : ℕ} {rule : CHR.Rule} (atRule : program.rules[index]? = some rule)
    {head : Head} (kept : rule.kept = []) (removed : rule.removed = [head]) (guards : rule.guards = []) {x : Occurrence}
    (there : x ∈ state.store) {environment : Environment} (matches_ : head.instantiate environment = some x.constraint)
    (keys : (environment.map Prod.fst).Nodup) (known : ∀ entry ∈ environment, entry.1 ∈ rule.variables) :
    Applicable program state index rule environment ⟨[], [x], state.store.erase x⟩ := by
  refine ⟨atRule, ⟨List.perm_cons_erase there, by simp [Selection.heads], ?_, ?_, keys, known⟩, fun none => ?_, ?_⟩
  · rw [kept]
    exact .nil
  · rw [removed]
    exact .cons matches_ .nil
  · rw [removed] at none
    cases none
  · rw [guards]
    rfl

/-- A constraint of a name that is declared with one arity only has as many arguments. -/
theorem arguments_of {name : String} {arity : ℕ} (only : ∀ d ∈ program.declarations, d.name = name → d.arity = arity)
    {constraint : Constraint} (declared : CHR.Declared program constraint.name constraint.arguments.length)
    (named : constraint.name = name) : constraint.arguments.length = arity := by
  obtain ⟨declaration, member, name', arity'⟩ := declared
  rw [← arity']
  exact only declaration member (name'.trans named)

theorem without_arguments {name : String} (only : ∀ d ∈ program.declarations, d.name = name → d.arity = 0)
    {constraint : Constraint} (declared : CHR.Declared program constraint.name constraint.arguments.length)
    (named : constraint.name = name) : constraint = ⟨name, []⟩ := by
  have length := arguments_of only declared named
  rcases constraint with ⟨name', arguments⟩
  simp only at named length
  rw [named, List.eq_nil_of_length_eq_zero length]

theorem with_one_argument {name : String} (only : ∀ d ∈ program.declarations, d.name = name → d.arity = 1)
    {constraint : Constraint} (declared : CHR.Declared program constraint.name constraint.arguments.length)
    (named : constraint.name = name) : ∃ value, constraint = ⟨name, [value]⟩ := by
  have length := arguments_of only declared named
  rcases constraint with ⟨name', arguments⟩
  simp only at named length
  obtain ⟨value, single⟩ := List.length_eq_one_iff.mp length
  exact ⟨value, by rw [named, single]⟩

/-- In a run from declared constraints every constraint in the store is declared, if each rule tells only such. -/
theorem all_declared (bodies : CHR.BodiesDeclared program) {constraints : List Constraint}
    (seeds : ∀ constraint ∈ constraints, CHR.Declared program constraint.name constraint.arguments.length)
    {state : State} {steps : List (Rule Occurrence)}
    (run : (machine program).Run (initial constraints) steps state) :
    ∀ x ∈ state.store, CHR.Declared program x.constraint.name x.constraint.arguments.length :=
  (CHR.steps_declared bodies (run_reaches run) (CHR.initial_declared program constraints seeds)).store

/-! ## Gates and items -/

/-- `gate, item(X) <=> chosen(X)`. -/
abbrev gates : Program := CHR.Examples.partnerChoice

/-- The rule applies to every gate and every item in the store. -/
theorem gate_and_item {state : State} (formed : state.WellFormed) {gate item : Occurrence} {value : CHR.Value}
    (there : gate ∈ state.store) (there' : item ∈ state.store) (isGate : gate.constraint = ⟨"gate", []⟩)
    (isItem : item.constraint = ⟨"item", [value]⟩) :
    ∃ rule, rule.heads ≠ [] ∧
      Applicable gates state 0 rule [(0, value)] ⟨[], [gate, item], (state.store.erase gate).erase item⟩ := by
  refine ⟨_, ?_, pair_applies formed rfl rfl rfl rfl there there' ?_ ?_ ?_ ?_ ?_⟩
  · simp [CHR.Rule.heads]
  · intro same
    have := congrArg (fun x : Occurrence => x.constraint.name) same
    simp [isGate, isItem] at this
  · rw [isGate]
    rfl
  · rw [isItem]
    simp [Head.instantiate, CHR.Examples.h, CHR.Examples.v, CHR.Term.instantiate, CHR.lookup]
  · simp
  · simp [CHR.Rule.variables, CHR.Rule.heads, CHR.Head.variables, CHR.Term.variables, CHR.Examples.h, CHR.Examples.v]

/-- **Which item a gate takes is open**: while the gate is active, each item in the store can be the one. -/
theorem either_item {state : State} (formed : state.WellFormed) {gate item : Occurrence} {value : CHR.Value}
    (there : gate ∈ state.store) (there' : item ∈ state.store) (isGate : gate.constraint = ⟨"gate", []⟩)
    (isItem : item.constraint = ⟨"item", [value]⟩) {tail : List Task} (tasks : state.tasks = .scan gate.id 0 :: tail)
    (running : state.status = .running) :
    ∃ ρ state', ρ.take = {gate, item} ∧ (machine gates).Step state ρ state' := by
  obtain ⟨rule, _, applicable⟩ := gate_and_item formed there there' isGate isItem
  exact ⟨_, _, rfl, any_partner (occurrence := ⟨0, 0⟩) tasks running rfl applicable ⟨gate, rfl, rfl⟩⟩

/-- **The items are in no order.** Where a gate is active and two items are there, they aren't taken in order, whatever
line one makes of a store. -/
theorem no_order {state : State} (formed : state.WellFormed) {gate item item' : Occurrence} {value value' : CHR.Value}
    (differ : item ≠ item') (there : gate ∈ state.store) (there' : item ∈ state.store) (there'' : item' ∈ state.store)
    (isGate : gate.constraint = ⟨"gate", []⟩) (isItem : item.constraint = ⟨"item", [value]⟩)
    (isItem' : item'.constraint = ⟨"item", [value']⟩) {tail : List Task} (tasks : state.tasks = .scan gate.id 0 :: tail)
    (running : state.status = .running) {line : State → List Occurrence}
    (inLine : ∀ state, (state.store : Multiset Occurrence).countP (Named ["item"]) =
      (line state).countP (Named ["item"])) : ¬ (machine gates).InOrder line (Named ["item"]) := by
  intro order
  obtain ⟨ρ, _, takes, step⟩ := either_item formed there there' isGate isItem tasks running
  obtain ⟨σ, _, takes', step'⟩ := either_item formed there there'' isGate isItem' tasks running
  have named : Named ["item"] item := by simp [Named, isItem]
  have named' : Named ["item"] item' := by simp [Named, isItem']
  obtain ⟨x, isNamed, here, here'⟩ := order.both_take_the_oldest inLine machine_exact.finds step step'
    ⟨item, by simp [takes], named⟩ ⟨item', by simp [takes'], named'⟩
  have other : x ≠ gate := by
    rintro rfl
    simp [Named, isGate] at isNamed
  simp only [takes, takes', Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, other, false_or]
    at here here'
  exact differ (here.symm.trans here')

/-- **Gates take items.** In every run that ends as many items are taken as there are gates, as long as both last, and
the other items are left. With one item and two gates exactly one gate gets it; with two items and one gate, it gets one
and the other stays. -/
theorem gates_take_items {constraints : List Constraint} {final : State} {steps : List (Rule Occurrence)}
    (run : (machine gates).Run (initial constraints) steps final) (done : final.tasks = [])
    (seeds : ∀ constraint ∈ constraints, CHR.Declared gates constraint.name constraint.arguments.length) :
    taken (Named ["item"]) steps = min (howMany ["item"] constraints) (howMany ["gate"] constraints) ∧
      (final.store : Multiset Occurrence).countP (Named ["item"]) + taken (Named ["item"]) steps =
        howMany ["item"] constraints := by
  have formed : final.WellFormed := (CHR.run_watched (run_reaches run)).1
  have only : ∀ rule ∈ gates.rules, rule = ⟨"pick", [], [⟨"gate", []⟩, ⟨"item", [.var 0]⟩], [],
      [.tell ⟨"chosen", [.var 0]⟩]⟩ := fun rule member => List.mem_singleton.mp member
  have bodies : CHR.BodiesDeclared gates := by
    intro index rule atRule head tells
    rw [only rule (List.mem_of_getElem? atRule)] at tells
    cases List.mem_singleton.mp tells
    exact ⟨⟨"chosen", 1⟩, by simp [CHR.Examples.partnerChoice], rfl, rfl⟩
  have declared := all_declared bodies seeds run
  refine names_meet run done (fun rule member => ?_) (fun rule member => ?_) (fun rule member => ?_)
    fun x there named y there' named' => ?_
  · rw [only rule member]
    simp [tells]
  · rw [only rule member]
    simp [tells]
  · rw [only rule member]
    simp
  · have isGate := without_arguments (by simp [CHR.Examples.partnerChoice]) (declared y there')
      (List.mem_singleton.mp named')
    obtain ⟨value, isItem⟩ :=
      with_one_argument (by simp [CHR.Examples.partnerChoice]) (declared x there) (List.mem_singleton.mp named)
    obtain ⟨rule, headed, applicable⟩ := gate_and_item formed there' there isGate isItem
    exact ⟨0, rule, _, _, headed, applicable⟩

/-! ## A reply and a cancellation -/

open CHR.Examples (h v)

/-- `waiting, reply(X) <=> got(X)` and `waiting, cancel <=> cancelled`. -/
def waiter : Program :=
  ⟨[⟨"waiting", 0⟩, ⟨"reply", 1⟩, ⟨"cancel", 0⟩, ⟨"got", 1⟩, ⟨"cancelled", 0⟩],
    [⟨"answer", [], [h "waiting" [], h "reply" [v 0]], [], [.tell (h "got" [v 0])]⟩,
      ⟨"cancel", [], [h "waiting" [], h "cancel" []], [], [.tell (h "cancelled" [])]⟩]⟩

theorem waiter_rules {rule : CHR.Rule} (member : rule ∈ waiter.rules) :
    rule = ⟨"answer", [], [h "waiting" [], h "reply" [v 0]], [], [.tell (h "got" [v 0])]⟩ ∨
      rule = ⟨"cancel", [], [h "waiting" [], h "cancel" []], [], [.tell (h "cancelled" [])]⟩ := by
  simpa [waiter] using member

/-- **A reply or a cancellation, never both**: in every run that ends as many replies and cancellations are taken,
together, as there are of those who wait, as long as both last. With one who waits, a reply and a cancellation, exactly
one of the two is taken, and the other is left. -/
theorem reply_or_cancel {constraints : List Constraint} {final : State} {steps : List (Rule Occurrence)}
    (run : (machine waiter).Run (initial constraints) steps final) (done : final.tasks = [])
    (seeds : ∀ constraint ∈ constraints, CHR.Declared waiter constraint.name constraint.arguments.length) :
    taken (Named ["reply", "cancel"]) steps =
        min (howMany ["reply", "cancel"] constraints) (howMany ["waiting"] constraints) ∧
      (final.store : Multiset Occurrence).countP (Named ["reply", "cancel"]) + taken (Named ["reply", "cancel"]) steps =
        howMany ["reply", "cancel"] constraints := by
  have formed : final.WellFormed := (CHR.run_watched (run_reaches run)).1
  have bodies : CHR.BodiesDeclared waiter := by
    intro index rule atRule head tells
    rcases waiter_rules (List.mem_of_getElem? atRule) with rfl | rfl <;> cases List.mem_singleton.mp tells
    · exact ⟨⟨"got", 1⟩, by simp [waiter], rfl, rfl⟩
    · exact ⟨⟨"cancelled", 0⟩, by simp [waiter], rfl, rfl⟩
  have declared := all_declared bodies seeds run
  refine names_meet run done (fun rule member => ?_) (fun rule member => ?_) (fun rule member => ?_)
    fun x there named y there' named' => ?_
  · rcases waiter_rules member with rfl | rfl <;> simp [tells, h]
  · rcases waiter_rules member with rfl | rfl <;> simp [tells, h]
  · rcases waiter_rules member with rfl | rfl <;> simp [h]
  · have waits := without_arguments (by simp [waiter]) (declared y there') (List.mem_singleton.mp named')
    have which : x.constraint.name = "reply" ∨ x.constraint.name = "cancel" := by simpa [Named] using named
    have differ : x ≠ y := by
      rintro rfl
      rw [waits] at which
      simp at which
    rcases which with isReply | isCancel
    · obtain ⟨value, isReply⟩ := with_one_argument (by simp [waiter]) (declared x there) isReply
      refine ⟨0, _, [(0, value)], _, ?_, pair_applies formed rfl rfl rfl rfl there' there differ ?_ ?_ ?_ ?_⟩
      · simp [CHR.Rule.heads]
      · rw [waits]
        rfl
      · rw [isReply]
        simp [Head.instantiate, h, v, CHR.Term.instantiate, CHR.lookup]
      · simp
      · simp [CHR.Rule.variables, CHR.Rule.heads, CHR.Head.variables, CHR.Term.variables, h, v]
    · have isCancel := without_arguments (by simp [waiter]) (declared x there) isCancel
      refine ⟨1, _, [], _, ?_, pair_applies formed rfl rfl rfl rfl there' there differ ?_ ?_ ?_ ?_⟩
      · simp [CHR.Rule.heads]
      · rw [waits]
        rfl
      · rw [isCancel]
        rfl
      · simp
      · simp

/-- **The one that is there**: if nobody cancels, whoever waits gets the replies, and no cancellation is ever taken. -/
theorem only_the_reply {constraints : List Constraint} {final : State} {steps : List (Rule Occurrence)}
    (run : (machine waiter).Run (initial constraints) steps final) (done : final.tasks = [])
    (seeds : ∀ constraint ∈ constraints, CHR.Declared waiter constraint.name constraint.arguments.length)
    (nobody : howMany ["cancel"] constraints = 0) :
    taken (Named ["reply"]) steps = min (howMany ["reply"] constraints) (howMany ["waiting"] constraints) ∧
      ∀ ρ ∈ steps, ∀ x ∈ ρ.redex, ¬ Named ["cancel"] x := by
  have never := never_used run (names := ["cancel"]) (fun rule member => by
    rcases waiter_rules member with rfl | rfl <;> simp [tells, h]) nobody
  refine ⟨?_, never⟩
  have same : taken (Named ["reply"]) steps = taken (Named ["reply", "cancel"]) steps := by
    unfold taken
    refine congrArg List.sum (List.map_congr_left fun ρ member => Multiset.countP_congr rfl fun x inside => ?_)
    have := never ρ member x (Multiset.mem_of_le (Rule.take_le_redex ρ) inside)
    simp only [Named, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    simp [this]
  have both : howMany ["reply", "cancel"] constraints = howMany ["reply"] constraints := by
    unfold howMany at nobody ⊢
    refine List.countP_congr fun c member => ?_
    have := List.countP_eq_zero.mp nobody c member
    simp only [List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at this ⊢
    simp [this]
  rw [same, (reply_or_cancel run done seeds).1, both]

/-! ## A rule that serves -/

/-- `job(X) <=> done(X)`. -/
def server : Program := ⟨[⟨"job", 1⟩, ⟨"done", 1⟩], [⟨"serve", [], [h "job" [v 0]], [], [.tell (h "done" [v 0])]⟩]⟩

/-- **Every job is done, each once.** -/
theorem jobs_are_done {constraints : List Constraint} {final : State} {steps : List (Rule Occurrence)}
    (run : (machine server).Run (initial constraints) steps final) (done : final.tasks = [])
    (seeds : ∀ constraint ∈ constraints, CHR.Declared server constraint.name constraint.arguments.length) :
    (∀ x ∈ final.store, ¬ Named ["job"] x) ∧ taken (Named ["job"]) steps = howMany ["job"] constraints := by
  have only : ∀ rule ∈ server.rules, rule = ⟨"serve", [], [h "job" [v 0]], [], [.tell (h "done" [v 0])]⟩ :=
    fun rule member => List.mem_singleton.mp member
  have bodies : CHR.BodiesDeclared server := by
    intro index rule atRule head tells
    rw [only rule (List.mem_of_getElem? atRule)] at tells
    cases List.mem_singleton.mp tells
    exact ⟨⟨"done", 1⟩, by simp [server], rfl, rfl⟩
  have declared := all_declared bodies seeds run
  refine name_served run done (fun rule member => ?_) fun x there named => ?_
  · rw [only rule member]
    simp [tells, h]
  · obtain ⟨value, isJob⟩ := with_one_argument (by simp [server]) (declared x there) (List.mem_singleton.mp named)
    refine ⟨0, _, [(0, value)], _, ?_, single_applies rfl rfl rfl rfl there ?_ ?_ ?_⟩
    · simp [CHR.Rule.heads]
    · rw [isJob]
      simp [Head.instantiate, h, v, CHR.Term.instantiate, CHR.lookup]
    · simp
    · simp [CHR.Rule.variables, CHR.Rule.heads, CHR.Head.variables, CHR.Term.variables, h, v]

/-! ## Runs that end

The laws above speak of runs that end. Here are some: the library's machine follows the relation
(`CHR.Machine.advance_refines`), and the kernel evaluates it. -/

/-- Where the machine has no task left and nothing went wrong, a run of the semantics ends. -/
theorem run_that_ends (program : Program) (constraints : List Constraint) (budget : ℕ)
    (completed : (CHR.Machine.advance (CHR.Machine.table program) budget
      (CHR.Machine.start (constraints.map Constraint.asHead))).tasks = [])
    (running : (CHR.Machine.advance (CHR.Machine.table program) budget
      (CHR.Machine.start (constraints.map Constraint.asHead))).status = .running) :
    ∃ steps final, (machine program).Run (initial constraints) steps final ∧ final.tasks = [] := by
  obtain ⟨final, run, simulates, _⟩ := CHR.Machine.advance_refines program constraints budget
  obtain ⟨steps, run⟩ := reaches_run run
  refine ⟨steps, final, run, ?_⟩
  have tasks := simulates.tasks running
  rw [completed] at tasks
  exact List.forall₂_nil_left_iff.mp tasks

/-- The same, with what the store holds at the end. -/
theorem run_that_leaves (program : Program) (constraints : List Constraint) (budget : ℕ) (left : List Constraint)
    (completed : (CHR.Machine.advance (CHR.Machine.table program) budget
      (CHR.Machine.start (constraints.map Constraint.asHead))).tasks = [])
    (running : (CHR.Machine.advance (CHR.Machine.table program) budget
      (CHR.Machine.start (constraints.map Constraint.asHead))).status = .running)
    (holds : ((CHR.Machine.contents (CHR.Machine.advance (CHR.Machine.table program) budget
      (CHR.Machine.start (constraints.map Constraint.asHead))).store).map (·.constraint)).Perm left) :
    ∃ steps final, (machine program).Run (initial constraints) steps final ∧ final.tasks = [] ∧
      (final.store.map (·.constraint)).Perm left := by
  obtain ⟨final, run, simulates, _⟩ := CHR.Machine.advance_refines program constraints budget
  obtain ⟨steps, run⟩ := reaches_run run
  refine ⟨steps, final, run, ?_, (simulates.store.map _).trans holds⟩
  have tasks := simulates.tasks running
  rw [completed] at tasks
  exact List.forall₂_nil_left_iff.mp tasks

namespace Controls

open CHR.Examples (fact)

def gate : Constraint := fact "gate" []
def item (n : ℤ) : Constraint := fact "item" [.integer n]
def waiting : Constraint := fact "waiting" []
def reply (n : ℤ) : Constraint := fact "reply" [.integer n]
def cancel : Constraint := fact "cancel" []
def job (n : ℤ) : Constraint := fact "job" [.integer n]

/-- **Two gates and one item**: a run ends, and one gate has the item. **One gate and two items**: a run ends, the gate
has one and the other is left. -/
theorem gates_and_items :
    (∃ steps final, (machine gates).Run (initial [item 1, gate, gate]) steps final ∧ final.tasks = [] ∧
      taken (Named ["item"]) steps = 1 ∧ (final.store : Multiset Occurrence).countP (Named ["item"]) = 0) ∧
    ∃ steps final, (machine gates).Run (initial [item 1, item 2, gate]) steps final ∧ final.tasks = [] ∧
      taken (Named ["item"]) steps = 1 ∧ (final.store : Multiset Occurrence).countP (Named ["item"]) = 1 := by
  have declared : ∀ constraints : List Constraint, (∀ c ∈ constraints, c = gate ∨ ∃ n, c = item n) →
      ∀ c ∈ constraints, CHR.Declared gates c.name c.arguments.length := by
    intro constraints known c member
    rcases known c member with rfl | ⟨n, rfl⟩
    · exact ⟨⟨"gate", 0⟩, by simp [CHR.Examples.partnerChoice], rfl, rfl⟩
    · exact ⟨⟨"item", 1⟩, by simp [CHR.Examples.partnerChoice], rfl, rfl⟩
  constructor
  · obtain ⟨steps, final, run, done⟩ :=
      run_that_ends gates [item 1, gate, gate] 100 (by decide +kernel) (by decide +kernel)
    have law := gates_take_items run done (declared _ (by simp))
    have items : howMany ["item"] [item 1, gate, gate] = 1 := by decide +kernel
    have gates_ : howMany ["gate"] [item 1, gate, gate] = 2 := by decide +kernel
    rw [items, gates_] at law
    exact ⟨steps, final, run, done, by omega, by omega⟩
  · obtain ⟨steps, final, run, done⟩ :=
      run_that_ends gates [item 1, item 2, gate] 100 (by decide +kernel) (by decide +kernel)
    have law := gates_take_items run done (declared _ (by simp))
    have items : howMany ["item"] [item 1, item 2, gate] = 2 := by decide +kernel
    have gates_ : howMany ["gate"] [item 1, item 2, gate] = 1 := by decide +kernel
    rw [items, gates_] at law
    exact ⟨steps, final, run, done, by omega, by omega⟩

/-- **One who waits, a reply and a cancellation**: a run ends, and one of the two is taken, the other left. -/
theorem one_answer : ∃ steps final, (machine waiter).Run (initial [reply 1, cancel, waiting]) steps final ∧
    final.tasks = [] ∧ taken (Named ["reply", "cancel"]) steps = 1 ∧
      (final.store : Multiset Occurrence).countP (Named ["reply", "cancel"]) = 1 := by
  obtain ⟨steps, final, run, done⟩ :=
    run_that_ends waiter [reply 1, cancel, waiting] 100 (by decide +kernel) (by decide +kernel)
  have law := reply_or_cancel run done (by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨⟨"reply", 1⟩, by simp [waiter], rfl, rfl⟩
    · exact ⟨⟨"cancel", 0⟩, by simp [waiter], rfl, rfl⟩
    · exact ⟨⟨"waiting", 0⟩, by simp [waiter], rfl, rfl⟩)
  have answers : howMany ["reply", "cancel"] [reply 1, cancel, waiting] = 2 := by decide +kernel
  have waits : howMany ["waiting"] [reply 1, cancel, waiting] = 1 := by decide +kernel
  rw [answers, waits] at law
  exact ⟨steps, final, run, done, by omega, by omega⟩

/-- **Two jobs**: a run ends, and both are done. -/
theorem two_jobs : ∃ steps final, (machine server).Run (initial [job 1, job 2]) steps final ∧ final.tasks = [] ∧
    taken (Named ["job"]) steps = 2 := by
  obtain ⟨steps, final, run, done⟩ := run_that_ends server [job 1, job 2] 100 (by decide +kernel) (by decide +kernel)
  have law := jobs_are_done run done (by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨⟨"job", 1⟩, by simp [server], rfl, rfl⟩)
  exact ⟨steps, final, run, done, law.2.trans (by decide +kernel)⟩

/-- `asks, message(X) <=> got(X)`, and below it `asks <=> nothing`. -/
def orNothing : Program :=
  ⟨[⟨"asks", 0⟩, ⟨"message", 1⟩, ⟨"got", 1⟩, ⟨"nothing", 0⟩],
    [⟨"take", [], [h "asks" [], h "message" [v 0]], [], [.tell (h "got" [v 0])]⟩,
      ⟨"none", [], [h "asks" []], [], [.tell (h "nothing" [])]⟩]⟩

def asks : Constraint := fact "asks" []
def message (n : ℤ) : Constraint := fact "message" [.integer n]

/-- **The order of the rules gives a default.** The refined semantics tries the rules for the active constraint one
after the other. So whoever asks gets the message that is there, and goes on with nothing if there is none; a message
that comes later stays. -/
theorem default_by_order :
    (∃ steps final, (machine orNothing).Run (initial [message 7, asks]) steps final ∧ final.tasks = [] ∧
      (final.store.map (·.constraint)).Perm [fact "got" [.integer 7]]) ∧
    (∃ steps final, (machine orNothing).Run (initial [asks]) steps final ∧ final.tasks = [] ∧
      (final.store.map (·.constraint)).Perm [fact "nothing" []]) ∧
    ∃ steps final, (machine orNothing).Run (initial [asks, message 7]) steps final ∧ final.tasks = [] ∧
      (final.store.map (·.constraint)).Perm [fact "nothing" [], message 7] :=
  ⟨run_that_leaves _ _ 100 _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    run_that_leaves _ _ 100 _ (by decide +kernel) (by decide +kernel) (by decide +kernel),
    run_that_leaves _ _ 100 _ (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- Nothing but the order does it: beside a message the second rule applies too. A semantics that lets any rule fire
that applies has no such default. -/
theorem default_applies_too {state : State} {x : Occurrence} (there : x ∈ state.store) (isAsks : x.constraint = asks) :
    ∃ rule environment selection, Applicable orNothing state 1 rule environment selection ∧ selection.removed = [x] :=
  ⟨_, [], _, single_applies (program := orNothing) (index := 1) (head := h "asks" []) rfl rfl rfl rfl there
    (by rw [isAsks]; rfl) (by simp) (by simp), rfl⟩

end Controls

#print axioms machine_step_iff
#print axioms machine_exact
#print axioms removed_once
#print axioms kept_stays
#print axioms none_after_removal
#print axioms waits_for_all_heads
#print axioms heads_are_apart
#print axioms overtaken
#print axioms names_meet
#print axioms name_served
#print axioms never_used
#print axioms any_partner
#print axioms either_item
#print axioms gates_take_items
#print axioms reply_or_cancel
#print axioms only_the_reply
#print axioms jobs_are_done
#print axioms Controls.gates_and_items
#print axioms Controls.one_answer
#print axioms Controls.two_jobs
#print axioms Controls.default_by_order
#print axioms Controls.default_applies_too

end Mettapedia.GSLT.Coordination.InteractionLaws.ConstraintHandlingRules
