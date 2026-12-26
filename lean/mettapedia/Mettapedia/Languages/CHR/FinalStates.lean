module

public import Mettapedia.Languages.CHR.Refinement

/-!
# Where a run of Constraint Handling Rules ends, no rule applies

The refined semantics executes one active constraint at a time and walks along the occurrences of the rules. The
theoretical semantics knows neither: a rule applies wherever its heads match, its guards hold and it has not fired on
these constraints before. When a run of the refined semantics has no task left, does a rule still apply in the
theoretical sense? None does (`final_exhausted`).

The reason is an invariant of all runs (`Watched`): for each instance of a rule that applies, a walk of one of its
constraints is pending, and has not gone beyond the place where it would find the instance. A new constraint starts its
walk at the first occurrence; a walk leaves an occurrence only when no instance applies there; and a constraint whose
walk is cut off is no longer in the store, so no instance has it.

This is one half of the correctness of the refined semantics: G. J. Duck, P. J. Stuckey, M. García de la Banda and
C. Holzbaur, *The refined operational semantics of Constraint Handling Rules*, ICLP 2004, LNCS 3132, Theorem 1 (a final
state corresponds to a final state). The other half, that each firing is one of the theoretical semantics, is
`commit_refines`.

A rule without a head has no occurrence and never fires, whence the condition in `final_exhausted`; `Admission` refuses
such rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.CHR

/-- **The rule applies**: it is in the program, it matches these constraints of the store, it has not fired on them
before, and its guards hold. -/
structure Applicable (program : Program) (state : State) (index : Nat) (rule : Rule) (environment : Environment)
    (selection : Selection) : Prop where
  atRule : program.rules[index]? = some rule
  matched : selection.Matches rule environment state.store
  fresh : selection.Fresh rule index state.history
  guarded : guardsEval environment rule.guards = .ok true

/-- For each instance that applies, the walk of one of its constraints is pending and has not gone beyond it. -/
def Watched (program : Program) (state : State) : Prop :=
  ∀ index rule environment selection, Applicable program state index rule environment selection →
    selection.heads ≠ [] → ∃ active cursor head position, .scan active cursor ∈ state.tasks ∧
      selection.ActiveAt active head ∧ (occurrences program)[position]? = some ⟨index, head⟩ ∧ cursor ≤ position

/-- Every head of every rule has its place among the occurrences. -/
theorem exists_position {program : Program} {index : Nat} {rule : Rule} (atRule : program.rules[index]? = some rule)
    {head : Nat} (inside : head < rule.heads.length) :
    ∃ position : ℕ, (occurrences program)[position]? = some (⟨index, head⟩ : RuleOccurrence) := by
  have member : (⟨index, head⟩ : RuleOccurrence) ∈ occurrences program := by
    refine List.mem_flatMap.mpr ⟨(rule, index), List.mem_zipIdx_iff_getElem?.mpr (by simpa using atRule), ?_⟩
    exact List.mem_map.mpr ⟨head, (visitOrder_permutation rule).mem_iff.mpr (List.mem_range.mpr inside), rfl⟩
  exact List.mem_iff_getElem?.mp member

theorem Selection.Matches.heads_length {selection : Selection} {rule : Rule} {environment : Environment}
    {store : List Occurrence} (matched : selection.Matches rule environment store) :
    selection.heads.length = rule.heads.length := by
  simp only [Selection.heads, Rule.heads, List.length_append, matched.2.2.1.length_eq, matched.2.2.2.1.length_eq]

/-- A selection with another rest. -/
def Selection.withRest (selection : Selection) (rest : List Occurrence) : Selection := { selection with rest := rest }

theorem Selection.Matches.withRest {selection : Selection} {rule : Rule} {environment : Environment}
    {store store' rest : List Occurrence} (matched : selection.Matches rule environment store)
    (perm : store'.Perm (selection.kept ++ selection.removed ++ rest)) :
    (selection.withRest rest).Matches rule environment store' := ⟨perm, matched.2⟩

/-- A matching is one of every larger store. -/
theorem Selection.Matches.grow {selection : Selection} {rule : Rule} {environment : Environment}
    {store larger more : List Occurrence} (matched : selection.Matches rule environment store)
    (perm : larger.Perm (store ++ more)) :
    (selection.withRest (selection.rest ++ more)).Matches rule environment larger :=
  matched.withRest (perm.trans (by simpa only [List.append_assoc] using matched.1.append_right more))

theorem Selection.Matches.head_mem {selection : Selection} {rule : Rule} {environment : Environment}
    {store : List Occurrence} (matched : selection.Matches rule environment store) {occurrence : Occurrence}
    (member : occurrence ∈ selection.heads) : occurrence ∈ store :=
  matched.1.mem_iff.mpr (List.mem_append_left _ member)

theorem Selection.ActiveAt.mem {selection : Selection} {active head : Nat} (at_ : selection.ActiveAt active head) :
    ∃ occurrence ∈ selection.heads, occurrence.id = active :=
  let ⟨occurrence, here, same⟩ := at_
  ⟨occurrence, List.mem_of_getElem? here, same⟩

theorem initial_watched (program : Program) (constraints : List Constraint) :
    Watched program (initial constraints) := by
  intro index rule environment selection applicable headed
  have empty := applicable.matched.1.length_eq
  simp only [initial, List.length_nil, List.length_append] at empty
  refine absurd (List.eq_nil_of_length_eq_zero ?_) headed
  rw [Selection.heads, List.length_append]
  omega

/-- The instances that apply still do when a task that is no walk is exchanged. -/
theorem Watched.of_scans {program : Program} {state state' : State} (watched : Watched program state)
    (store : state'.store = state.store) (history : state'.history = state.history)
    (scans : ∀ active cursor, .scan active cursor ∈ state.tasks → .scan active cursor ∈ state'.tasks) :
    Watched program state' := by
  intro index rule environment selection applicable headed
  obtain ⟨active, cursor, head, position, pending, rest⟩ := watched index rule environment selection
    ⟨applicable.atRule, store ▸ applicable.matched, history ▸ applicable.fresh, applicable.guarded⟩ headed
  exact ⟨active, cursor, head, position, scans _ _ pending, rest⟩

/-- **Every step keeps the invariant.** -/
theorem Step.watched {program : Program} {state state' : State} (step : Step program state state')
    (formed : state.WellFormed) (watched : Watched program state) : Watched program state' := by
  cases step with
  | endGoals environment tail tasks running =>
      refine watched.of_scans rfl rfl fun active cursor pending => ?_
      rw [tasks] at pending
      simpa using pending
  | introduce environment head goals tail constraint tasks running grounded =>
      intro index rule env selection applicable headed
      by_cases inside : (⟨state.nextId, constraint⟩ : Occurrence) ∈ selection.heads
      · obtain ⟨place, here⟩ := List.mem_iff_getElem?.mp inside
        have bound : place < rule.heads.length := by
          rw [← applicable.matched.heads_length]
          exact (List.getElem?_eq_some_iff.mp here).1
        obtain ⟨position, at_⟩ := exists_position applicable.atRule bound
        exact ⟨state.nextId, 0, place, position, by simp, ⟨_, here, rfl⟩, at_, Nat.zero_le _⟩
      · have all : (⟨state.nextId, constraint⟩ : Occurrence) ∈ selection.heads ++ selection.rest :=
          applicable.matched.1.mem_iff.mp (by simp)
        have outside : (⟨state.nextId, constraint⟩ : Occurrence) ∈ selection.rest :=
          (List.mem_append.mp all).resolve_left inside
        have smaller : state.store.Perm (selection.kept ++ selection.removed ++
            selection.rest.erase ⟨state.nextId, constraint⟩) := by
          have whole := applicable.matched.1
          have rotated : (state.store ++ [(⟨state.nextId, constraint⟩ : Occurrence)]).Perm
              (⟨state.nextId, constraint⟩ :: state.store) := List.perm_append_singleton _ _
          have split := (List.perm_cons_erase outside).append_left (selection.kept ++ selection.removed)
          exact List.Perm.cons_inv ((rotated.symm.trans whole).trans (split.trans List.perm_middle))
        obtain ⟨active, cursor, place, position, pending, rest⟩ := watched index rule env (selection.withRest _)
          ⟨applicable.atRule, applicable.matched.withRest smaller, applicable.fresh, applicable.guarded⟩ headed
        refine ⟨active, cursor, place, position, ?_, rest⟩
        rw [tasks] at pending
        simpa using Or.inr (by simpa using pending)
  | tellFault environment head goals tail tasks running ungrounded => exact watched.of_scans rfl rfl fun _ _ h => h
  | assign environment index expression goals tail result tasks running evaluated compatible =>
      refine watched.of_scans rfl rfl fun active cursor pending => ?_
      rw [tasks] at pending
      simpa using pending
  | assignFailed environment index expression goals tail result old tasks running evaluated bound different =>
      exact watched.of_scans rfl rfl fun _ _ h => h
  | assignFault environment index expression goals tail reason tasks running evaluated =>
      exact watched.of_scans rfl rfl fun _ _ h => h
  | fail environment goals tail tasks running => exact watched.of_scans rfl rfl fun _ _ h => h
  | missingActive active cursor tail tasks running missing =>
      intro index rule environment selection applicable headed
      obtain ⟨active', cursor', head, position, pending, at_, rest⟩ :=
        watched index rule environment selection ⟨applicable.atRule, applicable.matched, applicable.fresh,
          applicable.guarded⟩ headed
      refine ⟨active', cursor', head, position, ?_, at_, rest⟩
      rw [tasks] at pending
      rcases List.mem_cons.mp pending with same | later
      · obtain ⟨occurrence, member, named⟩ := at_.mem
        cases same
        exact absurd named (missing occurrence (applicable.matched.head_mem member))
      · exact later
  | endScan active cursor tail tasks running finished =>
      intro index rule environment selection applicable headed
      obtain ⟨active', cursor', head, position, pending, at_, place, before⟩ :=
        watched index rule environment selection ⟨applicable.atRule, applicable.matched, applicable.fresh,
          applicable.guarded⟩ headed
      refine ⟨active', cursor', head, position, ?_, at_, place, before⟩
      rw [tasks] at pending
      rcases List.mem_cons.mp pending with same | later
      · cases same
        have short := List.getElem?_eq_none_iff.mp finished
        have long := (List.getElem?_eq_some_iff.mp place).1
        omega
      · exact later
  | skip active cursor tail occurrence rule' tasks running atCursor atRule unusable =>
      intro index rule environment selection applicable headed
      obtain ⟨active', cursor', head, position, pending, at_, place, before⟩ :=
        watched index rule environment selection ⟨applicable.atRule, applicable.matched, applicable.fresh,
          applicable.guarded⟩ headed
      rw [tasks] at pending
      rcases List.mem_cons.mp pending with same | later
      · cases same
        refine ⟨active, cursor + 1, head, position, by simp, at_, place, ?_⟩
        rcases Nat.lt_or_eq_of_le before with less | same
        · exact less
        · subst same
          rw [atCursor] at place
          cases place
          have sameRule : rule' = rule := Option.some.inj (atRule.symm.trans applicable.atRule)
          subst sameRule
          rcases unusable environment selection applicable.matched at_ with stale | blocked
          · exact absurd applicable.fresh stale
          · exact absurd (applicable.guarded.symm.trans blocked) (by simp)
      · exact ⟨active', cursor', head, position, by simp [later], at_, place, before⟩
  | fire active cursor tail occurrence rule' environment' fired tasks running atCursor atRule matched activeHead fresh
      guarded =>
      intro index rule environment selection applicable headed
      have larger : state.store.Perm ((fired.kept ++ fired.rest) ++ fired.removed) := by
        refine matched.1.trans ?_
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      have before : selection.Fresh rule index state.history := fun propagation recorded =>
        applicable.fresh propagation (by
          simp only [commit]
          split
          · exact List.mem_cons_of_mem _ recorded
          · exact recorded)
      obtain ⟨active', cursor', head, position, pending, at_, place, order⟩ :=
        watched index rule environment (selection.withRest _)
          ⟨applicable.atRule, applicable.matched.grow larger, before, applicable.guarded⟩ headed
      refine ⟨active', cursor', head, position, ?_, at_, place, order⟩
      rw [tasks] at pending
      rcases List.mem_cons.mp pending with same | later
      · cases same
        obtain ⟨own, member, named⟩ := at_.mem
        have survives : own ∈ fired.kept ++ fired.rest := applicable.matched.head_mem member
        have kept : fired.removed.any (fun other => other.id == active) = false := by
          rw [List.any_eq_false]
          intro other gone equal
          have ids : ((fired.kept ++ fired.rest) ++ fired.removed |>.map Occurrence.id).Nodup :=
            (larger.map Occurrence.id).nodup_iff.mp formed.1
          rw [List.map_append] at ids
          have sameActive : other.id = active := by simpa using equal
          have same : other.id = own.id := sameActive.trans named.symm
          exact List.disjoint_of_nodup_append ids (List.mem_map_of_mem (f := Occurrence.id) survives)
            (same ▸ List.mem_map_of_mem (f := Occurrence.id) gone)
        simp [commit, kept]
      · simp only [commit]
        split <;> simp [later]
  | guardFault active cursor tail occurrence rule' environment' selection' reason tasks running atCursor atRule matched
      activeHead fresh fault => exact watched.of_scans rfl rfl fun _ _ h => h

/-- The runs from the initial goals keep the invariant, and their states are well formed. -/
theorem run_watched {program : Program} {constraints : List Constraint} {state : State}
    (run : Relation.ReflTransGen (Step program) (initial constraints) state) :
    state.WellFormed ∧ Watched program state := by
  induction run with
  | refl => exact ⟨initial_wellFormed constraints, initial_watched program constraints⟩
  | tail _ step ih => exact ⟨step.wellFormed ih.1, step.watched ih.1 ih.2⟩

/-- **Where a run ends, no rule applies.** -/
theorem final_exhausted {program : Program} {constraints : List Constraint} {final : State}
    (run : Relation.ReflTransGen (Step program) (initial constraints) final) (done : final.tasks = []) {index : Nat}
    {rule : Rule} {environment : Environment} {selection : Selection} (headed : rule.heads ≠ []) :
    ¬ Applicable program final index rule environment selection := by
  intro applicable
  have heads : selection.heads ≠ [] := by
    intro none
    have length := applicable.matched.heads_length
    rw [none, List.length_nil] at length
    exact headed (List.eq_nil_of_length_eq_zero length.symm)
  obtain ⟨_, _, _, _, pending, _⟩ := (run_watched run).2 index rule environment selection applicable heads
  rw [done] at pending
  exact List.not_mem_nil pending

/-- The claim is about runs: a store that no run has worked through, with a rule that applies. -/
theorem unvisited_store_applies : ∃ (program : Program) (state : State) (index : Nat) (rule : Rule)
    (environment : Environment) (selection : Selection), state.tasks = [] ∧ rule.heads ≠ [] ∧ state.WellFormed ∧
      Applicable program state index rule environment selection := by
  let rule : Rule := ⟨"done", [], [⟨"job", []⟩], [], []⟩
  let job : Occurrence := ⟨0, ⟨"job", []⟩⟩
  refine ⟨⟨[⟨"job", 0⟩], [rule]⟩, ⟨[], [job], [], 1, .running⟩, 0, rule, [], ⟨[], [job], []⟩, rfl,
      by simp [rule, Rule.heads],
    by simp [State.WellFormed, job], ⟨rfl, ?_, fun none => by simp [rule] at none, rfl⟩⟩
  exact ⟨List.Perm.refl _, by simp [Selection.heads], .nil, .cons rfl .nil, by simp, by simp⟩

#print axioms Step.watched
#print axioms final_exhausted
#print axioms unvisited_store_applies

end Mettapedia.Languages.CHR
