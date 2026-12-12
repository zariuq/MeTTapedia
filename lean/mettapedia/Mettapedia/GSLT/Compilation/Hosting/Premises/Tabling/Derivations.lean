module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Finite
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
public meta import Mettapedia.GSLT.Compilation.Hosting.Premises.Tabling.Finite

/-! # Tabled derivations

A value table answers each call once per value. One completed traversal of
a rule contributes one alternative, with a reference to the answer at each
premise port. The same answer can occur at several ports. Expanding an
alternative chooses an independent finite derivation at each of its ports.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay

open CallReturn

variable {Request Value Test RuleId : Type}

/-- A completed local path. A premise records its question and the value
that the following part of the rule used. -/
structure Branch (Request Value Test : Type) where
  value : Value
  ports : List (Test ⊕ (Request × Value))

def branches : Readout Request Value Test (Branch Request Value Test) where
  yield value := ⟨value, []⟩
  check test rest := {rest with ports := .inl test :: rest.ports}
  invoke request value rest := {rest with ports := .inr (request, value) :: rest.ports}

variable {P : Program Request Value Test RuleId}

/-- A completed rule alternative cites answer keys at its ordered ports.
It shares the answer table with every other alternative at this world. -/
def alternatives [DecidableEq Request] (plan : SharedCalls.Effective P)
    (table : Snapshot Request Value) (request : Request) : List (RuleId × Branch Request Value Test) :=
  (plan.entries request).flatMap fun (id, body) =>
    (scanWith branches plan.test table.read body).replies.map (id, ·)

private inductive Chooses (test : Test → Bool) (read : Request → List Value) :
    Body Request Value Test → Branch Request Value Test → Prop where
  | yield (value : Value) : Chooses test read (.yield value) (branches.yield value)
  | check {guard rest choice} : test guard = true → Chooses test read rest choice →
      Chooses test read (.check guard rest) (branches.check guard choice)
  | invoke {request resume value choice} : value ∈ read request →
      Chooses test read (resume value) choice →
      Chooses test read (.invoke request resume) (branches.invoke request value choice)

private theorem mem_branches (test : Test → Bool) (read : Request → List Value) (body : Body Request Value Test)
    (choice : Branch Request Value Test) :
    choice ∈ (scanWith branches test read body).replies ↔ Chooses test read body choice := by
  induction body generalizing choice with
  | refuse | fresh =>
    simp only [scanWith, List.not_mem_nil, false_iff]
    intro found
    cases found
  | yield value =>
    simp only [scanWith, List.mem_singleton]
    exact ⟨fun h => h ▸ .yield value, fun h => by cases h; rfl⟩
  | check guard rest ih =>
    constructor
    · by_cases passed : test guard = true
      · simp only [scanWith, passed, ite_true, List.mem_map]
        rintro ⟨local_, member, rfl⟩
        exact .check passed ((ih _).mp member)
      · simp [scanWith, passed]
    · intro found
      cases found with
      | check passed picked =>
        simp only [scanWith, passed, ite_true, List.mem_map]
        exact ⟨_, (ih _).mpr picked, rfl⟩
  | invoke request resume ih =>
    simp only [scanWith, List.flatMap_map, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨reply, delivered, local_, member, equal⟩
      rw [← equal]
      exact .invoke delivered ((ih reply _).mp member)
    · intro found
      cases found with
      | invoke delivered picked => exact ⟨_, delivered, _, (ih _ _).mpr picked, rfl⟩

def filledBody [DecidableEq Value] (value : Value) :
    List (Test ⊕ (Request × Value)) → Body Request Value Test
  | [] => .yield value
  | .inl guard :: rest => .check guard (filledBody value rest)
  | .inr (request, expected) :: rest => .invoke request fun reply =>
      if reply = expected then filledBody value rest else .refuse

/-- The table of local alternatives is itself a presentation over the same
calls and checks. Its least interpretation expands only finite proofs. -/
def derivationProgram [DecidableEq Request] [DecidableEq Value] (plan : SharedCalls.Effective P)
    (table : Snapshot Request Value) : Program Request Value Test RuleId where
  entry q id body := ∃ branch, (id, branch) ∈ alternatives plan table q ∧ body = filledBody branch.value branch.ports
  holds := P.holds

private theorem local_sound [DecidableEq Request] [DecidableEq Value] (plan : SharedCalls.Effective P)
    (table : Snapshot Request Value) {body : Body Request Value Test} {branch : Branch Request Value Test}
    (chosen : Chooses plan.test table.read body branch) {result trace}
    (ran : Evaluation (derivationProgram plan table) (.run (filledBody branch.value branch.ports)) result trace)
    (children : ∀ q v log, log.length < trace.length →
      Evaluation (derivationProgram plan table) (.call q) v log → Evaluation P (.call q) v log) :
    Evaluation P (.run body) result trace := by
  induction chosen generalizing result trace with
  | yield value =>
    cases ran
    exact .yield value
  | check passed picked ih =>
    cases ran with
    | check holds rest =>
      exact .check holds (ih rest fun q v log shorter => children q v log (by simp; omega))
  | invoke delivered picked ih =>
    cases ran with
    | @invoke request resume reply result first rest asked later =>
      dsimp [branches, filledBody] at later
      split at later
      next same =>
        subst reply
        exact .invoke (children _ _ _ (by simp) asked)
          (ih later fun q v log shorter => children q v log (by simp; omega))
      next => cases later

theorem derivationProgram_sound [DecidableEq Request] [DecidableEq Value] (plan : SharedCalls.Effective P)
    (table : Snapshot Request Value) {q : Request} {value trace}
    (ran : Evaluation (derivationProgram plan table) (.call q) value trace) :
    Evaluation P (.call q) value trace := by
  generalize bounded : trace.length = n
  induction n using Nat.strong_induction_on generalizing q value trace with
  | ind n ih =>
    cases ran with
    | enter entered body =>
      obtain ⟨branch, alternative, rfl⟩ := entered
      obtain ⟨⟨id, source⟩, declared, observed⟩ := List.mem_flatMap.mp alternative
      obtain ⟨local_, found, h⟩ := List.mem_map.mp observed
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine .enter (plan.entry_iff.mp declared) (local_sound plan table ((mem_branches ..).mp found) body ?_)
      intro request output log smaller observed
      exact ih log.length (by simp at bounded; omega) observed rfl

private def Packed [DecidableEq Request] [DecidableEq Value] (plan : SharedCalls.Effective P)
    (table : Snapshot Request Value) (result : Value) (trace : List (Event Request Value Test RuleId)) :
    Control Request Value Test → Prop
  | .call request => request ∈ table.requests → Evaluation (derivationProgram plan table) (.call request) result trace
  | .run body =>
    (∀ sub ∈ (scanBody plan.test table.read body).requests, sub ∈ table.requests) →
      ∃ choice, Chooses plan.test table.read body choice ∧
        Evaluation (derivationProgram plan table) (.run (filledBody choice.value choice.ports)) result trace
  | .returned value => Evaluation (derivationProgram plan table) (.returned value) result trace

private theorem pack [DecidableEq Request] [DecidableEq Value] (plan : SharedCalls.Effective P)
    {table : Snapshot Request Value} (supported : Supported P table) (closed : checkClosed plan table = true)
    {focus result trace} (ran : Evaluation P focus result trace) : Packed plan table result trace focus := by
  induction ran with
  | @enter request id body value path entered _ ih =>
    intro present
    have declared := plan.entry_iff.mpr entered
    obtain ⟨choice, selected, packed⟩ := ih fun sub reached =>
      (closed_at plan closed present).1 sub
        (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem declared, reached⟩)
    apply Evaluation.enter (r := id) _ packed
    exact ⟨choice, List.mem_flatMap.mpr ⟨(id, body), declared,
      List.mem_map.mpr ⟨choice, (mem_branches ..).mpr selected, rfl⟩⟩, rfl⟩
  | check holds _ ih =>
    intro ready
    have passed := plan.test_iff.mpr holds
    obtain ⟨choice, selected, packed⟩ := ih (by simpa [scanBody_check, passed] using ready)
    exact ⟨branches.check _ choice, .check passed selected, .check holds packed⟩
  | @invoke request resume reply result first rest asked _ child tail =>
    intro ready
    have present : request ∈ table.requests := ready _ (by simp [scanBody_invoke])
    have delivered : reply ∈ table.read request :=
      (exact_at_supported plan supported closed present reply).mpr ⟨_, (walk_iff _).mpr asked⟩
    have continued : ∀ sub ∈ (scanBody plan.test table.read (resume reply)).requests, sub ∈ table.requests := by
      intro sub reached
      apply ready
      simp only [scanBody_invoke, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact .inr ⟨_, ⟨reply, delivered, rfl⟩, reached⟩
    obtain ⟨choice, selected, packed⟩ := tail continued
    refine ⟨branches.invoke request reply choice, .invoke delivered selected, .invoke (child present) ?_⟩
    simpa [branches, filledBody] using packed
  | fresh enabled _ _ _ _ _ => simp [plan.opensNames] at enabled
  | yield value => exact fun _ => ⟨branches.yield value, .yield value, .yield value⟩
  | returned value => exact .returned value

/-- A completed demand table retains precisely the finite histories of the
original call. The qualification is for the finite body fragment with no
fresh-name selection. Test evidence and ordered premise histories survive. -/
theorem derivationProgram_exact [DecidableEq Request] [DecidableEq Value] (plan : SharedCalls.Effective P)
    {table : Snapshot Request Value} (supported : Supported P table) (closed : checkClosed plan table = true)
    {q : Request} (present : q ∈ table.requests) (value : Value) (trace : List (Event Request Value Test RuleId)) :
    Evaluation (derivationProgram plan table) (.call q) value trace ↔ Evaluation P (.call q) value trace :=
  ⟨derivationProgram_sound plan table, fun ran => pack plan supported closed ran present⟩

theorem tabulate_derivation_exact [DecidableEq Request] [DecidableEq Value] [Fintype Request] [Fintype Value]
    (plan : SharedCalls.Effective P) (request : Request) (value : Value) (trace : List (Event Request Value Test RuleId)) :
    Evaluation (derivationProgram plan (tabulate plan request)) (.call request) value trace ↔
      Evaluation P (.call request) value trace := by
  obtain ⟨closed, supported, present⟩ := tabulate_spec plan request
  exact derivationProgram_exact plan supported closed present value trace

section Counting

abbrev History (Request Value Test RuleId : Type) := List (Event Request Value Test RuleId)

def expandLocal (child : Request → Value → List (History Request Value Test RuleId)) (result : Value) :
    List (Test ⊕ (Request × Value)) → List (History Request Value Test RuleId)
  | [] => [[.yield result]]
  | .inl guard :: rest => (expandLocal child result rest).map (.checked guard :: ·)
  | .inr (question, reply) :: rest => (child question reply).flatMap fun before =>
      (expandLocal child result rest).map fun after => .push question :: before ++ .pop reply :: after

def weight {Coefficient : Type*} [Monoid Coefficient] (child : Request → Value → Coefficient) :
    List (Test ⊕ (Request × Value)) → Coefficient
  | [] => 1
  | .inl _ :: rest => weight child rest
  | .inr (question, reply) :: rest => child question reply * weight child rest

theorem map_weight {R S : Type*} [Monoid R] [Monoid S] (interpret : R →* S)
    (child : Request → Value → R) (ports : List (Test ⊕ (Request × Value))) :
    interpret (weight child ports) = weight (fun q v => interpret (child q v)) ports := by
  induction ports with
  | nil => simp [weight]
  | cons port rest ih => rcases port with guard | ⟨q, v⟩ <;> simp [weight, ih]

private theorem length_expandLocal (child : Request → Value → List (History Request Value Test RuleId))
    (result : Value) (ports : List (Test ⊕ (Request × Value))) :
    (expandLocal child result ports).length = weight (fun q v => (child q v).length) ports := by
  induction ports with
  | nil => rfl
  | cons port rest ih =>
    rcases port with guard | ⟨question, reply⟩
    · simpa only [expandLocal, List.length_map, weight] using ih
    · simp [expandLocal, weight, List.length_flatMap, List.map_const', ih]

variable [DecidableEq Request] [DecidableEq Value]

/-- Expand at most the given number of rule layers. Cyclic alternatives
can contribute only when all their recursive uses have smaller proofs. -/
def expandAt (plan : SharedCalls.Effective P) (table : Snapshot Request Value) :
    Nat → Request → Value → List (History Request Value Test RuleId)
  | 0, _, _ => []
  | depth + 1, q, v => (alternatives plan table q).flatMap fun (id, branch) =>
      if branch.value = v then
        (expandLocal (expandAt plan table depth) v branch.ports).map (.enter id :: ·)
      else []

/-- Evaluate the finite derivations in a semiring. Each alternative
contributes its rule weight multiplied by its premise weights in order.
Only the previous layer is needed at each answer key. -/
def foldAt {Coefficient : Type*} [Semiring Coefficient] (plan : SharedCalls.Effective P)
    (table : Snapshot Request Value) (ruleWeight : RuleId → Coefficient) : Nat → Request → Value → Coefficient
  | 0, _, _ => 0
  | depth + 1, q, v => ((alternatives plan table q).map fun (id, branch) =>
      if branch.value = v then ruleWeight id * weight (foldAt plan table ruleWeight depth) branch.ports else 0).sum

theorem map_foldAt {R S : Type*} [Semiring R] [Semiring S] (interpret : R →+* S)
    (plan : SharedCalls.Effective P) (table : Snapshot Request Value) (ruleWeight : RuleId → R)
    (depth : Nat) (q : Request) (v : Value) :
    interpret (foldAt plan table ruleWeight depth q v) =
      foldAt plan table (fun id => interpret (ruleWeight id)) depth q v := by
  induction depth generalizing q v with
  | zero => simp [foldAt]
  | succ depth ih =>
    simp only [foldAt, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨id, branch⟩ _
    by_cases same : branch.value = v
    · simp only [Function.comp_apply, same, ite_true, map_mul]
      have mapped := map_weight interpret.toMonoidHom (foldAt plan table ruleWeight depth) branch.ports
      change interpret (weight (foldAt plan table ruleWeight depth) branch.ports) =
        weight (fun q v => interpret (foldAt plan table ruleWeight depth q v)) branch.ports at mapped
      rw [mapped, show (fun q v => interpret (foldAt plan table ruleWeight depth q v)) =
        foldAt plan table (fun id => interpret (ruleWeight id)) depth from funext fun q => funext (ih q)]
    · simp [same]

/-- Giving each rule occurrence weight one counts derivation histories. -/
def countAt (plan : SharedCalls.Effective P) (table : Snapshot Request Value) : Nat → Request → Value → Nat :=
  foldAt plan table (fun _ => 1)

theorem countAt_eq_length (plan : SharedCalls.Effective P) (table : Snapshot Request Value)
    (depth : Nat) (q : Request) (v : Value) :
    countAt plan table depth q v = (expandAt plan table depth q v).length := by
  induction depth generalizing q v with
  | zero => rfl
  | succ depth ih =>
    change ((alternatives plan table q).map (fun (_, branch) =>
      if branch.value = v then 1 * weight (countAt plan table depth) branch.ports else 0)).sum = _
    simp only [expandAt, List.length_flatMap, one_mul]
    congr 1
    apply List.map_congr_left
    rintro ⟨id, branch⟩ _
    by_cases equal : branch.value = v
    · simp only [equal, ite_true, List.length_map, length_expandLocal, ← ih]
    · simp [equal]

omit [DecidableEq Request] in
private theorem expandLocal_sound (Q : Program Request Value Test RuleId)
    (child : Request → Value → List (History Request Value Test RuleId))
    (returned : ∀ q v log, log ∈ child q v → Evaluation Q (.call q) v log)
    (value : Value) (ports : List (Test ⊕ (Request × Value)))
    (holds : ∀ guard, .inl guard ∈ ports → Q.holds guard) (trace : History Request Value Test RuleId)
    (found : trace ∈ expandLocal child value ports) : Evaluation Q (.run (filledBody value ports)) value trace := by
  induction ports generalizing trace with
  | nil =>
    obtain rfl : trace = [.yield value] := List.mem_singleton.mp found
    exact .yield value
  | cons port rest ih =>
    have tail : ∀ guard, .inl guard ∈ rest → Q.holds guard :=
      fun guard found => holds guard (List.mem_cons_of_mem _ found)
    rcases port with guard | ⟨question, reply⟩
    · obtain ⟨later, expanded, rfl⟩ := List.mem_map.mp found
      exact .check (holds guard (by simp)) (ih tail later expanded)
    · obtain ⟨first, answered, after⟩ := List.mem_flatMap.mp found
      obtain ⟨later, expanded, rfl⟩ := List.mem_map.mp after
      exact .invoke (returned question reply first answered) (by simpa [filledBody] using ih tail later expanded)

omit [DecidableEq Value] in
private theorem chosen_checks (plan : SharedCalls.Effective P) (table : Snapshot Request Value)
    {body : Body Request Value Test} {branch : Branch Request Value Test}
    (selected : Chooses plan.test table.read body branch) (guard : Test) (found : .inl guard ∈ branch.ports) :
    P.holds guard := by
  induction selected with
  | yield => simp [branches] at found
  | check passed _ ih =>
    rcases List.mem_cons.mp found with same | later
    · exact (Sum.inl.inj same).symm ▸ plan.test_iff.mp passed
    · exact ih later
  | invoke _ _ ih => exact ih (by simpa [branches] using found)

theorem expandAt_sound (plan : SharedCalls.Effective P) (table : Snapshot Request Value)
    (depth : Nat) (q : Request) (v : Value) (trace : History Request Value Test RuleId)
    (found : trace ∈ expandAt plan table depth q v) :
    Evaluation (derivationProgram plan table) (.call q) v trace := by
  induction depth generalizing q v trace with
  | zero => simp [expandAt] at found
  | succ depth ih =>
    obtain ⟨⟨id, branch⟩, seen, expanded⟩ := List.mem_flatMap.mp found
    by_cases same : branch.value = v
    · have happened := show trace ∈ (expandLocal (expandAt plan table depth) v branch.ports).map (.enter id :: ·) by
        simpa [same] using expanded
      obtain ⟨local_, localSeen, rfl⟩ := List.mem_map.mp happened
      obtain ⟨⟨_, body⟩, _, observed⟩ := List.mem_flatMap.mp seen
      obtain ⟨chosen, hasChoice, equal⟩ := List.mem_map.mp observed
      have selected := (mem_branches ..).mp hasChoice
      rw [(Prod.mk.inj equal).2] at selected
      have guards := chosen_checks plan table selected
      refine .enter ⟨branch, seen, rfl⟩ ?_
      simpa only [same] using expandLocal_sound (derivationProgram plan table) _ ih v
        branch.ports guards local_ localSeen
    · simp [same] at expanded

omit [DecidableEq Request] in
private theorem expandLocal_complete (Q : Program Request Value Test RuleId)
    (child : Request → Value → List (History Request Value Test RuleId))
    (value : Value) (ports : List (Test ⊕ (Request × Value))) {result trace}
    (ran : Evaluation Q (.run (filledBody value ports)) result trace)
    (returned : ∀ q v log, log.length ≤ trace.length → Evaluation Q (.call q) v log → log ∈ child q v) :
    result = value ∧ trace ∈ expandLocal child value ports := by
  induction ports generalizing result trace with
  | nil =>
    cases ran
    exact ⟨rfl, List.mem_singleton_self _⟩
  | cons port rest ih =>
    rcases port with guard | ⟨question, valueUsed⟩
    · cases ran with
      | check _ later =>
        obtain ⟨equal, found⟩ := ih later (fun q v log smaller => returned q v log (by simp; omega))
        exact ⟨equal, List.mem_map.mpr ⟨_, found, rfl⟩⟩
    · cases ran with
      | @invoke request resume reply result first rest asked later =>
        dsimp [filledBody] at later
        split at later
        next same =>
          subst reply
          obtain ⟨equal, found⟩ := ih later (fun q v log smaller => returned q v log (by simp; omega))
          exact ⟨equal, List.mem_flatMap.mpr ⟨first, returned _ _ _ (by simp; omega) asked,
            List.mem_map.mpr ⟨_, found, rfl⟩⟩⟩
        next => cases later

theorem mem_expandAt_of_evaluation (plan : SharedCalls.Effective P) (table : Snapshot Request Value)
    (depth : Nat) {q : Request} {value trace}
    (ran : Evaluation (derivationProgram plan table) (.call q) value trace) (bound : trace.length ≤ depth) :
    trace ∈ expandAt plan table depth q value := by
  induction depth generalizing q value trace with
  | zero => cases ran; simp at bound
  | succ depth ih =>
    cases ran with
    | enter entered body =>
      obtain ⟨branch, allowed, rfl⟩ := entered
      obtain ⟨equal, expanded⟩ := expandLocal_complete (derivationProgram plan table)
        (expandAt plan table depth) branch.value branch.ports body
        (fun q v log smaller ran => ih ran (by simp at bound; omega))
      refine List.mem_flatMap.mpr ⟨_, allowed, ?_⟩
      simp only [equal, ite_true]
      exact List.mem_map.mpr ⟨_, expanded, rfl⟩

/-- Expanding any number of layers produces only source proof histories.
Every finite source history occurs after finitely many layers. -/
theorem expands_iff [Fintype Request] [Fintype Value] (plan : SharedCalls.Effective P)
    (q : Request) (value : Value) (trace : History Request Value Test RuleId) :
    (∃ depth, trace ∈ expandAt plan (tabulate plan q) depth q value) ↔ Evaluation P (.call q) value trace := by
  rw [← tabulate_derivation_exact plan]
  exact ⟨fun ⟨depth, found⟩ => expandAt_sound plan _ depth q value trace found,
    fun ran => ⟨trace.length, mem_expandAt_of_evaluation plan _ _ ran le_rfl⟩⟩

/-- Existence of a finite expansion agrees with the least model. The same
finite table therefore serves both provability and derivation readback. -/
theorem positive_count_iff_leastModel [Fintype Request] [Fintype Value] (plan : SharedCalls.Effective P)
    (q : Request) (v : Value) :
    (∃ depth, 0 < countAt plan (tabulate plan q) depth q v) ↔ P.leastModel q v := by
  rw [P.leastModel_iff_derivable, Program.derivable]
  simp only [countAt_eq_length, List.length_pos_iff_exists_mem, ← expands_iff plan q v]
  exact exists_comm

end Counting

section Controls

private def times : Nat → Body Bool Unit Unit
  | 0 => .yield ()
  | n + 1 => .invoke true fun _ => times n

private def rules (question : Bool) : List (Nat × Body Bool Unit Unit) :=
  if question then [(1, .yield ()), (2, .yield ())] else [(0, times 4)]

private def repeated : Program Bool Unit Unit Nat where
  entry q id body := (id, body) ∈ rules q
  holds := fun _ => True

private def plan : SharedCalls.Effective repeated where
  entries := rules
  entry_iff := Iff.rfl
  test := fun _ => true
  test_iff := by simp [repeated]

#guard (tabulate plan false).read true == [()]
#guard (alternatives plan (tabulate plan false) false).length == 1
#guard countAt plan (tabulate plan false) 2 false () == 16
#guard countAt plan (tabulate plan false) 1 false () == 0
#guard foldAt plan (tabulate plan false) (fun id => id + 1) 2 false () == 625

end Controls

#print axioms derivationProgram_exact
#print axioms countAt_eq_length
#print axioms map_foldAt
#print axioms expands_iff

end Mettapedia.GSLT.Compilation.Hosting.Premises.CallTableReplay
