module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaQuery

/-!
# Conjunctive matching in TMeTTa

Every conjunct reads the same space. Occurrences may be reused, private
variables open afresh per read and captured variables keep their identity.
The source selects the whole tuple before solving. The Transform reading
may discard a prefix after a refused read. Equality of the resulting lists
retains multiplicity and all residual equations for the held template.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Query.Conjunction

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration NativeQuery.MatchKernel

section Selection

variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt}

/-- Occurrence labels belong to the snapshot. Two labels can have equal payloads. -/
structure Selection (κ : Keys S) (Γ : Ctx S) (s : S.Srt) (ι : Type) where
  occurrences : List ι
  store : List (Constraint κ Γ s)

variable {ι : Type} (rows : List ι) (label : ι → Row κ Γ s)

/-- The caller supplies consecutive fresh scopes starting at `scope`. -/
def choices (scope : Nat) (K : List (Constraint κ Γ s)) :
    List (Data κ Γ s) → List (Selection κ Γ s ι)
  | [] => [⟨[], K⟩]
  | p :: ps => rows.flatMap fun i =>
    let next := K ++ Opened.rowEquations (openStoredRow scope (label i)) p
    (choices (scope + 1) next ps).map fun r => { r with occurrences := i :: r.occurrences }

theorem extends_store (scope : Nat) (K : List (Constraint κ Γ s)) (ps : List (Data κ Γ s))
    {r} (mem : r ∈ choices rows label scope K ps) (live : Solvable r.store) :
    Solvable K := by
  induction ps generalizing scope K r with
  | nil => simp only [choices, List.mem_singleton] at mem; subst r; exact live
  | cons p ps ih =>
    simp only [choices, List.mem_flatMap, List.mem_map] at mem
    obtain ⟨i, _, t, ht, rfl⟩ := mem
    exact solvable_of_append (ih _ _ ht live)

theorem number_of_choices (scope : Nat) (K : List (Constraint κ Γ s)) (ps : List (Data κ Γ s)) :
    (choices rows label scope K ps).length = rows.length ^ ps.length := by
  induction ps generalizing scope K with
  | nil => simp [choices]
  | cons p ps ih =>
    simp only [choices, List.length_flatMap,
      List.length_map, ih, List.length_cons, pow_succ]
    simp [List.map_const', Nat.mul_comm]

end Selection

open Classical in
noncomputable def solutions {ι : Type} (rs : List (Selection mkeys [] () ι)) :=
  rs.filter fun r => decide (Solvable r.store)

variable {ι : Type} (rows : List ι) (label : ι → Row mkeys [] ()) (template : MData)

open Classical in
noncomputable def reads (scope : Nat) (K : List (Constraint mkeys [] ())) :
    List MData → List (Selection mkeys [] () ι)
  | [] => if Solvable K then [⟨[], K⟩] else []
  | p :: ps => rows.flatMap fun i =>
    let row := openStoredRow scope (label i)
    if (Opened.firing K p template row).Admits X (Opened.initial K p template row) then
      (reads (scope + 1) (K ++ Opened.rowEquations row p) ps).map fun r =>
        { r with occurrences := i :: r.occurrences }
    else []

/-- A read-only conjunction is a sequence of contextual match firings, including
the empty conjunction and all repeated selections of a single occurrence. -/
theorem reads_eq_solutions (scope : Nat) (K : List (Constraint mkeys [] ())) (ps : List MData) :
    reads rows label template scope K ps = solutions (choices rows label scope K ps) := by
  classical
  unfold solutions
  induction ps generalizing scope K with
  | nil => by_cases h : Solvable K <;> simp [choices, reads, h]
  | cons p ps ih =>
    rw [reads, choices, List.filter_flatMap]
    apply List.flatMap_congr
    intro i _
    simp only [Opened.admitted_iff_source, List.filter_map, Function.comp_def, ih]
    split
    · rfl
    · rename_i refused
      rw [List.filter_eq_nil_iff.mpr, List.map_nil]
      intro r hr
      exact fun live => refused (extends_store rows label _ _ _ hr (of_decide_eq_true live))

/-- Execute all joint problems with the contextual solver. An unfinished
problem makes the count unavailable, including for a negative query. -/
def count? (scope fuel : Nat) (K : List (Constraint mkeys [] ())) (ps : List MData) : Option Nat :=
  countStores fuel ((choices rows label scope K ps).map Selection.store)

theorem count_exact (scope fuel : Nat) (K : List (Constraint mkeys [] ()))
    (ps : List MData) (n : Nat) (closed : count? rows label scope fuel K ps = some n) :
    n = (reads rows label template scope K ps).length := by
  classical
  rw [reads_eq_solutions]
  have result := countStores_exact fuel ((choices rows label scope K ps).map Selection.store) n closed
  simpa only [List.filter_map, List.length_map, Function.comp_def, solutions] using result

/-- Permuting already opened reads leaves the common solutions unchanged.
Each read carries its own local scope along with its occurrence. -/
theorem models_permute {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt}
    {X : Type} {decl : X → MetaArity S} (point : ContextualFamily.Assignment (fam κ) decl)
    (K : List (Constraint κ Γ s)) {left right : List (List (Constraint κ Γ s))}
    (perm : left.Perm right) :
    Models point (K ++ left.flatten) ↔ Models point (K ++ right.flatten) := by
  have same := perm.flatten.append_left K
  exact ⟨fun h e mem => h e (same.mem_iff.mpr mem),
    fun h e mem => h e (same.mem_iff.mp mem)⟩

theorem solvable_permute {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt}
    (K : List (Constraint κ Γ s)) {left right : List (List (Constraint κ Γ s))}
    (perm : left.Perm right) :
    Solvable (K ++ left.flatten) ↔ Solvable (K ++ right.flatten) :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun point =>
    models_permute point K perm

/-- Two contextual reads can exchange places at a fixed snapshot. The
first read in either order must be justified by the joint solution. -/
theorem exchange (K : List (Constraint mkeys [] ())) (p q : MData)
    (a b : Row mkeys [] ()) :
    let admits := fun store pattern row =>
      (Opened.firing store pattern template row).Admits X
        (Opened.initial store pattern template row)
    (admits K p a ∧ admits (K ++ Opened.rowEquations a p) q b) ↔
      (admits K q b ∧ admits (K ++ Opened.rowEquations b q) p a) := by
  simp only [Opened.admitted_iff_source]
  have same := solvable_permute K
    (List.Perm.swap (Opened.rowEquations b q) (Opened.rowEquations a p) [])
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc] at same
  exact ⟨fun h => ⟨solvable_of_append (same.mp h.2), same.mp h.2⟩,
    fun h => ⟨solvable_of_append (same.mpr h.2), same.mpr h.2⟩⟩

/-- This conclusion concerns completed search only. Different orders
may require different budgets or leave different intermediate residuals. -/
theorem completed_permute (K : List (Constraint mkeys [] ()))
    {left right : List (List (Constraint mkeys [] ()))} (perm : left.Perm right)
    {m n : Nat}
    (l : ContextualQueryAnswers.closed (solve m (K ++ left.flatten)) = true)
    (r : ContextualQueryAnswers.closed (solve n (K ++ right.flatten)) = true) :
    ContextualQueryAnswers.successful (solve m (K ++ left.flatten)) = true ↔
      ContextualQueryAnswers.successful (solve n (K ++ right.flatten)) = true := by
  rw [solved_iff _ _ l, solved_iff _ _ r, solvable_permute K perm]

namespace Rewriting

open RuleSyntax.Contextual Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled Commit)

/-- The consuming spelling of the same scoped match. Both the request
and the selected input are linear. The result uses the same template. -/
def takeRule : RuleSyntax.Rule Tm :=
  ⟨locals, ⟨[observe (task (NativeQuery.MatchKernel.slot 0) (NativeQuery.MatchKernel.slot 1)),
    observe (NativeQuery.MatchKernel.slot 0)], [], [], [],
    [observe (NativeQuery.MatchKernel.slot 1)]⟩, []⟩

def take : RuleSyntax.Firing Nat E ({takeRule} : RuleSyntax.Program Tm) callerFrame :=
  canonical (S := MSig) takeRule (RuleSyntax.Program.singletonOccurrence _) ⟨[0, 1], [], [2]⟩ []

variable (K : List (Constraint mkeys [] ())) (p t : MData) (input : Row mkeys [] ())

theorem same_information :
    take.information X (Opened.initial K p t input) =
      (Opened.firing K p t input).information X (Opened.initial K p t input) := by
  rw [Opened.information_eq, List.append_assoc]
  change (_ ++ [_, _] ++ [] ++ [] : List _) = _ ++ [_, _]
  rw [List.append_nil, List.append_nil]
  rfl

theorem take_iff :
    take.Admits X (Opened.initial K p t input) ↔
      Solvable (K ++ Opened.rowEquations input p) := by
  constructor
  · rintro ⟨_, _, ⟨future, point, solved⟩, _⟩
    rw [same_information] at solved
    exact ⟨future.Names, future.arity, Assignment.compose point (weakenNames MSig callerFrame locals),
      (Opened.projected_models K p t input (future := future) _).mpr ⟨point, rfl, solved⟩⟩
  · intro live
    refine ⟨⟨canonical_fresh _ _ _ _ _, ?_, ?_, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · change ([0, 1] : List Nat).Nodup; decide
    · change ([2] : List Nat).Nodup; decide
    · change Enabled (fun _ : Nat => ()) {0, 1} (⟨{0, 1}, ∅, {2}, []⟩ : Commit Nat Unit)
      decide
    · rw [same_information]
      exact (Opened.admitted_of_source K p t input live).2.2.1
    · intro _ _ _
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩

/-- At every joint solution the two readings give the same output. Only
the consuming firing removes the input. -/
theorem same_output {future : Interface.Frames.Frame MSig}
    (point : Assignment (RuleSyntax.Contextual.extend MSig callerFrame locals).arity future.arity)
    (known : X.Models point (take.information X (Opened.initial K p t input))) :
    let start := Opened.initial K p t input
    let read := (Opened.firing K p t input).result X start
    let consumed := take.result X start
    read.present = {1, 2} ∧ consumed.present = {2} ∧
    instantiateObservation point (consumed.label 2) =
      observe (instantiate (Assignment.compose point (weakenNames MSig callerFrame locals)) t) := by
  rw [same_information] at known
  refine ⟨Opened.row_retained .., ?_, ?_⟩
  · change (({0, 1} : Finset Nat) \ {0, 1}) ∪ {2} = {2}
    decide
  · exact Opened.output_template K p t input point known

/-- An equation with a held right side, reopened as a pattern and template,
can fire on precisely the live calls. Its activation scope is shared by the
two halves of the installed equation. -/
theorem call_iff_take (scope : Nat) (site : List Nat) (arg : MData) :
    let branch := callBranch numbers.discipline scope K arg [] [] ⟨site, p, .ret t⟩
    let lhs := instantiate (copyAt mkeys scope) p
    let rhs := instantiate (copyAt mkeys scope) t
    Solvable branch.store ↔ take.Admits X (Opened.initial K lhs rhs ⟨arg, []⟩) := by
  dsimp only
  rw [take_iff]
  rfl

/-- The selected equation and the consuming rule have exactly the same
output readings at every caller assignment. The new names in the firing
are existentially hidden, and the caller's names are held fixed. -/
theorem call_readback (scope : Nat) (site : List Nat) (arg : MData)
    {future : Interface.Frames.Frame MSig} (caller : Assignment callerFrame.arity future.arity)
    (value : Body future) :
    let branch := callBranch numbers.discipline scope K arg [] [] ⟨site, p, .ret t⟩
    let lhs := instantiate (copyAt mkeys scope) p
    let rhs := instantiate (copyAt mkeys scope) t
    let start := Opened.initial K lhs rhs ⟨arg, []⟩
    (Models caller branch.store ∧
      ∃ output, branch.focus = .eval (.ret output) ∧ instantiate caller output = value) ↔
    ∃ point : Assignment (RuleSyntax.Contextual.extend MSig callerFrame locals).arity future.arity,
      Assignment.compose point (weakenNames MSig callerFrame locals) = caller ∧
      X.Models point (take.information X start) ∧
      instantiateObservation point ((take.result X start).label 2) = observe value := by
  intro branch lhs rhs start
  constructor
  · rintro ⟨model, output, exactBody, result⟩
    change Focus.eval (Ty := MTy) (.ret rhs) = .eval (.ret output) at exactBody
    cases exactBody
    obtain ⟨point, projection, known⟩ :=
      (Opened.projected_models K lhs rhs ⟨arg, []⟩ (future := future) caller).mp model
    have live : X.Models point (take.information X start) := by
      unfold start
      rw [same_information]
      exact known
    refine ⟨point, projection, live, ?_⟩
    have displayed := (same_output K lhs rhs ⟨arg, []⟩ point live).2.2
    rw [projection, result] at displayed
    exact displayed
  · rintro ⟨point, rfl, known, displayed⟩
    refine ⟨(Opened.projected_models K lhs rhs ⟨arg, []⟩ (future := future) _).mpr
      ⟨point, rfl, ?_⟩, rhs, rfl, ?_⟩
    · unfold start at known
      rw [same_information] at known
      exact known
    · exact observe_injective ((same_output K lhs rhs ⟨arg, []⟩ point known).2.2.symm.trans displayed)

end Rewriting

namespace Via

open SourceLanguage.Toolkit Edges

open Mettapedia.OSLF.Binding.ContextualFamily

def second : Row mkeys [] () := ⟨edge (sym "b") (sym "c"), []⟩
def z := foD [] [1] 2
def patterns := [edge (sym "a") y, edge y z]
def path := tuple [sym "path", sym "a", y, z]

abbrev pair (r t : Row mkeys [] ()) :=
  Opened.rowEquations (openStoredRow 0 r) (edge (sym "a") y) ++
  Opened.rowEquations (openStoredRow 1 t) (edge y z)

theorem path_answer : Determines (pair fact second) path
    (ctuple [csym "path", csym "a", csym "b", csym "c"]) := by
  constructor
  · exact ⟨Empty, noNames, closeNames [(([], [1], 1), csym "b"), (([], [1], 2), csym "c")]
      (csym "unused"), by decide⟩
  · intro V arity point model
    have read := model _ (List.Mem.tail _ (List.mem_singleton_self _))
    change tupleAt [symAt "edge", instantiate point y, instantiate point z] =
      tupleAt [symAt "edge", symAt "b", symAt "c"] at read
    change tupleAt [symAt "path", symAt "a", instantiate point y, instantiate point z] = _
    rw [(tuple3_inj read).2.1, (tuple3_inj read).2.2]
    rfl

theorem wrong_start (r : Row mkeys [] ()) : ¬ Solvable (pair second r) := by
  rintro ⟨V, arity, point, model⟩
  have read := model _ (List.mem_cons_self ..)
  change tupleAt [symAt "edge", symAt "a", instantiate point y] =
    tupleAt [symAt "edge", symAt "b", symAt "c"] at read
  have conflict := (tuple3_inj read).2.1
  injection conflict with _ _ op
  simp at op

theorem incompatible_middle : ¬ Solvable (pair fact fact) := by
  rintro ⟨V, arity, point, model⟩
  have first := model _ (List.mem_cons_self ..)
  have last := model _ (List.Mem.tail _ (List.mem_singleton_self _))
  change tupleAt [symAt "edge", symAt "a", instantiate point y] =
    tupleAt [symAt "edge", symAt "a", symAt "b"] at first
  change tupleAt [symAt "edge", instantiate point y, instantiate point z] =
    tupleAt [symAt "edge", symAt "a", symAt "b"] at last
  have conflict := (tuple3_inj last).2.1.symm.trans (tuple3_inj first).2.2
  injection conflict with _ _ op
  simp at op

theorem four_paths :
    (reads [fact, fact, second, second] id path 0 [] patterns).length = 4 := by
  rw [reads_eq_solutions]
  have good := path_answer.1
  have bad := wrong_start
  have clash := incompatible_middle
  unfold pair at good bad clash
  simp [patterns, solutions, choices, List.flatMap_cons, good, bad, clash]

/-- The answer count agrees with the firing semantics whenever all solver
jobs finish, without fixing any solver budget in the language. -/
theorem count_when_closed {fuel n : Nat}
    (closed : count? [fact, fact, second, second] id 0 fuel [] patterns = some n) :
    n = 4 :=
  (count_exact _ _ path _ _ _ _ _ closed).trans four_paths

end Via

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Query.Conjunction
