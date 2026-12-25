module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaIndexedConjunction
public import Mettapedia.Machines.ReadOnlyQuery.RetainedAppend

/-!
# Resuming a contextual path in an extended store

An edge of the path names a relation and the pattern for its target.
The previous pattern fills its source position. Keep the constraints
and occurrence witnesses of every viable prefix. The index sees only
the two rigid labels known at that prefix; it may overselect.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Query.Conjunction.Path

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage NativeQuery.MatchKernel
open SourceLanguage.Elaboration hiding run
open SourceLanguage.Toolkit Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Data.List.OrderedPrefilter
open Mettapedia.Machines.ReadOnlyQuery

variable {ι : Type}
abbrev Key := String × String
abbrev Witness (ι : Type) := Selection mkeys [] () ι
abbrev Inquiry (ι : Type) := Program Key (List ι) (List (Witness ι))

def collect (next : ι → Inquiry ι) : List ι → Inquiry ι
  | [] => .pure []
  | i :: rest => Mettapedia.Machines.ReadOnlyQuery.bind (next i) fun first =>
      Mettapedia.Machines.ReadOnlyQuery.map (first ++ ·) (collect next rest)

theorem run_collect (world : Key → List ι) (next : ι → Inquiry ι) (ids : List ι) :
    (run world (collect next ids)).answer =
      ids.flatMap fun i => (run world (next i)).answer := by
  induction ids with
  | nil => rfl
  | cons i rest ih => simp only [collect, run_bind, run_map, List.flatMap_cons, ih]

abbrev Route := List (String × MData)

def patterns (x : MData) : Route → List MData
  | [] => []
  | (f,y) :: more => tuple [sym f, x, y] :: patterns y more

variable (data : ι → Fact) (template : MData)

def selects (k : Key) (i : ι) := (data i).record.offered k.1 k.2

open Classical in
noncomputable def ask (scope : Nat) (K : List (Constraint mkeys [] ()))
    (key : String) (x : MData) : Route → Inquiry ι
  | [] => .pure (if Solvable K then [⟨[], K⟩] else [])
  | (f,y) :: more => .read (f,key) fun ids =>
    collect (fun i =>
      let row := openStoredRow scope (data i).record.row
      let p := tuple [sym f, x, y]
      if (Opened.firing K p template row).Admits X (Opened.initial K p template row) then
        Mettapedia.Machines.ReadOnlyQuery.map
          (List.map fun r : Witness ι => {r with occurrences := i :: r.occurrences})
          (ask (scope + 1) (K ++ Opened.rowEquations row p) (data i).target y more)
      else .pure []) ids

theorem run_ask (ids : List ι) (route : Route) (scope : Nat)
    (K : List (Constraint mkeys [] ())) (key : String) (x : MData)
    (known : EntailsEq K x (sym key)) :
    (run (Append.bucket (selects data) ids) (ask data template scope K key x route)).answer =
      reads ids (fun i => (data i).record.row) template scope K (patterns x route) := by
  classical
  induction route generalizing scope K key x with
  | nil => simp only [ask, run, patterns, reads]
  | cons pair more ih =>
    obtain ⟨f, y⟩ := pair
    rw [ask, run, run_collect, patterns, reads]
    unfold Append.bucket
    let visit := fun i =>
      let row := openStoredRow scope (data i).record.row
      let p := tuple [sym f, x, y]
      if (Opened.firing K p template row).Admits X (Opened.initial K p template row) then
        (reads ids (fun j => (data j).record.row) template (scope + 1)
          (K ++ Opened.rowEquations row p) (patterns y more)).map fun r =>
            {r with occurrences := i :: r.occurrences}
      else []
    trans (ids.filter (selects data (f,key))).flatMap visit
    · apply List.flatMap_congr
      intro i _
      have pinned := @pinned_after scope K (data i).head f (data i).source
        (data i).target x y (data i).premises
      dsimp only [visit]
      split
      · rw [run_map]
        exact congrArg (List.map fun r : Witness ι =>
          {r with occurrences := i :: r.occurrences}) (ih _ _ _ _ pinned)
      · rfl
    · apply (filter_flatMap_eq_iff _ _ _).mpr
      intro i _ emits
      apply (data i).record.covers scope K f key x y known
      by_contra impossible
      simp [visit, Opened.admitted_iff_source, impossible] at emits

/-- Complete the retained computation after any sequence of accepted
changes, beside the rows of linked modules. Its final solutions are the
ordered occurrences and stores of the source semantics, not just a count
or a set of payloads. -/
theorem resumed {ids linked : List ι} {n : ℕ} (route : Route) (scope : Nat)
    (K : List (Constraint mkeys [] ())) (key : String) (x : MData)
    (known : EntailsEq K x (sym key))
    {state : Retained.State Key (List ι) (List (Witness ι))}
    (journey : Append.Journey (selects data) linked
      (ask data template scope K key x route) ids n state) :
    (run (Append.bucket (selects data) (ids ++ linked)) state.2).answer =
      solutions (choices (ids ++ linked) (fun i => (data i).record.row) scope K
        (patterns x route)) := by
  rw [Append.Journey.fresh _ _ _ _ journey]
  exact (resumed_eq_run_same_store _ _ _).1.trans
    ((run_ask data template (ids ++ linked) route scope K key x known).trans
      (reads_eq_solutions ..))

namespace Controls

open Via Edges JoinControl

noncomputable def query := ask record path 0 [] "a" (sym "a") [("edge",y), ("edge",z)]

noncomputable def cut :=
  pausePrefix (Append.bucket (selects record) [0,1]) 1 query

/-- Only the two parallel first edges have been requested. Two new
second edges are visible on resumption; another first edge is not safe. -/
theorem first_read :
    cut.1 = [(("edge","a"),[0,1])] ∧
    Append.accepts (selects record) [2,3] cut = true ∧
    Append.accepts (selects record) [0] cut = false := by
  exact ⟨rfl,rfl,rfl⟩

/-- Of the two later edges, one is a linked module's and the other is added.
Each occurrence of the first pair meets both, in the order of the store. -/
theorem pending_paths :
    (run (Append.bucket (selects record) batch) cut.2).answer.map Selection.occurrences =
      [[0,2],[0,3],[1,2],[1,3]] := by
  have reached : Append.Journey (selects record) [3] query [0,1] 1 cut :=
    .advance (.start [0,1]) [] 1 rfl
  have extended : Append.Journey (selects record) [3] query [0,1,2] 1 cut := by
    have step := reached.advance [2] 0 rfl
    rwa [Retained.resume_zero] at step
  have pages : (run (Append.bucket (selects record) batch) cut.2).answer = _ :=
    resumed record path [("edge",y),("edge",z)] 0 [] "a" (sym "a") (fun _ _ _ => rfl) extended
  rw [pages]
  change (solutions (choices batch _ 0 [] _)).map Selection.occurrences = _
  simp only [patterns]
  rw [← join_exact batch path record 0 [] "edge" "edge" (sym "a") y z]
  exact ordered_pairs

end Controls

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Query.Conjunction.Path
