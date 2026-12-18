module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTaConjunction
public import Mettapedia.Data.List.OrderedPrefilter

/-!
# Indexed contextual reads with the caller's bindings

An index sees the scope and the constraints of the particular prefix.
It may offer extra occurrences. The original firing still opens and
checks the row. The comparison retains the ordered witnesses and their
entire stores, not just the number of completed branches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Query.Conjunction

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration NativeQuery.MatchKernel
open Mettapedia.Data.List.OrderedPrefilter

variable {ι : Type} (rows : List ι) (label : ι → Row mkeys [] ()) (template : MData)

abbrev Offer (ι : Type) := Nat → List (Constraint mkeys [] ()) → MData → ι → Bool

open Classical in
noncomputable def indexed (offer : Offer ι) (scope : Nat) (K : List (Constraint mkeys [] ())) :
    List MData → List (Selection mkeys [] () ι)
  | [] => if Solvable K then [⟨[], K⟩] else []
  | p :: ps => (rows.filter (offer scope K p)).flatMap fun i =>
    let row := openStoredRow scope (label i)
    if (Opened.firing K p template row).Admits X (Opened.initial K p template row) then
      (indexed offer (scope + 1) (K ++ Opened.rowEquations row p) ps).map fun r =>
        { r with occurrences := i :: r.occurrences }
    else []

/-- A common pruning rule for all suffixes has to work for a caller who
stops immediately. This forces coverage of every locally viable occurrence.
Conversely no knowledge of the rest of the computation is required. -/
theorem indexed_exact_iff (offer : Offer ι) :
    (∀ scope K ps, indexed rows label template offer scope K ps =
      solutions (choices rows label scope K ps)) ↔
    ∀ scope K p i, i ∈ rows →
      Solvable (K ++ Opened.rowEquations (openStoredRow scope (label i)) p) →
      offer scope K p i = true := by
  classical
  simp_rw [← reads_eq_solutions rows label template]
  constructor
  · intro same scope K p i mem viable
    have once := same scope K [p]
    rw [indexed, reads] at once
    simp only [indexed, reads, Opened.admitted_iff_source] at once
    apply (filter_flatMap_eq_iff _ _ _).mp once i mem
    simp [viable]
  · intro cover scope K ps
    induction ps generalizing scope K with
    | nil => rw [indexed, reads]
    | cons p ps ih =>
      rw [indexed, reads]
      simp only [ih, Opened.admitted_iff_source]
      apply (filter_flatMap_eq_iff _ _ _).mpr
      intro i mem yields
      apply cover scope K p i mem
      by_contra impossible
      simp [impossible] at yields

open SourceLanguage.Toolkit Mettapedia.OSLF.Binding.ContextualFamily

/-- Only the first two fields are indexed. The payload and even the row's
own premises may mention contextual variables. -/
structure KeyedRow where
  head : String
  key : String
  payload : MData
  premises : List (Constraint mkeys [] ()) := []

def KeyedRow.row (r : KeyedRow) : Row mkeys [] () :=
  ⟨tuple [sym r.head, sym r.key, r.payload], r.premises⟩

def KeyedRow.offered (head key : String) (r : KeyedRow) : Bool :=
  r.head == head && r.key == key

private theorem eq_sym {V : Type} {arity : V → MetaArity MSig} {a b : String}
    (h : symAt (target := arity) (Δ := []) a = symAt b) : a = b := by
  injection h with _ _ op
  simpa using op

theorem KeyedRow.covers (r : KeyedRow) (scope : Nat) (K : List (Constraint mkeys [] ()))
    (head key : String) (column value : MData) (pinned : EntailsEq K column (sym key))
    (live : Solvable (K ++ Opened.rowEquations (openStoredRow scope r.row)
      (tuple [sym head, column, value]))) : offered head key r = true := by
  obtain ⟨V, arity, point, model⟩ := live
  obtain ⟨prior, current⟩ := (models_append point _ _).mp model
  have known := pinned arity point prior
  have read := current _ (List.mem_append_right _ (List.mem_singleton_self _))
  change tupleAt [symAt head, instantiate point column, instantiate point value] =
    tupleAt [symAt r.head, symAt r.key, instantiate point
      (instantiate (storedOpening scope) r.payload)] at read
  obtain ⟨same, agrees, _⟩ := tuple3_inj read
  have h := eq_sym same
  have k := eq_sym (known.symm.trans agrees)
  simp [offered, h, k]

/-- A single probe after a caller has determined a column. The original
pattern is still checked, including the payload and every row premise. -/
theorem pinned_read (data : ι → KeyedRow) (scope : Nat) (K : List (Constraint mkeys [] ()))
    (head key : String) (column value : MData) (pinned : EntailsEq K column (sym key)) :
    reads (rows.filter fun i => (data i).offered head key) (fun i => (data i).row)
      template scope K [tuple [sym head, column, value]] =
    reads rows (fun i => (data i).row)
      template scope K [tuple [sym head, column, value]] := by
  classical
  simp only [reads, Opened.admitted_iff_source]
  apply (filter_flatMap_eq_iff _ _ _).mpr
  intro i _ yields
  apply (data i).covers scope K head key column value pinned
  by_contra impossible
  simp [impossible] at yields

/-- After reading a rigid payload, the next key follows from the actual
prefix equations. This works even when the caller supplied a compound
contextual pattern instead of a fresh variable. -/
theorem pinned_after (scope : Nat) (K : List (Constraint mkeys [] ()))
    (head wanted key payload : String) (arg column : MData)
    (premises : List (Constraint mkeys [] ())) :
    EntailsEq (K ++ Opened.rowEquations
      (openStoredRow scope (KeyedRow.row ⟨head, key, sym payload, premises⟩))
      (tuple [sym wanted, arg, column])) column (sym payload) := by
  intro V arity point model
  have current := ((models_append point _ _).mp model).2
  have read := current _ (List.mem_append_right _ (List.mem_singleton_self _))
  change tupleAt [symAt wanted, instantiate point arg, instantiate point column] =
    tupleAt [symAt head, symAt key, symAt payload] at read
  exact (tuple3_inj read).2.2

/-- A two-relation join. Each first occurrence supplies its own key.
Parallel occurrences with the same fields need not have the same premises. -/
structure Fact where
  head : String
  source : String
  target : String
  premises : List (Constraint mkeys [] ()) := []

def Fact.record (r : Fact) : KeyedRow := ⟨r.head, r.source, sym r.target, r.premises⟩

open Classical in
noncomputable def join (data : ι → Fact) (scope : Nat) (K : List (Constraint mkeys [] ()))
    (f g : String) (x y z : MData) : List (Selection mkeys [] () ι) :=
  rows.flatMap fun i =>
    let row := openStoredRow scope (data i).record.row
    let p := tuple [sym f, x, y]
    if (Opened.firing K p template row).Admits X (Opened.initial K p template row) then
      (reads (rows.filter fun j => (data j).record.offered g (data i).target)
        (fun j => (data j).record.row) template (scope + 1)
        (K ++ Opened.rowEquations row p) [tuple [sym g, y, z]]).map fun r =>
          { r with occurrences := i :: r.occurrences }
    else []

theorem join_exact (data : ι → Fact) (scope : Nat) (K : List (Constraint mkeys [] ()))
    (f g : String) (x y z : MData) :
    join rows template data scope K f g x y z =
    solutions (choices rows (fun i => (data i).record.row) scope K
      [tuple [sym f, x, y], tuple [sym g, y, z]]) := by
  classical
  rw [← reads_eq_solutions rows _ template, reads, join]
  apply List.flatMap_congr
  intro i _
  have known := @pinned_after scope K (data i).head f (data i).source
    (data i).target x y (data i).premises
  dsimp only
  split
  · exact congrArg (List.map fun r : Selection mkeys [] () ι =>
      { r with occurrences := i :: r.occurrences })
      (pinned_read rows template (fun j => (data j).record) (scope + 1) _
        g (data i).target y z known)
  · rfl

namespace JoinControl

open Via Edges

def ab : Fact := ⟨"edge", "a", "b", []⟩
def bc : Fact := ⟨"edge", "b", "c", []⟩

/-- Distinct labels for two copies of each edge. -/
def batch : List Nat := [0, 1, 2, 3]
def record (n : Nat) := if n < 2 then ab else bc

theorem ordered_pairs :
    (join batch path record 0 [] "edge" "edge" (sym "a") y z).map Selection.occurrences =
      [[0, 2], [0, 3], [1, 2], [1, 3]] := by
  rw [join_exact]
  have yes := path_answer.1
  have wrong := wrong_start
  have clash := incompatible_middle
  have left : ab.record.row = fact := rfl
  have right : bc.record.row = second := rfl
  unfold pair edge at yes wrong clash
  simp [batch, record, solutions, choices, List.flatMap_cons, left, right,
    yes, wrong, clash]

/-- Reusing the start key instead of the column established by the first
read loses both surviving occurrence witnesses on the very same snapshot. -/
theorem stale_column :
    let K := Opened.rowEquations (openStoredRow 0 fact) (edge (sym "a") y)
    let run := fun rs => (reads rs (fun i => (record i).record.row) path 1 K
      [edge y z]).map Selection.occurrences
    run (batch.filter fun i => (record i).record.offered "edge" "a") = [] ∧
    run batch = [[2], [3]] := by
  have yes := path_answer.1
  have clash := incompatible_middle
  have left : ab.record.row = fact := rfl
  have right : bc.record.row = second := rfl
  have stale : (batch.filter fun i => (record i).record.offered "edge" "a") = [0, 1] := by
    decide
  unfold pair at yes clash
  simp only [stale, reads_eq_solutions]
  simp [batch, record, solutions, choices, List.flatMap_cons, left, right, yes, clash]

end JoinControl

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Query.Conjunction
