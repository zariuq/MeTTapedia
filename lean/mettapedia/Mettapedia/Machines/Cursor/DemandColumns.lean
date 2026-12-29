module

public import Mettapedia.Machines.Cursor.RigidPosting

/-!
# An ordered column built on first use

Outer and structural keys can be built together after insertion.
A missing key on either side keeps the candidate. A row can have
different evidence at each depth. A completed index enumerates the
same surviving occurrences as filtering the row log in place.
A failed construction offers the original scan.

The visit of a refuted row must be silent. Visits of possible matches
can include all the effects of the continuation. A pinned read keeps
its own ordered positions when the column is extended or dropped.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.DemandColumns

open TermPathPosting (Term)
open RigidPosting

abbrev Row := Nat × Term

/-- Different depths share the same ordered store. The work bound
on a projection may make a key unavailable at an individual row. -/
structure Column where
  projection : Bool → Projection
  ready : Bool → Row → Bool

def keep (c : Column) (deep : Bool) (q : Term) (r : Row) : Bool :=
  !c.ready deep r || candidate (c.projection deep) q r.2

variable {meets : Nat → Nat → Prop} {c : Column} {depth : Bool} {q : Term} {r : Row}

theorem keep_match (good : Admissible meets (c.projection depth))
    (ok : Matches meets q r.2) : keep c depth q r = true := by
  simp [keep, matches_candidate good ok]

abbrev Index := Bool → Term → List Row

def Valid (c : Column) (rows : List Row) (index : Index) : Prop :=
  ∀ d query, index d query = rows.filter (keep c d query)

def empty : Index := fun _ _ => []

def enter (c : Column) (front : Bool) (r : Row) (index : Index) : Index :=
  fun d query =>
    if keep c d query r then
      if front then r :: index d query else index d query ++ [r]
    else index d query

variable {rows : List Row} {index : Index}

theorem valid_empty (c : Column) : Valid c [] empty := by
  intro d query
  simp [empty]

theorem extend_front (h : Valid c rows index) (x : Row) :
    Valid c (x :: rows) (enter c true x index) := by
  intro d query
  cases eq : keep c d query x <;> simp [enter, eq, h d query]

theorem extend_back (h : Valid c rows index) (x : Row) :
    Valid c (rows ++ [x]) (enter c false x index) := by
  intro d query
  cases eq : keep c d query x <;> simp [enter, List.filter_append, eq, h d query]

/-- Replay the chain from first to last using ordinary back insertion. -/
def build (c : Column) (rows : List Row) : Index :=
  rows.foldl (fun atRow x => enter c false x atRow) empty

theorem built_valid (c : Column) (rows : List Row) : Valid c rows (build c rows) := by
  suffices ∀ (more acc : List Row) (idx : Index), Valid c acc idx →
      Valid c (acc ++ more) (more.foldl (fun atRow x => enter c false x atRow) idx) by
    simpa [build] using this rows [] empty (valid_empty c)
  intro more
  induction more with
  | nil => simp
  | cons x xs ih =>
    intro acc idx valid
    simpa [List.append_assoc] using ih (acc ++ [x]) _ (extend_back valid x)

theorem offer_exact (c : Column) (rows : List Row) (depth : Bool) (query : Term) :
    build c rows depth query = rows.filter (keep c depth query) :=
  built_valid c rows depth query

theorem update_after_build (c : Column) (rows : List Row) (first last : Row) :
    enter c false last (enter c true first (build c rows)) =
      build c (first :: rows ++ [last]) := by
  funext d query
  exact (extend_back (extend_front (built_valid c rows) first) last d query).trans
    (offer_exact c _ d query).symm

variable {S : Type} {request : Read S}

def observe (request : Read S) (depth : Bool) : Option Index → S
  | none => request.rows.foldl request.visit request.first
  | some idx => (idx depth request.query).foldl request.visit request.first

theorem read_complete (valid : Valid c request.rows index)
    (good : Admissible meets (c.projection depth)) (quiet : Silent meets request) :
    observe request depth (some index) = scan request := by
  rw [observe, valid, scan]
  suffices ∀ (xs : List Row) (s : S),
      (xs.filter (keep c depth request.query)).foldl request.visit s =
        xs.foldl request.visit s from this _ _
  intro xs
  induction xs with
  | nil => exact fun _ => rfl
  | cons row rest ih =>
    intro s
    cases selected : keep c depth request.query row with
    | true => simpa [selected] using ih (request.visit s row)
    | false =>
      have impossible : ¬ Matches meets request.query row.2 := by
        intro found
        cases selected.symm.trans (keep_match good found)
      simpa [selected, quiet s row impossible] using ih s

def publish (c : Column) (rows : List Row) (room : Nat) : Option Index :=
  if rows.length ≤ room then some (build c rows) else none

theorem refusal_is_scan (c : Column) (depth : Bool) (room : Nat)
    (small : room < request.rows.length) :
    observe request depth (publish c request.rows room) = scan request := by
  simp [publish, Nat.not_le.mpr small, observe, scan]

theorem opening_preserves_order (good : Admissible meets (c.projection depth))
    (quiet : Silent meets request) (room : Nat) :
    observe request depth (publish c request.rows room) = scan request := by
  rcases Nat.lt_or_ge room request.rows.length with small | enough
  · exact refusal_is_scan c depth room small
  rw [publish, ite_eq_left enough]
  exact read_complete (built_valid c _) good quiet

/-- A reader pins the selected sequence at entry. Later additions
do not enter its original birth interval. -/
theorem pinned_read (c : Column) (depth : Bool) (q : Term) (rows : List Row)
    (first last : Row) (bound : Nat) (past : ∀ r ∈ rows, r.1 < bound)
    (front : bound ≤ first.1) (back : bound ≤ last.1) :
    ((build c (first :: rows ++ [last])) depth q).filter (fun x => decide (x.1 < bound)) =
      build c rows depth q := by
  rw [offer_exact, offer_exact, List.filter_append, List.filter_append]
  have ok : ∀ x ∈ rows.filter (keep c depth q), decide (x.1 < bound) = true :=
    fun x hx => decide_eq_true (past x (List.mem_filter.mp hx).1)
  cases hf : keep c depth q first <;> cases hl : keep c depth q last <;>
    simp [hf, hl, Nat.not_lt_of_ge front, Nat.not_lt_of_ge back,
      List.filter_eq_self.mpr ok]

theorem partial_build_loses_a_match :
    let r : Row := (7, .key 2)
    let query : Read Nat := ⟨.key 2, [r,r], 0, fun n _ => n + 1⟩
    observe query false (some fun _ _ => [r]) ≠ scan query := by decide

end Mettapedia.Machines.Cursor.DemandColumns
