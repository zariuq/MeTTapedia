module

public import Mettapedia.GSLT.Contracts.ScopedTheoryImports
public import Mettapedia.GSLT.Dynamics.OrderedOccurrenceBodyAlgebra

/-!
# Reading a relation in one context and consuming it in another

A query supplies an ordered snapshot. The receiver identifies each source
occurrence. The calling program gives meaning to its selected fields.
A direct reader can skip instantiation when the observations agree on
the actual snapshot. A singleton query witnesses the converse. The continuation may branch or discard rows.

This is an ungraded law for pure observations. It gives no permission to
reorder a producer's effects, reuse a stale snapshot or erase a fresh name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ContextualQuery

open OrderedOccurrenceBodyAlgebra

variable {Source Id Row Field World Value Answer : Type}

/-- Identity includes the receiving space and a position within its snapshot. -/
structure Occurrence (Source Id Row : Type) where
  source : Source
  id : Id
  row : Row
  deriving DecidableEq

def project (read : Row → Value) (o : Occurrence Source Id Row) :
    Occurrence Source Id Value :=
  ⟨o.source, o.id, read o.row⟩

/-- The caller first receives instantiated rows, then evaluates their projected
fields. A single field can produce several values. -/
def materialized (program : World) (instantiate : Row → Field)
    (observe : World → Segment Field Value)
    (rows : List (Occurrence Source Id Row)) : List (Occurrence Source Id Value) :=
  run (fun o => (observe program o.row).map (fun v => ⟨o.source, o.id, v⟩))
    (rows.map (project instantiate))

/-- If every observed field is inert in the caller, a direct traversal may
enter the continuation once per occurrence. Nothing is required of fields
that never reach this continuation. -/
theorem fuse_inert_fields (program : World) (instantiate : Row → Field)
    (observe : World → Segment Field Value) (read : Row → Value)
    (rows : List (Occurrence Source Id Row))
    (inert : ∀ o ∈ rows, observe program (instantiate o.row) = [read o.row])
    (next : Segment (Occurrence Source Id Value) Answer) :
    run next (materialized program instantiate observe rows) =
      run (fun o => next (project read o)) rows := by
  induction rows with
  | nil => simp [materialized, run]
  | cons o rest ih =>
    have head := inert o (by simp)
    have tail := ih (fun r hr => inert r (List.mem_cons_of_mem _ hr))
    simp only [materialized, run, List.map_cons, List.flatMap_cons, List.flatMap_append,
      project] at tail ⊢
    rw [head, tail]
    simp

/-- A singleton snapshot and a continuation returning the full observation
recover the per-row obligation, including multiplicity. -/
theorem singleton_necessity (program : World) (instantiate : Row → Field)
    (observe : World → Segment Field Value) (read : Row → Value)
    (o : Occurrence Source Id Row)
    (all : ∀ next : Segment (Occurrence Source Id Value) Value,
      run next (materialized program instantiate observe [o]) =
        next (project read o)) :
    observe program (instantiate o.row) = [read o.row] := by
  have h := all (deterministic (fun obs => obs.row))
  rw [run_deterministic_eq_map] at h
  simpa [materialized, run, project, deterministic, Function.comp_def] using h

open Mettapedia.GSLT.Contracts.ScopedTheoryImports.RuleView

variable {Head : Type} [DecidableEq Head]

/-- Only the heads of uncertified occurrences need to be counted. A missing
head records a possible match against any named relation. -/
def uncertifiedHeads (certified : Row → Bool) (entries : List (Entry Head Row)) :=
  (entries.filter fun e => !certified e.body).map Entry.head

/-- Two negative probes decide universal certification on the candidate
view. Open rows under unrelated heads need no inspection by the caller. -/
theorem head_check_iff (name : Head) (certified : Row → Bool)
    (entries : List (Entry Head Row)) :
    (none ∉ uncertifiedHeads certified entries ∧
     some name ∉ uncertifiedHeads certified entries) ↔
      ∀ e ∈ visible name entries, certified e.body = true := by
  constructor
  · rintro ⟨wild, named⟩ e he
    obtain ⟨present, candidate⟩ := List.mem_filter.mp he
    by_contra bad
    have mem : e.head ∈ uncertifiedHeads certified entries :=
      List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨present, by simp [bad]⟩, rfl⟩
    simp [mayAnswer] at candidate
    rcases candidate with h | h
    · exact wild (h ▸ mem)
    · exact named (h ▸ mem)
  · intro good
    have excludes (h : Option Head) (candidate : h = none ∨ h = some name) :
        h ∉ uncertifiedHeads certified entries := by
      intro hit
      obtain ⟨e, present, he⟩ := List.mem_map.mp hit
      obtain ⟨mem, bad⟩ := List.mem_filter.mp present
      have ok := good e (List.mem_filter.mpr ⟨mem, by
        rcases candidate with rfl | rfl <;> simp [mayAnswer, he]⟩)
      simp [ok] at bad
    exact ⟨excludes none (.inl rfl), excludes (some name) (.inr rfl)⟩

/-- Index evidence and the caller's independent interpretation check
compose through the original ordered projection. -/
theorem fuse_certified_view (name : Head)
    (entries : List (Entry Head (Occurrence Source Id Row)))
    (closed : Occurrence Source Id Row → Bool)
    (program : World) (instantiate : Row → Field)
    (observe : World → Segment Field Value) (read : Row → Value)
    (checked : none ∉ uncertifiedHeads closed entries ∧
               some name ∉ uncertifiedHeads closed entries)
    (inert : ∀ o, closed o = true → observe program (instantiate o.row) = [read o.row])
    (next : Segment (Occurrence Source Id Value) Answer) :
    let rows := (visible name entries).map Entry.body
    run next (materialized program instantiate observe rows) =
      run (fun o => next (project read o)) rows := by
  apply fuse_inert_fields
  intro o member
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
  exact inert e.body ((head_check_iff name closed entries).mp checked e he)

theorem open_wildcard_invalidates :
    let rows := [Entry.mk (some true) true, Entry.mk (some false) false]
    let changed := rows ++ [Entry.mk none false]
    some true ∉ uncertifiedHeads id changed ∧
    none ∉ uncertifiedHeads id rows ∧ none ∈ uncertifiedHeads id changed := by
  decide

/-- Change only the caller. The receiver can certify that a stored term
is closed, but its own interpretation does not license a direct read. -/
def exampleMeanings (program : Bool) (x : Nat) : List Nat :=
  if program then [x + 1, x + 2] else [x]

theorem same_rows_different_programs :
    let rows := [Occurrence.mk false 7 3, Occurrence.mk false 9 3]
    materialized false id exampleMeanings rows = rows ∧
    materialized true id exampleMeanings rows =
      [⟨false, 7, 4⟩, ⟨false, 7, 5⟩, ⟨false, 9, 4⟩, ⟨false, 9, 5⟩] := by
  decide

/-- Comparison results have two literal constructors. A stuck call has
a disjoint constructor. A missing result is handled by the host. -/
inductive Key (Term : Type) where
  | truth (b : Bool)
  | stuck (call : Term)

variable {Term Env Body : Type}

/-- Ordered literal arms, carrying the substitution into the selected body. -/
def select (key : Key Term) (env : Env) : List (Bool × Body) → Option (Env × Body)
  | [] => none
  | (b, body) :: rest =>
    match key with
    | .truth v => if b == v then some (env, body) else select key env rest
    | .stuck _ => select key env rest

/-- A first-match lookup suffices. There is no substitution update, even
when several arms have the same literal. -/
theorem literal_selection (key : Key Term) (env : Env) (arms : List (Bool × Body)) :
    select key env arms =
      match key with
      | .truth v => (arms.find? (fun arm => arm.1 == v)).map (fun arm => (env, arm.2))
      | .stuck _ => none := by
  induction arms with
  | nil => cases key <;> rfl
  | cons arm rest ih =>
    rcases arm with ⟨b, body⟩
    cases key with
    | stuck => simpa [select] using ih
    | truth v => cases b <;> cases v <;> simp_all [select, List.find?]

end Mettapedia.GSLT.Dynamics.ContextualQuery
