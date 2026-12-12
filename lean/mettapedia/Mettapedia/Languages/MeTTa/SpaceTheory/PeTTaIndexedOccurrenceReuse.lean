module

public import Mettapedia.GSLT.Memo.IndexedOccurrenceReuse
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaMemoReadRevision

/-!
# A bound-column receipt for a ground edge relation

The source handle contains *all* live rows, including unrelated edges. The
body may read other spaces: their existing validity requirements, and those
of the expression naming the space, are not discharged by the edge receipt.
The query uses the ground-valued `Eval` matcher, not open unification.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaIndexedOccurrenceReuse
open Mettapedia.Machines.Cursor.StampedSnapshots
open Mettapedia.Machines.Cursor.StampedSnapshotsIndex
open Mettapedia.Machines.Cursor.OccurrenceQueryRevisions
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.MeTTa.PeTTa
open Eval SpaceSemantics Bridges.ReadOnlyQuerySource

def encodeRow : List String → Atom
  | [] => .expression []
  | first :: rest => .expression [.symbol "edge", .symbol first, .expression (rest.map .symbol)]

def edgePattern (key name : String) : Atom := .expression [.symbol "edge",.symbol key,.var name]

def allRows (s : State String) : List Atom :=
  (snapshot s.store (start s.store)).filterMap fun slot => slot.map (fun v => encodeRow v.2)

private theorem rejected (caller : Subst) (key name : String) (row : List String)
    (miss : keyMatch (some row) 0 key = false) :
    matchValue caller (edgePattern key name) (encodeRow row) = none := by
  cases row with
  | nil =>
    rw [edgePattern, encodeRow, matchValue_expression_of_not_cons _ _ _ (by simp)]
    simp [matchValue.matchValues]
  | cons first rest =>
    have ne : key ≠ first := by simpa [keyMatch, eq_comm] using miss
    rw [edgePattern, encodeRow, matchValue_expression_of_not_cons _ _ _ (by simp)]
    simp [matchValue.matchValues, matchValue_literal (Literal.symbol _), ne]

def control (caller : Subst) (key name : String) (body : Atom)
    (v : Nat × Tuple String) : Option Control :=
  (matchValue caller (edgePattern key name) (encodeRow v.2)).map (.evaluate · body)

/-- Filtering physical candidates leaves every source body invocation,
including repeated invocations under the same row-local bindings. -/
theorem selected_bodies (s : State String) (caller : Subst) (key name : String) (body : Atom) :
    queryBodies caller (allRows s) (edgePattern key name) body =
      (observe s.store (0,key)).filterMap (control caller key name body) := by
  unfold queryBodies allRows observe sourceQuery
  generalize snapshot s.store (start s.store) = slots
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | none => exact ih
    | some row =>
      by_cases ok : keyMatch (some row.2) 0 key = true
      · simp [selectReply, ok, control, List.filterMap_cons] at ih ⊢
        rw [ih]
      · have no := rejected caller key name row.2 (Bool.eq_false_iff.mpr ok)
        simpa [selectReply, ok, no] using ih

private theorem run_bodies {p : Program} {caller : Subst} {space body pattern : Atom}
    (loc : Single p caller space) (rows : List Atom) (cs : List Control)
    (bodies : Alternatives p cs) (eq : queryBodies caller rows pattern body = cs)
    (state : Effects.State) (locValid : Valid loc.compiled.reads state)
    (read : (Effects.readHandle loc.value >>= state.read) = some rows)
    (other : Valid bodies.reads state) :
    Returns p caller state (.expression [.symbol "match",space,pattern,body]) state bodies.values := by
  subst cs
  apply (Bridges.ReadOnlyQuerySource.query loc rows bodies).returns
  change Valid (loc.compiled.reads ++ [(loc.value,rows)] ++ bodies.reads) state
  simpa only [valid_append, valid_singleton, and_assoc] using And.intro locValid (And.intro read other)

/-- An unchanged predicate revision suffices for the source evaluator's
completed answer even if irrelevant rows *of the very same space* changed. -/
theorem retained_returns_after_edits {p : Program} {caller : Subst} {space body : Atom}
    (loc : Single p caller space) (s : State String) (past : Past s.store)
    (key name : String) (es : List (Edit String))
    (bodies : Alternatives p (queryBodies caller (allRows s) (edgePattern key name) body))
    (limit : Nat) (values : List Atom)
    (saved : PeTTaMemoReadRevision.retain? limit
      (some (Bridges.ReadOnlyQuerySource.query loc (allRows s) bodies)) = some values)
    (same : s.revision (0,key) = (run s es).revision (0,key))
    (state : Effects.State) (locValid : Valid loc.compiled.reads state)
    (read : (Effects.readHandle loc.value >>= state.read) = some (allRows (run s es)))
    (other : Valid bodies.reads state) :
    Returns p caller state (.expression [.symbol "match",space,edgePattern key name,body]) state values := by
  change (if bodies.values.length ≤ limit then some bodies.values else none) = some values at saved
  split at saved
  · cases saved
    apply run_bodies loc _ _ bodies _ state locValid read other
    rw [selected_bodies, selected_bodies, (validate s (0,key) es past).2 same]
  · contradiction

#print axioms selected_bodies
#print axioms retained_returns_after_edits

def edges : State String := run initial [.put ["a","b"],.put ["a","b"]]
def lookupA : Atom := .expression [.symbol "match", .symbol "&self", edgePattern "a" "v", .var "v"]
def published (s : State String) : Option (List Atom) :=
  let state := NamedSpaces.Store.new (allRows s) []
  PeTTaMemoReadRevision.retain? 8
    (Bridges.ReadOnlyQueryExtraction.prepare 12 {equations := [], declarations := []} [] state lookupA)

theorem source_controls :
    published (advance edges (.put ["z","c"])) = some [.expression [.symbol "b"],.expression [.symbol "b"]] ∧
      published (advance edges (.erase 0)) = some [.expression [.symbol "b"]] ∧
      published (initial : State String) = some [] ∧
      published (advance initial (.put ["a","c"])) = some [.expression [.symbol "c"]] := by decide +kernel

#print axioms source_controls
end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaIndexedOccurrenceReuse
