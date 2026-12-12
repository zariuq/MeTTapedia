module

public import Mettapedia.Languages.MeTTa.HE.RawBindingReconciliation

/-!
# The raw reduced match used in HE type inference

The source replaces literal undefined types by a grounded matching
object before the standalone atom match. Variables are handled before
grounded callbacks by the shared matcher. A match is checked for loops
before it is merged on the left of the reached caller; the merged word
is not filtered or required to have a finite valuation.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.RawReducedTypes

open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Spec.Eval.Entry (Value)
open RawBindingScopeExit (Frame graph)
open RawBindingReconciliation (Profile Query Request Reply collectWords nonLooping evaluate queryCovered)

/-- A source view names its internal grounded matching object by its
opaque identity. This is not a spelling of an authored symbol; distinct
grounded objects in the view must have distinct identities. -/
structure UndefinedObject where
  identity : String

def UndefinedObject.token (object : UndefinedObject) : GroundedValue :=
  .custom "Type" ("HE.UndefinedTypeMatch:" ++ object.identity)

theorem UndefinedObject.intrinsic_type (object : UndefinedObject) :
    getGroundedType object.token = .symbol "Type" := rfl

mutual
/-- Replace literals throughout a type before creating the match. The
grounded object remains distinct if a variable captures it. -/
def prepare (object : UndefinedObject) : Atom → Value
  | .symbol name =>
    if Atom.symbol name = Atom.undefinedType then .grounded object.token else .symbol name
  | .var name => .var name
  | .grounded token => .grounded token
  | .expression children => .expression .active (prepareList object children)

def prepareList (object : UndefinedObject) : List Atom → List Value
  | [] => []
  | first :: later => prepare object first :: prepareList object later
end

def matching (object : UndefinedObject) (base : Profile) : Profile :=
  { base with matchGrounded := fun token other =>
      if token = object.token then some [[]] else base.matchGrounded token other }

theorem undefined_hook (object : UndefinedObject) (base : Profile) (other : Value) :
    (matching object base).matchGrounded object.token other = some [[]] := by simp [matching]

theorem other_hook (object : UndefinedObject) (base : Profile) (other : Value) {token : GroundedValue}
    (distinct : token ≠ object.token) :
    (matching object base).matchGrounded token other = base.matchGrounded token other := by simp [matching,distinct]

def query (object : UndefinedObject) (caller : Frame) (actual formal : Atom) : Query Reply :=
  RawBindingReconciliation.matchAndMerge caller (prepare object actual) (prepare object formal) id

theorem run_query (object : UndefinedObject) (read : Request → Reply)
    (caller : Frame) (actual formal : Atom) :
    (run read (query object caller actual formal)).answer =
      (read (.atoms (prepare object actual) (prepare object formal))).bind fun standalone =>
        collectWords (nonLooping standalone) (fun matched => read (.merge matched caller)) := by
  simpa only [query,Option.map_id,id] using
    RawBindingReconciliation.run_matchAndMerge read caller (prepare object actual) (prepare object formal) id

def compare (object : UndefinedObject) (base : Profile) (depth : Nat) (caller : Frame) (actual formal : Atom) :
    Option (List Frame) :=
  let selected := matching object base
  let task := query object caller actual formal
  if queryCovered selected depth task then (run (evaluate selected depth) task).answer else none

theorem completed_iff (object : UndefinedObject) (base : Profile) (depth : Nat)
    (caller : Frame) (actual formal : Atom) (word : List Frame) :
    compare object base depth caller actual formal = some word ↔
      let selected := matching object base
      queryCovered selected depth (query object caller actual formal) = true ∧
        ∃ standalone, evaluate selected depth (.atoms (prepare object actual) (prepare object formal)) = some standalone ∧
          collectWords (nonLooping standalone) (fun matched => evaluate selected depth (.merge matched caller)) = some word := by
  cases covered : queryCovered (matching object base) depth (query object caller actual formal) <;>
    simp [compare,covered,run_query,Option.bind_eq_some_iff]

theorem completed_stable {object : UndefinedObject} {base : Profile} {depth : Nat} {caller : Frame}
    {actual formal : Atom} {word : List Frame} (returned : compare object base depth caller actual formal = some word)
    (extra : Nat) : compare object base (depth + extra) caller actual formal = some word := by
  have covered := ((completed_iff ..).mp returned).1
  have later := RawBindingReconciliation.query_covered_later (matching object base) depth extra _ covered
  have replay := RawBindingReconciliation.query_replay (matching object base) depth extra _ covered
  simpa only [compare,covered,later,ite_true,replay] using returned

/-- Read the actual range through the reached classes. In particular,
a returned grounded undefined object is not reinterpreted as a new
literal, and a cyclic lookup does not fabricate a finite type. -/
def readRange (frame : Frame) (range : Atom) : Atom :=
  (RawBindingReadout.materialize (graph frame) (.ofAtom range)).erase

#print axioms undefined_hook
#print axioms UndefinedObject.intrinsic_type
#print axioms other_hook
#print axioms run_query
#print axioms completed_iff
#print axioms completed_stable

end Mettapedia.Languages.MeTTa.HE.RawReducedTypes
