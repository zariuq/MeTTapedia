module

public import Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings.Core

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface
open Mettapedia.Languages.MeTTa.ContextualTransform
open PeTTaStoreSelection (atomFrames selectedRows Removal)
open PeTTaQueryInterpretation (scan joinedRequest)
open AddAtomStep (addRequest addRequest_admitted)
open Unifying (resolve queryJoin queryLegs joinedBodies)
open NamedSpaces (Handle)

/-! ## Examples -/

namespace Controls

def p (value : Atom) : Atom := .expression [.symbol "p", value]
def a : Atom := .symbol "a"
def b : Atom := .symbol "b"
def q : Atom := .symbol "q"

/-- A registry with no function. -/
def registry : SpaceSemantics.Program := { equations := [], declarations := [] }

/-- A store whose own space holds `(p a)`, `q`, `(p b)`. -/
def store : Effects.State := NamedSpaces.Store.new [p a, q, p b] []
def ids : List Row := Row.load 0 [p a, q, p b]

/-- What a request takes, reads and makes. -/
def projectRequest (request : OrderedStore.Publication Atom Row) : List Row × List Row × List Row :=
  (request.selection.taken, request.selection.read, request.selection.made)

/-- The occurrences track the store. -/
theorem ids_track : Tracks rowSupply ids store := tracks_load _

/-- Negative: no occurrences do not track a store that has rows. -/
theorem nothing_does_not_track : ¬ Tracks rowSupply [] store := by
  intro tracks
  have rows := tracks.rows .self [p a, q, p b] rfl
  simp [Supply.rowsAt] at rows

/-- `add-atom` makes one new occurrence in the space, with the next number. -/
theorem adding_makes :
    (ask rowSupply registry ids
      { state := store
        control := .arguments [] (.function "add-atom") [] [.symbol "&self", p q] 0 }).map projectRequest =
      some ([], [], [⟨3, .self, p q⟩]) := by
  decide

/-- `remove-atom` takes the occurrences whose atoms unify with its pattern, and no other. -/
theorem removing_takes :
    (ask rowSupply registry ids
      { state := store
        control := .arguments [] (.function "remove-atom") []
          [.symbol "&self", p (.var "x")] 0 }).map projectRequest =
      some ([⟨0, .self, p a⟩, ⟨2, .self, p b⟩], [], []) := by
  decide

/-- A written `match` reads the occurrences whose atoms unify with its pattern, when the
value of its space has returned. -/
theorem matching_reads :
    (ask rowSupply registry ids
      { state := store
        control := .returned [⟨.symbol "&self", []⟩]
        frames := [.query (p (.var "x")) (.var "x")] }).map projectRequest =
      some ([], [⟨0, .self, p a⟩, ⟨2, .self, p b⟩], []) := by
  decide

/-- Negative: `add-atom` to something that is not a space asks nothing of the store. -/
theorem adding_nowhere_asks_nothing :
    (ask rowSupply registry ids
      { state := store
        control := .arguments [] (.function "add-atom") [] [.grounded (.int 0), p q] 0 }).map projectRequest =
      none := by
  decide

/-- Negative: a call that does not touch a space asks nothing of the store. -/
theorem arithmetic_asks_nothing :
    (ask rowSupply registry ids
      { state := store
        control := .arguments [] (.function "+") []
          [.grounded (.int 1), .grounded (.int 2)] 0 }).map projectRequest = none := by
  decide

/-! ### Whole evaluations -/

def r (value : Atom) : Atom := .expression [.symbol "r", value]

/-- `(add-atom &self (p q))`. -/
def addOne : Atom := .expression [.symbol "add-atom", .symbol "&self", p q]

/-- `(let $x (match &self (p $y) $y) (add-atom &self (r $x)))`. -/
def addEach : Atom :=
  .expression [.symbol "let", .var "x",
    .expression [.symbol "match", .symbol "&self", p (.var "y"), .var "y"],
    .expression [.symbol "add-atom", .symbol "&self", r (.var "x")]]

/-- `(remove-atom &self (p $y))`. -/
def removeEach : Atom := .expression [.symbol "remove-atom", .symbol "&self", p (.var "y")]

/-- `(+ 1 2)`. -/
def sum : Atom := .expression [.symbol "+", .grounded (.int 1), .grounded (.int 2)]

/-- Evaluating one `add-atom` is a word of one make. -/
theorem addOne_requests :
    (requests rowSupply registry 30 (Streaming.enter { state := store } addOne) ids).map projectRequest =
      [([], [], [⟨3, .self, p q⟩])] := by
  cbv

/-- A `match` with two answers, each feeding an `add-atom`: the word is one read of the two
matching occurrences and then one make per answer. Both rows are stored, in one run, though
the two answers bind `$x` differently: the store is shared by the alternatives, their
bindings are not. -/
theorem addEach_requests :
    (requests rowSupply registry 60 (Streaming.enter { state := store } addEach) ids).map projectRequest =
      [([], [⟨0, .self, p a⟩, ⟨2, .self, p b⟩], []),
       ([], [], [⟨3, .self, r a⟩]),
       ([], [], [⟨4, .self, r b⟩])] := by
  cbv

/-- That evaluation completes, and its store is the rows of the run's last occurrences. -/
theorem addEach_store :
    (Streaming.advance registry 60 (Streaming.enter { state := store } addEach)).agenda = [] ∧
    (Streaming.advance registry 60 (Streaming.enter { state := store } addEach)).world.state.core =
      [p a, q, p b, r a, r b] := by
  cbv

/-- Evaluating a `remove-atom` is a word of one take of the matching occurrences. -/
theorem removeEach_requests :
    (requests rowSupply registry 30 (Streaming.enter { state := store } removeEach) ids).map
        projectRequest =
      [([⟨0, .self, p a⟩, ⟨2, .self, p b⟩], [], [])] := by
  cbv

/-- Negative: an evaluation that touches no space has the empty word. -/
theorem sum_requests :
    requests rowSupply registry 30 (Streaming.enter { state := store } sum) ids = [] := by
  cbv

/-- Negative: with no steps taken the word is empty, whatever the expression. The word is
the requests of the steps taken, not of the expression. -/
theorem no_steps_no_requests :
    requests rowSupply registry 0 (Streaming.enter { state := store } addOne) ids = [] := rfl

/-! ### A call reads its equation -/

/-- `(= (double $x) (+ $x $x))` as a stored row. -/
def doubleEquation : Atom :=
  .expression [.symbol "=", .expression [.symbol "double", .var "x"],
    .expression [.symbol "+", .var "x", .var "x"]]

/-- The registry of a program with that one function. -/
def doubling : SpaceSemantics.Program :=
  { equations := [⟨"double", [.var "x"], .expression [.symbol "+", .var "x", .var "x"]⟩],
    declarations := [] }

def codeStore : Effects.State := NamedSpaces.Store.new [p a, doubleEquation] []
def codeIds : List Row := Row.load 0 [p a, doubleEquation]

/-- `(double 4)`. -/
def callDouble : Atom := .expression [.symbol "double", .grounded (.int 4)]

/-- `(triple 4)`. -/
def callTriple : Atom := .expression [.symbol "triple", .grounded (.int 4)]

/-- Evaluating a call of a stored equation is a word of one read of the equation's row,
and the evaluation answers with the equation's body. -/
theorem callDouble_requests :
    (requests rowSupply doubling 30 (Streaming.enter { state := codeStore } callDouble)
        codeIds).map projectRequest = [([], [⟨1, .self, doubleEquation⟩], [])] ∧
    Streaming.values (Streaming.advance doubling 30
      (Streaming.enter { state := codeStore } callDouble)) = [.grounded (.int 8)] := by
  cbv

/-- Negative: a call of a name with no equation asks nothing and is data. -/
theorem callTriple_requests :
    requests rowSupply doubling 30 (Streaming.enter { state := codeStore } callTriple)
        codeIds = [] ∧
    Streaming.values (Streaming.advance doubling 30
      (Streaming.enter { state := codeStore } callTriple)) = [callTriple] := by
  cbv

end Controls

end Mettapedia.Languages.MeTTa.PeTTa.RunsAsFirings
