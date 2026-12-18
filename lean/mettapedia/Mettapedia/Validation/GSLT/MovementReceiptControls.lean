module

public import Mettapedia.Validation.GSLT.MovementReceiptJudgments

/-!
# Controls for heterogeneous member paths

Inspect the original declaration names and full typed steps in the
replayed record. Mutations act on the parsed proof, updating both
printed copies of a computed parent. They exercise the child order,
scope, evidence references, element annotations and intermediate types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.MovementReceipt

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open LbnfDecode (Decode)
open Motion (Theory Query Record Ticket)

variable (T : Motion.Theory)

namespace Controls

open DependentMovement (literal)

def labels (p : Record T) : List String := p.filterMap fun
  | .enter (.inl (.inl ⟨.site i ..,_⟩)) => some (T.original i).statement.name
  | _ => none

def paths (p : Record T) : List (List (Query T)) := p.filterMap fun
  | .enter (.inr qs) => some qs
  | _ => none

def route (name : String) : List (Query T) :=
  let v : Term 0 := literal name
  let start : Motion.Endpoint 0 := ⟨literal "Item",.app (literal "Probe") v⟩
  let middle : Motion.Endpoint 0 := ⟨literal "Mid",.app (literal "Pass") v⟩
  let finish : Motion.Endpoint 0 := ⟨literal "Verdict",literal "Done"⟩
  [⟨0,.nil,[],.step start middle⟩,⟨0,.nil,[],.step middle finish⟩]

def exactVisits (proof : Result T) (roots visits : List String) : Bool :=
  let steps := visits.flatMap fun x => ["Start",if x == "A" then "Finish" else "Other"]
  labels T proof.2.record == roots ++ steps && paths T proof.2.record == visits.map (route T)

mutual
def alter (change : Atom → Atom) : Atom → Atom
  | .expression xs => change (.expression (alterAll change xs))
  | a => change a

def alterAll (change : Atom → Atom) : List Atom → List Atom
  | [] => []
  | x :: xs => alter change x :: alterAll change xs
end

def each (f : List Atom → List Atom) : Atom → Atom
  | .expression (.symbol "each-proof" :: ps) => .expression (.symbol "each-proof" :: f ps)
  | a => a

def wrongLabel : Atom → Atom
  | .expression (.symbol "rewrite" :: .grounded (.string "Start") :: tail) =>
    .expression (.symbol "rewrite" :: .grounded (.string "Other") :: tail)
  | a => a

def wrongEnd : Atom → Atom
  | .expression [.symbol "prove",sorts,x,.symbol "~>*",_,steps] =>
    let empty := Atom.expression [.expression [.symbol "HashSet",.grounded (.string "Item")]]
    let different := Atom.expression [.grounded (.string "Test"),empty]
    .expression [.symbol "prove",sorts,x,.symbol "~>*",different,steps]
  | a => a

def wrongType : Atom → Atom
  | .grounded (.string "Mid") => .grounded (.string "Item")
  | a => a

def tampered (raw : List Atom) (change : Atom → Atom) (refused : List Atom → Bool) :=
  let altered := alterAll change raw
  altered != raw && refused altered

abbrev Tests := List (String × Bool)

def question (name : String) (raw : List Atom) : Decode Tests := do
  let answer ← derive T name raw
  if name == "bad" then return [("blocked member refused",answer.isNone)]
  let some proof := answer | throw s!"no derivation for {name}"
  let denied := fun (xs : List Atom) => !(derive T name xs).isOk
  let reject (f : Atom → Atom) := tampered raw f denied
  match name with
  | "good" => return [
      ("single path",exactVisits T proof ["Good","Every"] ["A"]),
      ("switched label",reject wrongLabel),
      ("missing visit",reject (each fun _ => [])),
      ("changed path target",reject wrongEnd),
      ("mistyped intermediate",reject wrongType),
      ("non-root rewrite",reject fun
        | .expression [.symbol "at"] => .expression [.symbol "at",.grounded (.int 0)]
        | a => a),
      ("nonempty caller",reject fun
        | .expression [.symbol "context"] => .expression [.symbol "context",.symbol "unexpected"]
        | a => a),
      ("unbound fresh name",reject fun
        | .expression [.symbol "fresh",a,_] => .expression [.symbol "fresh",a,.grounded (.int 1)]
        | a => a),
      ("wrong inference label",reject fun | .symbol "Good" => .symbol "Pair" | a => a),
      ("altered evidence copy",reject fun
        | .expression [.symbol "proof",_] => .expression [.symbol "proof",.symbol "unexpected"]
        | a => a),
      ("wrong inference ordinal",reject fun
        | .expression (.symbol "inference" :: s :: _ :: tail) =>
          .expression (.symbol "inference" :: s :: .grounded (.int 2) :: tail)
        | a => a),
      ("circular parent",reject fun
        | .expression [.symbol "parents",_] => .expression [.symbol "parents",.grounded (.int 2)]
        | a => a)]
  | "empty" => return [
      ("empty set",exactVisits T proof ["Empty","Every"] []),
      ("absent traversal",reject fun
        | .expression [.symbol "premises",_] => .expression [.symbol "premises"]
        | a => a),
      ("mistyped empty literal",reject fun
        | .grounded (.string "Item") => .grounded (.string "Mid")
        | a => a)]
  | "pair" => return [
      ("two different routes",exactVisits T proof ["Pair","Every"] ["A","C"]),
      ("reversed routes",reject (each List.reverse)),
      ("missing second visit",reject (each (·.take 1))),
      ("repeated first visit",reject (each fun ps => ps.take 1 ++ ps.take 1))]
  | "twice" => return [
      ("one set visit",exactVisits T proof ["Twice","Every"] ["A"]),
      ("invented set visit",reject (each fun ps => ps ++ ps))]
  | _ => throw s!"unknown example {name}"

/-- A direct query publishes the same answer and evidence table.
A derivation additionally exposes the sequent of each node. -/
def published (name : String) (rows derivation : List Atom) : Decode Tests := do
  let visible := derivation.filter fun
    | .expression (.symbol "derivation" :: _) => false
    | _ => true
  return (s!"{name} query evidence",rows == visible) :: (← question T name derivation)

def vectorGoal := "(prove \"Verdict\" (\"ListTest\" ((Vec \"Item\") (\"A\") (\"A\"))) ~> (\"Done\"))"

def vector (raw : List Atom) : Decode Tests := do
  let [request] ← parse vectorGoal | throw "invalid vector request"
  let proof ← direct T request raw
  let reject := fun change => tampered raw change fun xs => !(direct T request xs).isOk
  return [("two vector visits",exactVisits T proof ["AllSlots"] ["A","A"]),
    ("lost vector slot",reject (each (·.take 1))),
    ("repeated vector slot",reject (each fun ps => ps ++ ps.take 1)),
    ("wrong vector intermediate",reject wrongType)]

end Controls
end Mettapedia.Validation.GSLT.MovementReceipt
