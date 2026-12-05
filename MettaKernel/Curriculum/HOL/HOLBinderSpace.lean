import Mettapedia.Logic.TierZero.Adequacy.HOLGraphInference
import Mettapedia.Languages.HOLLight.SourceProfile
import Lean.Data.Json

/-! Receiver for an interleaved first-order CeTTa Space specimen.
The receiver fixes its primitive signature, its single axiom grant, the delivered
proof address and the entire expected theorem outside the graph. Every other
term, type, hypothesis, axiom dependency, and inference is read from the wire. -/

namespace HOLBinderSpace
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Logic.TierZero.Adequacy
open HOLGraphInference

private abbrev E := Except String
private def requireValue {α : Type} (why : String) : Option α → E α
  | none => throw why
  | some val => return val

private def index (s : String) : E Nat := requireValue "invalid address" s.toNat?

private def anchor : Option (Sequent × Theorem) := do
  let fn := Ty.function Ty.bool Ty.bool
  let e ← CanonicalTerm.ofDB? (.free ⟨.global "E",fn⟩)
  let f ← CanonicalTerm.ofDB? (.free ⟨.global "F",fn⟩)
  let g ← CanonicalTerm.ofDB? (.free ⟨.global "G",fn⟩)
  let ax : Sequent := ⟨∅, ← e.mkEquality? f⟩
  let premise ← f.mkEquality? g
  let left ← CanonicalTerm.ofDB? (.abs Ty.bool (.app e.term (.bound 0)))
  let right ← CanonicalTerm.ofDB? (.abs Ty.bool (.app g.term (.bound 0)))
  let goal ← left.mkEquality? right
  if valid : ax.isBoolB = true then
    return (ax, ⟨{ax}, by
      intro s h
      have eq : s = ax := Finset.mem_singleton.mp h
      exact eq ▸ (Sequent.isBoolB_eq_true_iff ax).mp valid,
      ⟨{premise},goal⟩⟩)
  else none

inductive Event where
  | syntaxRow (r : HOLSyntaxArena.Row)
  | tableRow (r : TableRow)
  | proof (r : Node)
  | deliver (address : Nat)

private def syntaxEvent (h : HOLSyntaxArena.Head) (xs : List String) : E Event :=
  return .syntaxRow ⟨h, ← xs.mapM index⟩

private def proofOp : List String → E Op
  | ["AXIOM",s] => return .axiom (← index s)
  | ["ASSUME",t] => return .assume (← index t)
  | ["REFL",t] => return .refl (← index t)
  | ["TRANS",p,q] => return .trans (← index p) (← index q)
  | ["MK_COMB",p,q] => return .mkComb (← index p) (← index q)
  | ["ABS",n,ty,p] => return .abs (.global n) (← index ty) (← index p)
  | _ => throw "unknown primitive payload"

private def decode : List String → E Event
  | ["scope"] => syntaxEvent .rootScope []
  | ["op","bool"] => syntaxEvent (.opSymbol (.mk (.global "bool") .undefined)) []
  | ["op","arrow"] => syntaxEvent (.opSymbol TypeOp.function) []
  | ["symbol","equality"] => syntaxEvent (.constSymbol Const.equality) []
  | "tyapp" :: xs => syntaxEvent .tyApp xs
  | "free" :: n :: xs => syntaxEvent (.free (.global n)) xs
  | "term-constant" :: xs => syntaxEvent .constant xs
  | "apply" :: xs => syntaxEvent .app xs
  | "binder" :: xs => syntaxEvent .binder xs
  | "weaken" :: xs => syntaxEvent .weaken xs
  | "bound" :: b :: xs => do syntaxEvent (.bound (← index b)) xs
  | "lambda" :: xs => syntaxEvent .abs xs
  | "sequent" :: c :: hs => return .tableRow (.sequent ⟨← hs.mapM index, ← index c⟩)
  | "assertion" :: s :: deps => return .tableRow (.theoremRow ⟨← index s, ← deps.mapM index⟩)
  | "proof" :: label :: i :: result :: op => return .proof ⟨← proofOp op,← index result,(label,← index i)⟩
  | ["deliver",k] => return .deliver (← index k)
  | _ => throw "unrecognized event"

structure Cursor where
  atoms : HOLSyntaxArena.Cache := #[]
  tables : Tables := {}
  state : ProofExecution.Registered.State := ProofExecution.Registered.empty SourceProfile.primitiveContext
  delivery : Option Nat := none

private def visit (grant : Sequent) (b : HOLLightTransport.Backend) (s : Cursor) (e : Event) : E Cursor := do
  if s.delivery.isSome then throw "event after delivery"
  match e with
  | .syntaxRow r =>
    let v ← requireValue "syntax" (HOLSyntaxArena.step s.atoms r)
    return {s with atoms := s.atoms.push v}
  | .tableRow r =>
    let t ← requireValue "table" (r.apply s.atoms s.tables)
    return {s with tables := t}
  | .proof r =>
    let state ← requireValue "proof" (stepRegistered (fun candidate => candidate = grant) b s.atoms s.tables s.state r)
    return {s with state}
  | .deliver k => return {s with delivery := some k}

private def receive (grant : Sequent) (wanted : Theorem) (b : HOLLightTransport.Backend)
    (events : List Event) : E Unit := do
  let s ← events.foldlM (visit grant b) {}
  unless s.delivery == some 7 do throw "root address"
  let th ← requireValue "missing root" s.state.cache[7]?
  unless th.structuralSame wanted do throw "pinned theorem"
  let expectedParents := [[],[],[0,1],[],[],[3,3],[2,5],[6]]
  let journal := s.state.receipts.toList
  unless journal.map (·.command.parents) == expectedParents &&
      journal.map (·.command.origin) == ((List.range 8).map ("binder" , ·)) do
    throw "pinned proof occurrences"

def checkFile (path : String) : IO Unit := do
  let some (grant, wanted) := anchor | throw (IO.userError "malformed external anchor")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let rows ← IO.ofExcept (Lean.fromJson? (α := List (List String)) json)
  let events ← IO.ofExcept (rows.mapM decode)
  for (label,b) in [("dag",HOLLightTransport.Backend.dag),("flat",.flat),("frames",.frames)] do
    match receive grant wanted b events with
    | .ok () => IO.println s!"{label} accepted"
    | .error e => IO.println s!"{label} refused {e}"

end HOLBinderSpace

def main (args : List String) : IO Unit := do
  match args with
  | [] => throw (IO.userError "expected one or more returned Space snapshots")
  | paths => for path in paths do HOLBinderSpace.checkFile path
