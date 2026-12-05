import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestTransferControls

/-! Portable observations for scoped transfers, late aliases and prefix
queries. A malformed fixture is an error, never a successful refusal. -/
namespace OpenRestVectors
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.CanonicalBags
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

def kind : String → Except String CollType
  | "bag" => pure .hashBag | "seq" => pure .vec | "set" => pure .hashSet
  | s => throw s!"unknown collection kind {s}"

def term : Nat → SExpr → Except String Pattern
  | 0,_ => throw "invalid term size"
  | _+1,.atom name => pure (.fvar name)
  | _+1,.list [.atom "v",.atom i] => do
    let some n := i.toNat? | throw "expected a variable index"
    return .bvar n
  | n+1,.list [.atom "lam",x] => return .lambda none (← term n x)
  | n+1,.list [.atom "pair",x,y] => return .apply "pair" [← term n x,← term n y]
  | n+1,.list (.atom "open" :: .atom k :: .atom r :: xs) => return .collection (← kind k) (← xs.mapM (term n)) (some r)
  | n+1,.list (.atom k :: xs) => return .collection (← kind k) (← xs.mapM (term n)) none
  | _,_ => throw "invalid test term"

def parse (s : String) : Except String Pattern := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  term (s.length + 1) stx

structure Move where
  name : String
  sourceDepth : Nat
  targetDepth : Nat
  capture : List String
  supply : List String
  kind : String
  source : String
  expected : Option String
  deriving FromJson
structure ClassEdit where
  name : String
  inputs : List String
  substitution : List String
  tail : List String
  old : String
  newValue : String
  safe : Bool
  early : Option String
  late : Option String
  deriving FromJson
structure Query where
  name : String
  kind : String
  known : List String
  tail : List String
  accepted : List String
  collected : List String
  count : Nat
  exists_ : Bool
  sameCollect : Bool
  sameExists : Bool
  deriving FromJson
structure Site where
  name : String
  policy : String
  sourceBinder : String
  targetBinder : String
  targetElement : String
  members : List String
  actual : List String
  expected : List String
  deriving FromJson
structure Suite where
  version : Nat
  moves : List Move
  edits : List ClassEdit
  queries : List Query
  sites : List Site
  deriving FromJson

def move (m : Move) : Except String Bool := do
  let got := ScopedRestReadback.transfer m.sourceDepth m.targetDepth (← m.capture.mapM parse) (← m.supply.mapM parse)
    (← kind m.kind) (← parse m.source)
  return decide (got = (← m.expected.mapM parse))

def edit (v : ClassEdit) : Except String Bool := do
  let xs ← v.inputs.mapM parse
  let tail ← v.tail.mapM parse
  let args ← v.substitution.mapM parse
  let old ← parse v.old
  let new_ ← parse v.newValue
  let f := ContextSubstitution.substitute (fun i => args[i]?.getD (.bvar i))
  let ref (s : Option String) := s.mapM (fun x => canon <$> parse x)
  let early ← ref v.early
  let late ← ref v.late
  return OpenMemberEdits.earlyAllowed f xs tail old new_ == v.safe &&
    decide (OpenMemberEdits.early f xs tail old new_ = early) && decide (OpenMemberEdits.late f xs tail old new_ = late)

def query (v : Query) : Except String Bool := do
  let k ← kind v.kind
  let xs ← v.known.mapM parse
  let tail ← v.tail.mapM parse
  let wanted ← v.collected.mapM parse
  let allowed := (← v.accepted.mapM parse).map canon
  let p := fun x => decide (x ∈ allowed)
  let result := OpenCollectionQueries.collect k p (xs++tail)
  -- Fixture order is observable for a sequence, not for a set or bag.
  return decide (result = arrange k (wanted.map canon)) &&
    OpenCollectionQueries.count k p (xs++tail) == v.count && OpenCollectionQueries.exists_ p (xs++tail) == v.exists_ &&
    OpenCollectionQueries.addsNothing k p xs tail == v.sameCollect &&
    (OpenCollectionQueries.exists_ p (xs++tail) == OpenCollectionQueries.exists_ p xs) == v.sameExists

def site (v : Site) : Except String Bool := do
  let sort (s : String) : Except String TypeExpr := if s = "A" || s = "B" then pure (.base s) else throw "bad test sort"
  let perm ← match v.policy with
    | "all" => pure GeneralTypedSites.OperationalPermissions.all
    | "root" => pure GeneralTypedSites.OperationalPermissions.rootOnly
    | _ => throw "bad placement policy"
  let got := RestTransferControls.choices perm (← sort v.sourceBinder) (← sort v.targetBinder) (← sort v.targetElement)
    (← v.members.mapM parse) (← v.actual.mapM parse)
  return decide (got = (← v.expected.mapM parse))

def check (s : Suite) : Except String Nat := do
  if s.version != 1 || s.moves.isEmpty || s.edits.isEmpty || s.queries.isEmpty || s.sites.isEmpty then throw "unsupported or empty suite"
  for v in s.moves do unless ← move v do throw s!"transfer: {v.name}"
  for v in s.edits do unless ← edit v do throw s!"set edit: {v.name}"
  for v in s.queries do unless ← query v do throw s!"query: {v.name}"
  for v in s.sites do unless ← site v do throw s!"typed site: {v.name}"
  return s.moves.length+s.edits.length+s.queries.length+s.sites.length
end OpenRestVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one open-rest fixture")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let suite ← IO.ofExcept (Lean.fromJson? (α := OpenRestVectors.Suite) json)
  let n ← IO.ofExcept (OpenRestVectors.check suite)
  IO.println s!"{n} open collection conformance vectors passed"
