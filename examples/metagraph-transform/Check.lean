import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiringControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.InterchangeControls

/-! Read the conformance inputs, compute the result with the scoped matcher
or finite admission checker, and compare it with the supplied observation.
A malformed term is a fixture error, never a successful refusal test. -/
namespace TransformVectors
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualBinding.Controls
open RuleSyntax.Metagraph
open RuleDomains.Interchange (contribution)
open ScopedRuleUse.Tests (lam)
local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)

structure Move where
  name : String
  sourcePath : List Nat
  targetPath : List Nat
  sourceDepth : Nat
  targetDepth : Nat
  capture : List String
  supply : List String
  expected : Option String
  deriving FromJson

structure Swap where
  first : Nat
  second : Nat
  allowed : Bool
  deriving FromJson

structure Suite where
  version : Nat
  root : String
  moves : List Move
  swaps : List Swap
  deriving FromJson

def variableAt : (ctx : List Unit) → Nat → Option (Var ctx ())
  | [],_ => none
  | ()::_,0 => some .zero
  | ()::xs,i+1 => Var.succ <$> variableAt xs i

def term (ctx : List Unit) : SExpr → Except String (Term extended ctx ())
  | .atom "unit" => pure (.op (.inl .constant) .nil)
  | .list [.atom "v",.atom ix] => do
    let some v := ix.toNat?.bind (variableAt ctx) | throw s!"unscoped variable {ix}"
    return .var v
  | .list [.atom "lam",body] => return lam (← term (()::ctx) body)
  | .list [.atom "pair",l,r] => return pair (← term ctx l) (← term ctx r)
  | _ => throw "expected unit, (v index), (lam body), or (pair left right)"
termination_by e => sizeOf e
decreasing_by all_goals simp_wf; omega

def parse (ctx : List Unit) (text : String) : Except String (Term extended ctx ()) := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta text).mapError (·.render)
  term ctx stx

def args (ctx : List Unit) : (xs : List String) →
    Except String (PartTransfer.Spine extended (List.replicate xs.length ()) ctx)
  | [] => pure .nil
  | x::xs => return .cons (← parse ctx x) (← args ctx xs)

def checkMove (host : Term extended [] ()) (v : Move) : Except String Bool := do
  let cs ← args (List.replicate v.sourceDepth ()) v.capture
  let actual ← args (List.replicate v.targetDepth ()) v.supply
  if same : v.supply.length = v.capture.length then
    let us : PartTransfer.Spine extended (List.replicate v.capture.length ()) (List.replicate v.targetDepth ()) :=
      same ▸ actual
    let got := (ScopedRuleUse.run? (S := base) (d := declaration) (v.capture.length,0)
      host v.sourcePath host v.targetPath cs us).map Prod.snd
    let code (t : Term extended [] ()) := Presentation.Payloads.termPattern
      (Presentation.Intrinsic.lower ScopedTransferFiring.Tests.heads t)
    let wanted ← v.expected.mapM (parse [])
    return decide (got.map code = wanted.map code)
  else throw "capture and use have different arities"

open RuleDomains.Interchange.Examples (source middle spec)
open RuleDomains.Interchange.Ground (audit consistent)
open RuleDomains.Controls (ground)
open Publication RulePositions

def side : Nat → Except String Bool
  | 0 => pure true
  | 1 => pure false
  | _ => throw "the test parent has only ports 0 and 1"

def checkSwap (v : Swap) : Except String Bool := do
  let l ← side v.first
  let r ← side v.second
  let u := spec l
  let w := spec r
  let ok := consistent (contribution ground anywhere source u.event ++ contribution ground anywhere source w.event) &&
    u.edits.all (fun e => w.edits.all (fun f => separated e.address f.address)) &&
    audit anywhere source (middle l) w && audit anywhere source (middle r) u
  return ok == v.allowed

def check (suite : Suite) : Except String Nat := do
  if suite.version != 1 || suite.moves.isEmpty || suite.swaps.isEmpty then throw "unsupported or empty suite"
  let host ← parse [] suite.root
  for v in suite.moves do
    if !(← checkMove host v) then throw s!"mismatched transfer: {v.name}"
  for v in suite.swaps do
    if !(← checkSwap v) then throw s!"mismatched swap: {v.first}, {v.second}"
  return suite.moves.length + suite.swaps.length
end TransformVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the path of a conformance JSON file")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let suite ← IO.ofExcept (Lean.fromJson? (α := TransformVectors.Suite) json)
  let n ← IO.ofExcept (TransformVectors.check suite)
  IO.println s!"{n} metagraph conformance vectors passed"
