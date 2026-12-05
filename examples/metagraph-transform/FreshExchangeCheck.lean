import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.FreshExchangeAdmission
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RestrictionAlphaExchange

/-! Portable conformance suite for fresh-name alignment, protected first-order
variant matching, guarded fresh-name exchange, and restriction-ledger transport
(both capture-free and capture-avoiding modulo `piToPattern`/`key`). -/
namespace FreshExchangeVectors
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.OneFrame (Terms frames ext)
open Mettapedia.Languages.ProcessCalculi.PiCalculus
open Mettapedia.Languages.ProcessCalculi.PiCalculus.PiCalcInstance (piToPattern)
open Mettapedia.GSLT.Compilation.Hosting.Restriction (heat)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open FiniteOpeningObservation (FO)
open RestrictionNameAction (act)

/-! ## Open first-order signature and S-expression term parser -/

abbrev Sig : LPSignature.{0, 0, 0, 0} where
  constants := String
  vars := String
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := String × Nat
  functionArity := Prod.snd

def parseTerm : Nat → SExpr → Except String (Term Sig)
  | 0, _ => throw "term exceeds depth bound"
  | _ + 1, .atom s =>
    if s.startsWith "?" then
      let v := (s.drop 1).toString
      if v.isEmpty then throw "empty variable name" else pure (.var v)
    else if s.isEmpty then throw "empty constant name"
    else pure (.const s)
  | n + 1, .list (.atom head :: args) => do
    if head.isEmpty || head.startsWith "?" then throw s!"invalid function head '{head}'"
    if args.isEmpty then throw s!"nullary application '({head})' must be a constant"
    let parsed ← args.mapM (parseTerm n)
    pure (.app (head, parsed.length) fun i => parsed.get i)
  | _, _ => throw "unsupported first-order term syntax"

def readTerm (s : String) : Except String (Term Sig) := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  parseTerm (s.length + 1) stx

def parseCheck (s : String) : Except String (Check (Term Sig)) := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  match stx with
  | .list [.atom "none", pat] => return .predicate .none (← parseTerm (s.length + 1) pat)
  | .list [.atom "any", pat] => return .predicate .any (← parseTerm (s.length + 1) pat)
  | .list [.atom "eq", l, r] => return .equal (← parseTerm (s.length + 1) l) (← parseTerm (s.length + 1) r)
  | .list [.atom "count", pat, .atom n] =>
    match n.toNat? with
    | some k => return .count (← parseTerm (s.length + 1) pat) k
    | none => throw s!"invalid count '{n}'"
  | _ => throw s!"unsupported check '{s}'"

/-! ## π-calculus process parser -/

def parseProcess : Nat → SExpr → Except String Process
  | 0, _ => throw "process exceeds depth bound"
  | _ + 1, .atom "nil" => pure .nil
  | n + 1, .list [.atom "par", p, q] => return .par (← parseProcess n p) (← parseProcess n q)
  | n + 1, .list [.atom "in", .atom x, .atom y, p] => return .input x y (← parseProcess n p)
  | _ + 1, .list [.atom "out", .atom x, .atom z] => pure (.output x z)
  | n + 1, .list [.atom "nu", .atom x, p] => return .nu x (← parseProcess n p)
  | _, _ => throw "unsupported process syntax"

def readProcess (s : String) : Except String Process := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  parseProcess (s.length + 1) stx

/-! ## JSON schemas -/

structure Binding where
  var : String
  term : String
  deriving FromJson

structure AlignCase where
  name : String
  protectedNames : List String
  lhs : List String
  rhs : List String
  expectAligned : Bool
  probeOutside : Option (List String) := none
  deriving FromJson

structure VariantCase where
  name : String
  protectedNames : List String
  lhs : List String
  rhs : List String
  expectAligned : Bool
  checkMaps : Option (List (String × String)) := none
  deriving FromJson

structure RuleData where
  take : List String
  read : Option (List String) := none
  checks : Option (List String) := none
  produce : List String
  deriving FromJson

structure EventData where
  rule : RuleData
  opening : List Binding
  taken : List Nat
  read : Option (List Nat) := none
  made : List Nat
  deriving FromJson

structure ExchangeCase where
  name : String
  atoms : List String
  caller : List String
  u : EventData
  v : EventData
  altU : List Binding
  altV : List Binding
  expectFreshU : Bool
  expectFreshV : Bool
  expectApartUV : Bool
  expectApartVU : Bool
  expectIndependent : Bool
  expectCompare : Bool
  checkSwaps : Option (List (String × String)) := none
  deriving FromJson

structure RestrictionCase where
  name : String
  publicNames : List String
  proc1 : String
  binder1 : String
  proc2 : String
  binder2 : String
  freshLeft : List String
  freshRight : List String
  expectAligned : Bool
  expectCapture1 : Option Bool := none
  expectLiteralCommutes : Option Bool := none
  expectPatternAgrees : Option Bool := none
  expectPresentDistinct : Option Bool := none
  deriving FromJson

structure Suite where
  version : Nat
  alignments : List AlignCase
  variants : List VariantCase
  exchanges : List ExchangeCase
  restrictions : List RestrictionCase
  deriving FromJson

/-! ## Vector checkers -/

def buildSub (bs : List Binding) : Except String (Subst Sig) := do
  let pairs ← bs.mapM fun b => do
    if b.var.isEmpty then throw "empty substitution key"
    return (b.var, ← readTerm b.term)
  if !(pairs.map Prod.fst).Nodup then throw "duplicate variable in opening"
  return fun v => (pairs.lookup v).getD (.var v)

def buildRule (r : RuleData) : Except String (Rule (Terms (Term Sig))) := do
  let take ← r.take.mapM readTerm
  let read ← (r.read.getD []).mapM readTerm
  let checks ← (r.checks.getD []).mapM parseCheck
  let produce ← r.produce.mapM readTerm
  return ⟨PUnit.unit, ⟨take, read, [], checks, produce⟩, []⟩

def checkAlign (c : AlignCase) : Except String Bool := do
  let pub : Finset String := c.protectedNames.toFinset
  match NameAlignment.align pub c.lhs c.rhs with
  | none => return !c.expectAligned
  | some moves =>
    if !c.expectAligned then return false
    let e := NameAlignment.perm moves
    let mappedOK := c.lhs.map e == c.rhs
    let fixedOK := c.protectedNames.all fun n => e n == n
    let outsideOK := (c.probeOutside.getD []).all fun n =>
      if n ∈ c.lhs || n ∈ c.rhs then true else e n == n
    return mappedOK && fixedOK && outsideOK

def checkVariant (c : VariantCase) : Except String Bool := do
  let pub : Finset String := c.protectedNames.toFinset
  let lhs ← c.lhs.mapM readTerm
  let rhs ← c.rhs.mapM readTerm
  let maps := c.checkMaps.getD []
  match ProtectedTermVariants.align pub lhs rhs with
  | none => return !c.expectAligned && maps.isEmpty
  | some moves =>
    if !c.expectAligned then return false
    let e := NameAlignment.perm moves
    let mappedOK := decide (lhs.map (UnificationRenaming.rename e) = rhs)
    let fixedOK := c.protectedNames.all fun n => e n == n
    let checksOK := maps.all fun (a, b) => e a == b
    return mappedOK && fixedOK && checksOK

def checkExchange (c : ExchangeCase) : Except String Bool := do
  let atoms ← c.atoms.mapM readTerm
  let rU ← buildRule c.u.rule
  let rV ← buildRule c.v.rule
  let openU ← buildSub c.u.opening
  let openV ← buildSub c.v.opening
  let altU ← buildSub c.altU
  let altV ← buildSub c.altV
  let prog : Program (Terms (Term Sig)) := {rU, rV}
  let st : FiniteOpeningObservation.World Sig Nat :=
    ⟨PUnit.unit, [], (List.range atoms.length).toFinset, fun i => atoms[i]?.getD (.const "__oob")⟩
  let evU : FiniteOpeningObservation.Event Sig Nat prog :=
    ⟨rU, Or.inl rfl, openU, ⟨c.u.taken, c.u.read.getD [], c.u.made⟩, []⟩
  let evV : FiniteOpeningObservation.Event Sig Nat prog :=
    ⟨rV, Or.inr rfl, openV, ⟨c.v.taken, c.v.read.getD [], c.v.made⟩, []⟩
  let freshU := FreshExchangeAdmission.fresh st evU.firing
  let freshV := FreshExchangeAdmission.fresh st evV.firing
  let apartUV := FreshExchangeAdmission.apart st evU evV
  let apartVU := FreshExchangeAdmission.apart st evV evU
  let indep := FreshExchangeAdmission.check st evU evV
  let caller : Finset String := c.caller.toFinset
  let cmp := FiniteOpeningObservation.compare st caller evU evV altU altV
  let swaps := c.checkSwaps.getD []
  let cmpOK := match cmp with
    | none => !c.expectCompare && swaps.isEmpty
    | some moves =>
      if !c.expectCompare then false
      else
        let e := NameAlignment.perm moves
        let fixedCaller := c.caller.all fun n => e n == n
        let swapsOK := swaps.all fun (a, b) => e a == b
        fixedCaller && swapsOK
  return freshU == c.expectFreshU && freshV == c.expectFreshV &&
    apartUV == c.expectApartUV && apartVU == c.expectApartVU &&
    indep == c.expectIndependent && cmpOK

def checkRestriction (c : RestrictionCase) : Except String Bool := do
  if c.freshLeft.length != 2 || c.freshRight.length != 2 then
    throw "restriction case expects exactly two fresh names per order"
  let p1 ← readProcess c.proc1
  let p2 ← readProcess c.proc2
  let pub : Finset String := c.publicNames.toFinset
  let n1 := c.freshLeft[0]!
  let n2 := c.freshLeft[1]!
  let n1' := c.freshRight[0]!
  let n2' := c.freshRight[1]!
  let protect := pub ∪ (Process.nu c.binder1 p1).freeNames ∪ (Process.nu c.binder2 p2).freeNames
  match NameAlignment.align protect [n1, n2] [n1', n2'] with
  | none =>
    if c.expectAligned then return false
    if n1 ∈ pub && n1 != n1' then
      let sw := Equiv.swap n1 n1'
      let patDiff := piToPattern (act sw (.output n1 n1)) != piToPattern (.output n1 n1)
      return patDiff
    return true
  | some moves =>
    if !c.expectAligned then return false
    let e := NameAlignment.perm moves
    let sub1L := p1.substitute c.binder1 n1
    let sub2L := p2.substitute c.binder2 n2
    let sub1R := p1.substitute c.binder1 n1'
    let sub2R := p2.substitute c.binder2 n2'
    let cap1 := decide (n1 ∈ p1.boundNames)
    let litOK := (act e sub1L == sub1R && act e sub2L == sub2R) == (c.expectLiteralCommutes.getD true)
    let patOK := (piToPattern (act e sub1L) == piToPattern sub1R &&
      piToPattern (act e sub2L) == piToPattern sub2R) == (c.expectPatternAgrees.getD true)
    let freeOK := decide ((act e sub1L).freeNames = sub1R.freeNames ∧
      (act e sub2L).freeNames = sub2R.freeNames)
    let heatOK := heat (act e sub1L) == heat sub1R && heat (act e sub2L) == heat sub2R
    let distOK := (sub1L != sub1R || sub2L != sub2R) == (c.expectPresentDistinct.getD false)
    let fixOK := c.publicNames.all fun a => e a == a
    return cap1 == (c.expectCapture1.getD false) && litOK && patOK && freeOK && heatOK && distOK && fixOK

end FreshExchangeVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one fresh-exchange suite")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := FreshExchangeVectors.Suite) json)
  if s.version != 1 || s.alignments.isEmpty || s.variants.isEmpty ||
      s.exchanges.isEmpty || s.restrictions.isEmpty then
    throw (IO.userError "unsupported or empty fresh-exchange suite")
  for c in s.alignments do
    unless ← IO.ofExcept (FreshExchangeVectors.checkAlign c) do
      throw (IO.userError s!"alignment: {c.name}")
  for c in s.variants do
    unless ← IO.ofExcept (FreshExchangeVectors.checkVariant c) do
      throw (IO.userError s!"variant: {c.name}")
  for c in s.exchanges do
    unless ← IO.ofExcept (FreshExchangeVectors.checkExchange c) do
      throw (IO.userError s!"exchange: {c.name}")
  for c in s.restrictions do
    unless ← IO.ofExcept (FreshExchangeVectors.checkRestriction c) do
      throw (IO.userError s!"restriction: {c.name}")
  let total := s.alignments.length + s.variants.length + s.exchanges.length + s.restrictions.length
  IO.println s!"{total} fresh-exchange conformance vectors passed"
