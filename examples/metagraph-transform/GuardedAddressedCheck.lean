import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GuardedAddressedRepair
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleObservationControls

/-! Portable conformance suite for overlapping addressed edits with live
state-dependent permissions, first-order constraint tells, exposed-part
Boolean guards, incremental guard-mask repair, and semiring-weighted choices. -/
namespace GuardedAddressedVectors
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RuleObservationControls (spelling sym)
open AddressedCriticalPairs AddressedConfluenceCheck StableCountGuards GuardedAddressedEdits GuardedAddressedRepair
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

abbrev Sig : LPSignature.{0, 0, 0, 0} where
  constants := String
  vars := String
  relationSymbols := PEmpty
  relationArity := PEmpty.elim
  functionSymbols := String × Nat
  functionArity := Prod.snd

/-! ## Parsers for framed trees, first-order terms, and exposed-part guards -/

def readTree : Nat → SExpr → Except String Tree
  | 0, _ => throw "tree exceeds depth bound"
  | _ + 1, .atom a => if a.isEmpty then throw "empty atom" else pure (sym a)
  | n + 1, .list (.atom tag :: xs) =>
    if tag.isEmpty then throw "empty constructor tag"
    else return .node (spelling.literal tag.toList) (← xs.mapM (readTree n))
  | _, _ => throw "expected atom or constructor application"

def parseTree (s : String) : Except String Tree := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  readTree (s.length + 1) stx

def readTerm : Nat → SExpr → Except String (Term Sig)
  | 0, _ => throw "term exceeds depth bound"
  | _ + 1, .atom s =>
    if s.startsWith "?" then
      let v := (s.drop 1).toString
      if v.isEmpty then throw "empty variable" else pure (.var v)
    else if s.isEmpty then throw "empty constant"
    else pure (.const s)
  | n + 1, .list (.atom head :: args) => do
    if head.isEmpty || head.startsWith "?" || args.isEmpty then throw s!"invalid term head '{head}'"
    let parsed ← args.mapM (readTerm n)
    pure (.app (head, parsed.length) fun i => parsed.get i)
  | _, _ => throw "unsupported first-order term"

def parseTerm (s : String) : Except String (Term Sig) := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  readTerm (s.length + 1) stx

def readGuard : Nat → SExpr → Except String (Guard Tree)
  | 0, _ => throw "guard exceeds depth bound"
  | _ + 1, .atom "yes" => pure .yes
  | n + 1, .list [.atom "none", t] => return .exactly (← readTree n t) 0
  | n + 1, .list [.atom "any", t] => return .atLeast (← readTree n t) 1
  | n + 1, .list [.atom "not", g] => return .not (← readGuard n g)
  | n + 1, .list [.atom "and", g1, g2] => return .both (← readGuard n g1) (← readGuard n g2)
  | n + 1, .list [.atom "or", g1, g2] => return .either (← readGuard n g1) (← readGuard n g2)
  | n + 1, .list [.atom op, t, .atom k] => do
    let some v := k.toNat? | throw s!"invalid count '{k}'"
    match op with
    | "eq" => return .exactly (← readTree n t) v
    | "ge" => return .atLeast (← readTree n t) v
    | _ => throw s!"unknown guard op '{op}'"
  | _, _ => throw "unsupported guard syntax"

def parseGuard (s : String) : Except String (Guard Tree) := do
  let stx ← (Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render)
  readGuard (s.length + 1) stx

/-! ## JSON schemas -/

structure EqPair where
  lhs : String
  rhs : String
  deriving FromJson

structure KnowledgeCase where
  name : String
  k1 : List EqPair
  k2 : List EqPair
  expectEntails12 : Bool
  expectEntails21 : Bool
  expectEquiv : Bool
  deriving FromJson

structure Port where
  tag : String
  index : Nat
  deriving FromJson

structure WeightEntry where
  name : String
  value : Nat
  deriving FromJson

structure RuleEntry where
  lhs : String
  rhs : String
  guard : Option String := none
  tell : Option (List EqPair) := none
  deriving FromJson

structure PermSpec where
  kind : String
  root : Option Nat := none
  path : Option (List Nat) := none
  whenRootValue : Option String := none
  targetRhs : Option String := none
  lockRoot : Option Nat := none
  unlockedValue : Option String := none
  deriving FromJson

structure RunCase where
  name : String
  roots : List String
  initKnowledge : Option (List EqPair) := none
  rules : List RuleEntry
  blocked : Option (List Port) := none
  atomWeights : Option (List WeightEntry) := none
  linkWeights : Option (List WeightEntry) := none
  perm : PermSpec
  expectRawGlobal : Option String := none
  expectDataVerdict : String
  expectFullVerdict : String
  expectUniqueRoots : Option (List String) := none
  expectDisagreeRoots : Option (List (List String)) := none
  expectMinFinalCount : Option Nat := none
  deriving FromJson

structure RepairCase where
  name : String
  roots : List String
  editRoot : Nat
  newTree : String
  rules : List RuleEntry
  blocked : Option (List Port) := none
  probeKeys : List String
  expectBeforeMask : List Bool
  expectAfterMask : List Bool
  expectAffected : List Bool
  expectRechecked : Nat
  expectMismatchNone : Option Bool := none
  deriving FromJson

structure WeightCase where
  name : String
  roots : List String
  initKnowledge : Option (List EqPair) := none
  extraKnowledge : Option (List EqPair) := none
  prunedTell : Option (List EqPair) := none
  editRoot : Nat
  newTree : String
  rules : List RuleEntry
  blocked : Option (List Port) := none
  perm : PermSpec
  rootMultipliers : List Nat
  expectChoiceCountBefore : Nat
  expectWeightBefore : Nat
  expectWeightAfter : Nat
  expectRootDeltaHolds : Bool
  deriving FromJson

structure Suite where
  version : Nat
  knowledge : List KnowledgeCase
  runs : List RunCase
  repairs : List RepairCase
  weights : List WeightCase
  deriving FromJson

/-! ## Checkers -/

def parseEqs (ps : List EqPair) : Except String (EquationStore (Term Sig)) :=
  ps.mapM fun p => return (← parseTerm p.lhs, ← parseTerm p.rhs)

def checkKnowledge (c : KnowledgeCase) : Except String Bool := do
  let k1 ← parseEqs c.k1
  let k2 ← parseEqs c.k2
  return entails k1 k2 == c.expectEntails12 &&
    entails k2 k1 == c.expectEntails21 &&
    equivBool k1 k2 == c.expectEquiv

def buildPerm (p : PermSpec) : Except String LivePerm := do
  match p.kind with
  | "all" => pure fun _ _ => true
  | "denyWrite" =>
    let some r := p.root | throw "denyWrite requires root"
    let some path := p.path | throw "denyWrite requires path"
    let some rhsStr := p.targetRhs | throw "denyWrite requires targetRhs"
    let rhsT ← parseTree rhsStr
    pure fun _ w =>
      match w with
      | .put (o, q) v => !(decide (o = r ∧ q = path ∧ v = rhsT))
      | _ => true
  | "denyWriteWhenRoot" =>
    let some r := p.root | throw "denyWriteWhenRoot requires root"
    let some path := p.path | throw "denyWriteWhenRoot requires path"
    let some curStr := p.whenRootValue | throw "denyWriteWhenRoot requires whenRootValue"
    let some rhsStr := p.targetRhs | throw "denyWriteWhenRoot requires targetRhs"
    let curT ← parseTree curStr
    let rhsT ← parseTree rhsStr
    pure fun xs w =>
      match xs[r]?, w with
      | some t, .put (o, q) v => !(decide (o = r ∧ q = path ∧ t = curT ∧ v = rhsT))
      | _, _ => true
  | "lockRoot" =>
    let some lr := p.lockRoot | throw "lockRoot requires lockRoot"
    let some r := p.root | throw "lockRoot requires root"
    let some unlStr := p.unlockedValue | throw "lockRoot requires unlockedValue"
    let unlT ← parseTree unlStr
    pure fun xs w =>
      match w with
      | .put (o, _) _ => if o == r then decide (xs[lr]? = some unlT) else true
      | _ => true
  | other => throw s!"unknown permission policy '{other}'"

def verdictTag (v : Verdict Sig) : String :=
  match v with
  | .unranked => "unranked"
  | .unique _ => "unique"
  | .disagree _ _ => "disagree"

def checkRun (c : RunCase) : Except String Bool := do
  let roots ← c.roots.mapM parseTree
  let initK ← parseEqs (c.initKnowledge.getD [])
  let rs ← c.rules.mapM fun r => do
    let l ← parseTree r.lhs
    let rh ← parseTree r.rhs
    let g ← parseGuard (r.guard.getD "yes")
    let t ← parseEqs (r.tell.getD [])
    pure ⟨l, rh, g, t⟩
  let denied := (c.blocked.getD []).map fun p => (spelling.literal p.tag.toList, p.index)
  let mu : Map := fun tag i => !decide ((tag, i) ∈ denied)
  let aWs := (c.atomWeights.getD []).map fun e => (spelling.literal e.name.toList, e.value)
  let lWs := (c.linkWeights.getD []).map fun e => (spelling.literal e.name.toList, e.value)
  if !(aWs.map Prod.fst).Nodup || !(lWs.map Prod.fst).Nodup then
    throw "duplicate weight key"
  let w : Weights := ⟨fun b => (aWs.lookup b).getD 1, fun b => (lWs.lookup b).getD 1⟩
  let perm ← buildPerm c.perm
  let start : Config Sig := ⟨roots, initK⟩
  let rawOK := match c.expectRawGlobal with
    | none => true
    | some want =>
      let got := match AddressedConfluenceCheck.diagnose mu w (rawRules rs) with
        | .confluent => "confluent"
        | .conflict _ => "conflict"
        | .unranked => "unranked"
      got == want
  let vData := diagnoseData w mu perm rs start
  let vFull := diagnose w mu perm rs start
  let dataOK := verdictTag vData == c.expectDataVerdict
  let fullOK := verdictTag vFull == c.expectFullVerdict
  let uniqOK ← match c.expectUniqueRoots, vData with
    | none, _ => pure true
    | some wantStrs, .unique cfg =>
      let want ← wantStrs.mapM parseTree
      pure (decide (cfg.roots = want))
    | some _, _ => pure false
  let disOK ← match c.expectDisagreeRoots, vFull with
    | none, _ => pure true
    | some wantPair, .disagree l r =>
      if wantPair.length != 2 then throw "expectDisagreeRoots requires exactly 2 root lists"
      let w0 ← wantPair[0]!.mapM parseTree
      let w1 ← wantPair[1]!.mapM parseTree
      pure (decide ((l.roots = w0 ∧ r.roots = w1) ∨ (l.roots = w1 ∧ r.roots = w0)))
    | some _, _ => pure false
  let countOK := match c.expectMinFinalCount with
    | none => true
    | some minN => (finals w mu perm rs start).length ≥ minN
  return rawOK && dataOK && fullOK && uniqOK && disOK && countOK

def checkRepair (c : RepairCase) : Except String Bool := do
  let roots ← c.roots.mapM parseTree
  let some oldTree := roots[c.editRoot]? | throw s!"editRoot {c.editRoot} out of bounds"
  let newTree ← parseTree c.newTree
  let rs ← c.rules.mapM fun r => do
    let l ← parseTree r.lhs
    let rh ← parseTree r.rhs
    let g ← parseGuard (r.guard.getD "yes")
    let t ← parseEqs (r.tell.getD [])
    pure ⟨l, rh, g, t⟩
  let keys ← c.probeKeys.mapM parseTree
  let denied := (c.blocked.getD []).map fun p => (spelling.literal p.tag.toList, p.index)
  let mu : Map := fun tag i => !decide ((tag, i) ∈ denied)
  let newRoots := roots.set c.editRoot newTree
  let oldCount := exposedCount mu roots
  let dCount := deltaCount mu oldCount oldTree newTree
  let deltaOK := keys.all fun k => dCount k == exposedCount mu newRoots k
  let beforeMask := guardMask mu roots rs
  let afterMask := guardMask mu newRoots rs
  let affected := rs.map (guardAffected mu oldTree newTree)
  let rechecked := recheckedCount mu oldTree newTree rs
  let patched := patchGuardMask mu dCount oldTree newTree rs beforeMask
  let mismatchOK := match c.expectMismatchNone with
    | some true =>
      !rs.isEmpty && (patchGuardMask mu dCount oldTree newTree rs (beforeMask.drop 1)).isNone
    | _ => true
  return deltaOK &&
    beforeMask == c.expectBeforeMask &&
    afterMask == c.expectAfterMask &&
    affected == c.expectAffected &&
    rechecked == c.expectRechecked &&
    patched == some afterMask &&
    mismatchOK

def checkWeight (c : WeightCase) : Except String Bool := do
  let roots ← c.roots.mapM parseTree
  let some oldTree := roots[c.editRoot]? | throw s!"editRoot {c.editRoot} out of bounds"
  let newTree ← parseTree c.newTree
  let initK ← parseEqs (c.initKnowledge.getD [])
  let rs ← c.rules.mapM fun r => do
    let l ← parseTree r.lhs
    let rh ← parseTree r.rhs
    let g ← parseGuard (r.guard.getD "yes")
    let t ← parseEqs (r.tell.getD [])
    pure ⟨l, rh, g, t⟩
  if c.rootMultipliers.length != roots.length then
    throw "rootMultipliers length must match roots length"
  let denied := (c.blocked.getD []).map fun p => (spelling.literal p.tag.toList, p.index)
  let mu : Map := fun tag i => !decide ((tag, i) ∈ denied)
  let perm ← buildPerm c.perm
  let w : Nat → Path → TellRule Sig → Nat := fun o p _ =>
    (c.rootMultipliers[o]?.getD 1) * (p.length + 1)
  let cfg : Config Sig := ⟨roots, initK⟩
  let cfg' : Config Sig := ⟨roots.set c.editRoot newTree, initK⟩
  let cntBefore := totalWeight (fun _ _ _ => (1 : Nat)) mu perm rs cfg
  let cntExact := cntBefore == (GuardedAddressedEdits.choices mu perm rs cfg).length
  let wBefore := totalWeight w mu perm rs cfg
  let wAfter := totalWeight w mu perm rs cfg'
  let rwOld := rootWeight w mu perm rs cfg c.editRoot oldTree
  let rwNew := rootWeight w mu perm rs cfg' c.editRoot newTree
  let deltaHolds := (wAfter + rwOld) == (wBefore + rwNew)
  let pruneOK ← match c.prunedTell, c.extraKnowledge with
    | some pRaw, some eRaw =>
      let pTell ← parseEqs pRaw
      let extraK ← parseEqs eRaw
      pure (!FreshExchangeAdmission.solves (initK ++ pTell) &&
        !FreshExchangeAdmission.solves ((initK ++ extraK) ++ pTell))
    | none, none => pure true
    | _, _ => throw "prunedTell and extraKnowledge must be supplied together"
  return cntExact &&
    cntBefore == c.expectChoiceCountBefore &&
    wBefore == c.expectWeightBefore &&
    wAfter == c.expectWeightAfter &&
    deltaHolds == c.expectRootDeltaHolds &&
    pruneOK

end GuardedAddressedVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one guarded-addressed suite")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let s ← IO.ofExcept (Lean.fromJson? (α := GuardedAddressedVectors.Suite) json)
  if s.version != 1 || s.knowledge.isEmpty || s.runs.isEmpty || s.repairs.isEmpty || s.weights.isEmpty then
    throw (IO.userError "unsupported or empty guarded-addressed suite")
  for k in s.knowledge do
    unless ← IO.ofExcept (GuardedAddressedVectors.checkKnowledge k) do
      throw (IO.userError s!"knowledge: {k.name}")
  for r in s.runs do
    unless ← IO.ofExcept (GuardedAddressedVectors.checkRun r) do
      throw (IO.userError s!"run: {r.name}")
  for rep in s.repairs do
    unless ← IO.ofExcept (GuardedAddressedVectors.checkRepair rep) do
      throw (IO.userError s!"repair: {rep.name}")
  for wt in s.weights do
    unless ← IO.ofExcept (GuardedAddressedVectors.checkWeight wt) do
      throw (IO.userError s!"weight: {wt.name}")
  let total := s.knowledge.length + s.runs.length + s.repairs.length + s.weights.length
  IO.println s!"{total} guarded-addressed conformance vectors passed"
