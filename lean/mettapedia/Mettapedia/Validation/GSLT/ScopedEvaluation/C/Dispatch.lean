module

public import Mettapedia.Validation.GSLT.ScopedEvaluation.ClauseSchedule
public import Mettapedia.Validation.GSLT.ScopedEvaluation.C.BodyValidation

/-! # Constructor dispatch preserves applicable clauses

Check each outer C decision against the constructor information from the
clause's input patterns. An optimization may filter out a clause only when
its head could not match. Reading a node tag requires the enclosing test
that the same operand is a node.
-/

public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.Dispatch

open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.GSLT.LanguageDef.NativeOps.NativeC
open PrivateCalls.RuleC.DriverSyntax (Route Definition Driver)
open PrivateCalls.RuleC (SymbolTable)
open PrivateCalls.RuleC.ReplyLoops (CaseCondition ClauseBlock readModeBlocks readDirectBlocks
  directDefinitions directClauses nodeTag nodeTest taggedTest word)
open PrivateCalls.Execution.ClauseSchedule (Clause Verified)

/-- The selected input and the ordered constructor fields below it. -/
structure InputPath where
  slot : Nat
  fields : List Nat := []
  deriving DecidableEq, BEq, Repr

inductive Head where
  | immediate
  | symbol (label : String)
  | node (tag : Nat)
  deriving DecidableEq, Repr

inductive Decision where
  | node (required : Bool)
  | guardedTag (tag : Nat) (taken : Bool)
  | tags (choices : List Nat) (member : Bool)
  | symbols (choices : List String) (member : Bool)
  deriving DecidableEq, Repr

structure Guard where
  path : InputPath
  decision : Decision
  deriving DecidableEq, Repr

def Decision.accepts : Decision → Head → Bool
  | .node required, .node _ => required
  | .node required, _ => !required
  | .guardedTag tag taken, .node actual => (actual == tag) == taken
  | .guardedTag _ taken, _ => !taken
  | .tags choices member, .node tag => choices.contains tag == member
  | .tags .., _ => false
  | .symbols choices member, .symbol label => choices.contains label == member
  | .symbols _ member, _ => !member

private def input : Name → Option InputPath
  | 'a' :: digits => (decimalChars? digits).map fun slot => ⟨slot,[]⟩
  | _ => none

private def operandPath (locals : List (Name × InputPath)) (name : Name) : Except String InputPath :=
  match (locals.lookup name).orElse (fun _ => input name) with
  | some path => pure path
  | none => throw "C dispatch does not inspect a declared input or projection"

private def tag (names : SymbolTable) : CExpr → Except String Nat
  | .identifier ['T','B','_','T','A','G','_','L','A','M'] => pure 0
  | .identifier macroName =>
    match names.constructors.find? (·.macroName == macroName) with
    | some found => pure found.tag
    | none => throw "C switch uses a constructor absent from the header"
  | value =>
    match word value with
    | some id => if id < 2 ^ 16 then pure id else throw "C case tag exceeds its native width"
    | none => throw "C case does not name a constructor tag"

private def symbol (names : SymbolTable) : CExpr → Except String String
  | .identifier macroName =>
    match names.symbols.lookup macroName with
    | some label => pure label
    | none => throw "C switch uses a symbol absent from initialization"
  | _ => throw "C symbol case does not name an installed symbol"

private def constructorWidth (names : SymbolTable) (tag : Nat) : Option Nat :=
  if tag == 0 then some 1 else
    (names.constructors.find? (·.tag == tag)).map (·.arity)

private def rememberWidth (names : SymbolTable) (widths : List (InputPath × Nat)) (path : InputPath)
    (tag : Nat) : List (InputPath × Nat) :=
  match constructorWidth names tag with
  | some count => (path,count) :: widths
  | none => widths

private def selection (names : SymbolTable) (locals : List (Name × InputPath)) (nodes : List InputPath)
    (selector : CExpr) (labels : List CExpr) (member : Bool) : Except String Guard := do
  if let some raw := nodeTag selector then
    let .identifier name := raw | throw "constructor switch has a computed node address"
    let path ← operandPath locals name
    unless nodes.contains path do throw "C dispatcher reads a node tag before testing the same input"
    return ⟨path, .tags (← labels.mapM (tag names)) member⟩
  else
    let .identifier name := selector | throw "symbol switch has a computed selector"
    return ⟨← operandPath locals name, .symbols (← labels.mapM (symbol names)) member⟩

/-- Qualify the lexical path to a block. Each child binding is dominated
by a tag choice whose constructor width bounds the requested field. -/
def readPath (names : SymbolTable) (path : List CaseCondition) : Except String (List Guard) := do
  let mut locals := []
  let mut nodes := []
  let mut widths := []
  let mut guards := #[]
  for condition in path do
    match condition with
    | .branch test taken =>
      if let some name := nodeTest test then
        let path ← operandPath locals name
        if taken then nodes := path :: nodes
        guards := guards.push ⟨path, .node taken⟩
      else
        let some (name,label) := taggedTest test | throw "unsupported C head discriminator"
        let path ← operandPath locals name
        let id ← tag names label
        if taken then
          nodes := path :: nodes
          widths := rememberWidth names widths path id
        guards := guards.push ⟨path, .guardedTag id taken⟩
    | .project target subject index =>
      unless (locals.lookup target).isNone && (input target).isNone do throw "dispatcher projection shadows an operand"
      let parent ← operandPath locals subject
      let some arity := widths.lookup parent | throw "dispatcher child read lacks a constructor guard"
      unless index < arity do throw "dispatcher child index is outside the guarded constructor"
      locals := (target,{parent with fields := parent.fields ++ [index]}) :: locals
    | .selected selector label =>
      let guard ← selection names locals nodes selector [label] true
      if let .tags [id] true := guard.decision then widths := rememberWidth names widths guard.path id
      guards := guards.push guard
    | .otherwise selector labels =>
      guards := guards.push (← selection names locals nodes selector labels false)
  return guards.toList

private def atomHead (names : SymbolTable) (label : String) : Option Head :=
  if label.startsWith "$" && label != "$" then none
  else if label == "z" || label.toNat?.isSome || label.startsWith "^" then some .immediate
  else if names.symbols.any (·.2 == label) then some (.symbol label)
  else some .immediate

/-- The head contributed by a successful authored pattern. -/
def expected (names : SymbolTable) : SExpr → Option Head
  | .atom label => atomHead names label
  | .list [.atom "s",_] => some .immediate
  | .list [.atom "lam",_] => some (.node 0)
  | .list (.atom label :: fields) =>
    if fields.isEmpty then atomHead names label else
      (names.constructors.find? (fun row => row.label == label && row.arity == fields.length)).map
        fun row => .node row.tag
  | _ => none

def patternAt (names : SymbolTable) : List Nat → SExpr → Option SExpr
  | [], pattern => some pattern
  | field :: rest, pattern@(.list (_ :: fields)) =>
    match expected names pattern with
    | some (.node _) => fields[field]?.bind (patternAt names rest)
    | _ => none
  | _ :: _, _ => none

def expectedAt (names : SymbolTable) (patterns : List SExpr) (path : InputPath) : Option Head :=
  ((patterns[path.slot]?.bind (patternAt names path.fields)).bind (expected names))

def HeadAgreement (names : SymbolTable) (patterns : List SExpr) (actual : InputPath → Option Head) : Prop :=
  ∀ path head, expectedAt names patterns path = some head → actual path = some head

@[expose] def GuardsFit (names : SymbolTable) (patterns : List SExpr) (guards : List Guard) : Prop :=
  guards.all (fun guard => ((expectedAt names patterns guard.path).map guard.decision.accepts).getD false) = true

instance (names : SymbolTable) (patterns : List SExpr) (guards : List Guard) : Decidable (GuardsFit names patterns guards) := by
  unfold GuardsFit
  infer_instance

@[expose] def follows (guards : List Guard) (actual : InputPath → Option Head) : Bool :=
  guards.all (fun guard => ((actual guard.path).map guard.decision.accepts).getD false)

/-- Read the discriminators in order. A failed branch settles a
negative verdict before any discriminator on its continuation. -/
@[expose] def followsDefined (guards : List Guard) (actual : InputPath → Option Head) : Option Bool :=
  guards.allM (fun guard => (actual guard.path).map guard.decision.accepts)

theorem followsDefined_default (guards : List Guard) (actual : InputPath → Option Head) :
    (followsDefined guards actual).getD false = follows guards actual := by
  induction guards with
  | nil => simp [followsDefined,follows]
  | cons guard later ih =>
    cases observed : actual guard.path with
    | none => simp [followsDefined,follows,observed]
    | some head =>
      cases accepted : guard.decision.accepts head with
      | false => simp [followsDefined,follows,observed,accepted]
      | true => simpa [followsDefined,follows,observed,accepted] using ih

theorem followsDefined_accepts {guards : List Guard} {actual : InputPath → Option Head}
    (passed : follows guards actual = true) : followsDefined guards actual = some true := by
  have decided := (followsDefined_default guards actual).trans passed
  cases atPath : followsDefined guards actual with
  | none => simp [atPath] at decided
  | some accepted => simpa only [atPath,Option.getD_some] using congrArg some decided

theorem followsDefined_of_observed (guards : List Guard) (actual : InputPath → Option Head)
    (defined : ∀ guard ∈ guards, ∃ head, actual guard.path = some head) :
    followsDefined guards actual = some (follows guards actual) := by
  induction guards with
  | nil => simp [followsDefined,follows]
  | cons guard later ih =>
    obtain ⟨head,seen⟩ := defined guard (List.mem_cons_self ..)
    have tail := ih (fun other member => defined other (List.mem_cons_of_mem _ member))
    cases chosen : guard.decision.accepts head with
    | false => simp [followsDefined,follows,seen,chosen]
    | true => simpa [followsDefined,follows,seen,chosen] using tail

/-- Once the head patterns match, every checked dispatcher decision on the
clause's path succeeds. The conclusion follows from the independent head
description even for an untested input vector. -/
theorem follows_of_head_agreement {names : SymbolTable} {patterns : List SExpr} {guards : List Guard}
    (qualified : GuardsFit names patterns guards) {actual : InputPath → Option Head} (head : HeadAgreement names patterns actual) :
    follows guards actual = true := by
  apply List.all_eq_true.mpr
  intro guard present
  have fits := List.all_eq_true.mp qualified guard present
  cases stored : expectedAt names patterns guard.path with
  | none => simp [stored] at fits
  | some shape =>
    have actual := head guard.path shape stored
    simpa [stored,actual] using fits

structure BlockAgrees (names : SymbolTable) (clause : Clause) (block : ClauseBlock) : Prop where
  enabled : ∃ guards, readPath names block.path = .ok guards ∧ GuardsFit names clause.inputs guards

theorem BlockAgrees.enters {names : SymbolTable} {clause : Clause} {block : ClauseBlock}
    (checked : BlockAgrees names clause block) {actual : InputPath → Option Head}
    (matched : HeadAgreement names clause.inputs actual) :
    ∃ guards, readPath names block.path = .ok guards ∧ follows guards actual = true := by
  obtain ⟨guards,read,fits⟩ := checked.enabled
  exact ⟨guards,read,follows_of_head_agreement fits matched⟩

def compare (names : SymbolTable) : (clauses : List Clause) → (blocks : List ClauseBlock) →
    Except String (PLift (List.Forall₂ (BlockAgrees names) clauses blocks))
  | [], [] => pure ⟨List.Forall₂.nil⟩
  | clause :: rest, block :: later => do
    match found : readPath names block.path with
    | .error reason => throw s!"{clause.label}: {reason}"
    | .ok guards =>
      if fits : GuardsFit names clause.inputs guards then
        let trailing ← compare names rest later
        return ⟨.cons ⟨guards,found,fits⟩ trailing.down⟩
      else throw s!"{clause.label}: C dispatch can skip a matching clause"
  | _, _ => throw "C constructor dispatch omits or repeats a clause"

structure Checked {stem source paper schedule header : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) (body : PrivateCalls.RuleC.BodyValidation.Checked driver verified header) : Prop where
  relation : ∀ route ∈ driver.routes, ∃ fuel blocks,
    readModeBlocks stem driver.definitions route = .ok (fuel,blocks) ∧
      List.Forall₂ (BlockAgrees body.names) (PrivateCalls.RuleC.BodyValidation.tableClauses verified.compiled route) blocks
  direct : ∀ definition ∈ directDefinitions stem driver.definitions, ∃ blocks,
    readDirectBlocks stem driver.definitions driver.signatures verified.compiled definition = .ok blocks ∧
      List.Forall₂ (BlockAgrees body.names) (directClauses stem verified.compiled definition) blocks

private def checkEach {α β : Type} (names : SymbolTable) (read : α → Except String β)
    (blocks : β → List ClauseBlock) (clauses : α → List Clause) : (inputs : List α) →
    Except String (PLift (∀ input ∈ inputs, ∃ out, read input = .ok out ∧
      List.Forall₂ (BlockAgrees names) (clauses input) (blocks out)))
  | [] => pure ⟨by simp⟩
  | first :: rest => do
    match readFirst : read first with
    | .error reason => throw reason
    | .ok out =>
      let matchesBlocks ← compare names (clauses first) (blocks out)
      let later ← checkEach names read blocks clauses rest
      return ⟨by
        intro input member
        rcases List.mem_cons.mp member with rfl | inRest
        · exact ⟨out,readFirst,matchesBlocks.down⟩
        · exact later.down input inRest⟩

def check {stem source paper schedule header : String} (driver : Driver stem source paper)
    (verified : Verified paper schedule) (body : PrivateCalls.RuleC.BodyValidation.Checked driver verified header) :
    Except String (PLift (Checked driver verified body)) := do
  let relation ← checkEach body.names (readModeBlocks stem driver.definitions) Prod.snd
    (PrivateCalls.RuleC.BodyValidation.tableClauses verified.compiled) driver.routes
  let direct ← checkEach body.names (readDirectBlocks stem driver.definitions driver.signatures verified.compiled) id
    (directClauses stem verified.compiled) (directDefinitions stem driver.definitions)
  return ⟨⟨by
    intro route present
    obtain ⟨⟨fuel,blocks⟩,read,qualified⟩ := relation.down route present
    exact ⟨fuel,blocks,read,qualified⟩,direct.down⟩⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.RuleC.Dispatch
