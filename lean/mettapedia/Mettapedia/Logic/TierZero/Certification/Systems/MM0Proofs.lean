module

public import Mettapedia.Logic.TierZero.Certification.ProofLanguage
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Streams
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-!
# MM0's language of proofs, from its definition

In the binary files of MM0, a proof is a stream of commands for a machine with a stack, a heap and a list
of hypotheses. The module `MM0Proofs` defines this language. The value of a command is not a theorem but an
action, a partial change of the machine's state: for each command one clause reads it as a composition of
small effects, and two more clauses run a stream one command after the other. The statement of a theorem
and the body of a defined term are patterns, streams with commands of their own, which are matched when the
theorem is applied, when it is declared, and when the term is unfolded or declared.

* **The verified machine is a host of the definition** (`host_satisfies`): reading `prove`, `run`, `unify`
  and `match` as its steps and runs, and the other operations as effects that are defined without these,
  every clause holds, on all states, for all tables, in proofs and in definitions.
* **Every command of the machine has its clause** (`step_iff`, `unifyStep_iff`). The format writes `Ref` and
  `ConvRef` with one opcode, and `UProof` and `UHyp` with another; together, the clauses of the commands that
  an opcode writes are the machine's step at that opcode.
* **The value of a stream is the machine's run** (`run_iff`, `unifyRun_answered`). So the definition accepts
  exactly the streams that MM0's checker accepts, for the proof of a theorem and the statement of an axiom
  (`assertion_iff`), and for the body of a defined term (`term_iff`).
* **Every runtime of the definition is a kernel for MM0.** A runtime has states and values of its own. If its
  tables hold the same patterns, and its effects correspond to those of the machine, every stream leads from
  related states to related states (`Represents.run`). So it accepts exactly the streams that MM0's checker
  accepts (`Represents.exact`, `Represents.exact_term`), and a stream that it accepts for a theorem proves
  the decoded statement by the rules of MM0's kernel (`Represents.sound`). It may be right in two ways: it
  runs the clauses, and then its effects are all it needs (`byClauses_represents`), or it has steps of its
  own that satisfy them (`Represents.of_satisfies`), like the verified ones (`verified_represents`). A
  runtime with limits of its own, on the number of bound variables for instance, may refuse more; it stays
  sound.

Four conditions of MM0 can be read off the effects. Expressions are compared by *identity*: `Refl`, a stored
equality, and a part that a pattern uses again ask for the same allocation, not for the same structure. A
dummy variable is *fresh*: it is a new bound variable, different from every other. *Dependencies* are
checked where a theorem is applied: an argument may depend on the variable put for a bound argument only
where the theorem allows it. The *scope* of a variable bound in a definition's body is kept by `Apart`: no
argument of the defined term depends on it.

Every statement that MM0's kernel derives has a stream that the clauses accept, and every stream that they
accept proves its statement by a derivation of the kernel (`accepts_iff_derivable`). For any entry of an
assertion or of a defined term, `accepts_iff_justified` and `accepts_iff_term_justified` say when the clauses
accept a stream for it.

Controls: the clauses, run as rewriting, take a stream to its effects; a stream that applies an axiom is
accepted, and so the statement is provable; a second copy of an expression, a forbidden dependency, a
captured variable, and a new dummy in place of the old one are refused; and the machine satisfies neither
`Refl` without its comparison, nor `Hyp` without its condition on the sort, nor `Thm` without its restriction
to proofs, nor `UDummy` without `Apart`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.MM0 Mettapedia.Languages.MM0.Formats.MMB
open ProofLanguage

section Source

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../../metta/gslt/module/MM0Proofs.module"

end Source

namespace MM0Proofs

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews in
/-- The definition, as the module states it. -/
def definition : LanguageDef.Source := module_language_view% MM0Proofs.language.toOption

theorem definition_loaded : MM0Proofs.language.toOption = some definition := by decide +kernel

/-! ## The formers and the opcodes of the format -/

/-- The commands of a proof, as the definition forms them; `hole` is `Sorry`. -/
inductive Command where
  | term (term : Nat)
  | termSave (term : Nat)
  | dummy (sort : Nat)
  | thm (index : Nat)
  | thmSave (index : Nat)
  | hyp
  | ref (index : Nat)
  | convRef (index : Nat)
  | save
  | hole
  | conv
  | refl
  | symm
  | cong
  | unfold
  | convCut
  | convSave
  deriving DecidableEq

namespace Command

/-- The opcode that writes a command. `Ref` and `ConvRef` share one, and the machine has none for
`Sorry`. -/
def code? : Command → Option ProofCmd
  | term c => some (.term c)
  | termSave c => some (.termSave c)
  | dummy s => some (.dummy s)
  | thm t => some (.thm t)
  | thmSave t => some (.thmSave t)
  | hyp => some .hyp
  | ref i | convRef i => some (.ref i)
  | save => some .save
  | hole => none
  | conv => some .conv
  | refl => some .refl
  | symm => some .symm
  | cong => some .cong
  | unfold => some .unfold
  | convCut => some .convCut
  | convSave => some .convSave

/-- The command that an opcode is read as: a reference is read by what the heap holds there. -/
def read (heap : List Elem) : ProofCmd → Command
  | .ref i => match heap[i]? with
      | some (.conv _ _) => convRef i
      | _ => ref i
  | .term c => term c
  | .termSave c => termSave c
  | .dummy s => dummy s
  | .thm t => thm t
  | .thmSave t => thmSave t
  | .hyp => hyp
  | .save => save
  | .conv => conv
  | .refl => refl
  | .symm => symm
  | .cong => cong
  | .unfold => unfold
  | .convCut => convCut
  | .convSave => convSave

@[simp] theorem code?_read (heap : List Elem) (code : ProofCmd) : (read heap code).code? = some code := by
  cases code with
  | ref i => simp only [read]; split <;> rfl
  | _ => rfl

end Command

/-- The commands of a pattern, as the definition forms them. -/
inductive Part where
  | term (term : Nat)
  | termSave (term : Nat)
  | ref (index : Nat)
  | dummy (sort : Nat)
  | proof
  | hyp
  deriving DecidableEq

namespace Part

/-- The opcode that writes a command: `UProof` and `UHyp` share one. -/
def code : Part → UnifyCmd
  | term c => .term c
  | termSave c => .termSave c
  | ref i => .ref i
  | dummy s => .dummy s
  | proof | hyp => .hyp

/-- The command that an opcode is read as: a hypothesis is read by what the pattern is matched for. -/
def read (purpose : UMode) : UnifyCmd → Part
  | .term c => term c
  | .termSave c => termSave c
  | .ref i => ref i
  | .dummy s => dummy s
  | .hyp => if purpose = .statement then hyp else proof

@[simp] theorem code_read (purpose : UMode) (code : UnifyCmd) : (read purpose code).code = code := by
  cases code with
  | hyp => simp only [read]; split <;> rfl
  | _ => rfl

@[simp] theorem codes_read (purpose : UMode) (codes : List UnifyCmd) :
    (codes.map (read purpose)).map code = codes := by
  simp [Function.comp_def]

end Part

/-! ## The machine -/

/-- A matching in progress: what the pattern is matched for, the targets still to be matched, the next
one first, and the parts already matched, among which those saved by `UTermSave` are marked. -/
structure Matching where
  purpose : UMode
  targets : List Nat
  parts : List (Nat × Bool)

/-- The machine: the state of the proof, and the matching in progress, if any. The matching takes
proofs from the stack of the proof, and hypotheses from its list. -/
structure Machine where
  proof : Formats.MMB.State
  matching : Option Matching

/-- An action changes the machine or refuses. -/
abbrev Action : Type := Machine → Option Machine

/-! ## The verified steps, as actions -/

section Verified

variable (tables : Tables) (mode : Mode)

/-- **The verified step for a command**: the machine's step at its opcode, where that opcode is read as
this command. -/
def stepCommand (command : Command) (state : Formats.MMB.State) : Option Formats.MMB.State :=
  command.code?.bind fun code =>
    if Command.read state.heap code = command then step tables mode state code else none

/-- The commands that a stream of opcodes is read as while the machine performs it. -/
def readStream : Formats.MMB.State → List ProofCmd → Option (List Command)
  | _, [] => some []
  | state, code :: codes => (step tables mode state code).bind fun after =>
      (readStream after codes).map (Command.read state.heap code :: ·)

/-- **The verified run for a stream of commands**: the machine's run of their opcodes, where these are
read as these commands. -/
def runStream (proof : List Command) (state : Formats.MMB.State) : Option Formats.MMB.State :=
  (proof.mapM Command.code?).bind fun codes =>
    if readStream tables mode state codes = some proof then Formats.MMB.run tables mode state codes else none

end Verified

/-- The verified step of the unifier for a command of a pattern, where its opcode is read as this
command. -/
def unifyPart (part : Part) (store : List Alloc) (purpose : UMode) (u : Unifier) : Option Unifier :=
  if Part.read purpose part.code = part then unifyStep store purpose u part.code else none

/-- The verified run of the unifier for a pattern, where its opcodes are read as these commands. -/
def unifyPattern (pattern : List Part) (store : List Alloc) (purpose : UMode) (u : Unifier) :
    Option Unifier :=
  if (pattern.map Part.code).map (Part.read purpose) = pattern then
    unifyRun store purpose u (pattern.map Part.code)
  else none

/-- A change of the proof's state, as an action. -/
def onProof (change : Formats.MMB.State → Option Formats.MMB.State) : Action := fun machine =>
  (change machine.proof).map ({ machine with proof := · })

/-- A step of the unifier, as an action while a pattern is matched. -/
def onMatching (change : List Alloc → UMode → Unifier → Option Unifier) : Action := fun machine =>
  machine.matching.bind fun now =>
    (change machine.proof.store now.purpose
      ⟨now.targets, now.parts, machine.proof.stack, machine.proof.hyps⟩).map fun u =>
        ⟨{ machine.proof with stack := u.main, hyps := u.hyps }, some ⟨now.purpose, u.stack, u.heap⟩⟩

/-! ## The small effects -/

/-- An expression, as an action holds it: its place in the store and what is allocated there. -/
structure Reference where
  position : Nat
  content : Option Alloc

namespace Reference

/-- The term that an application applies. -/
def head? (x : Reference) : Option Nat :=
  x.content.bind fun alloc => match alloc.node with
    | .app c _ => some c
    | .var _ => none

/-- The arguments of an application; a variable has none. -/
def arguments (x : Reference) : List Nat :=
  match x.content with
  | some ⟨.app _ arguments, _⟩ => arguments
  | _ => []

def type? (x : Reference) : Option ExprType := x.content.map (·.type)

/-- The type of a variable. -/
def varType? (x : Reference) : Option ExprType :=
  x.content.bind fun alloc => match alloc.node with
    | .var _ => some alloc.type
    | .app _ _ => none

end Reference

namespace Machine

/-- The expression at a position of the store. -/
def reference (machine : Machine) (position : Nat) : Reference := ⟨position, machine.proof.store[position]?⟩

def withStack (machine : Machine) (stack : List Elem) : Machine :=
  { machine with proof := { machine.proof with stack } }

end Machine

/-- The pattern of a theorem's statement, as it is read when the theorem is applied. A number that names no
theorem has the empty pattern, which leaves its target and so matches nothing. -/
def statementOf (tables : Tables) (t : Nat) : List Part :=
  (tables.thms[t]?.map fun entry => entry.unify.map (Part.read .apply)).getD []

/-- The pattern of the body of the term that `x` applies, empty if that term is not defined. -/
def bodyOf (tables : Tables) (x : Reference) : List Part :=
  ((x.head?.bind fun c => tables.terms[c]?.bind (·.value)).map (·.map (Part.read .definition))).getD []

namespace Effect

def refuse : Action := fun _ => none

def skip : Action := some

/-- One action after another. -/
def andThen (first second : Action) : Action := fun machine => (first machine).bind second

/-- Continue only if the condition holds. -/
def require (holds : Bool) : Action := fun machine => if holds then some machine else none

/-- Take the top entry of the stack and continue with what it holds; an entry of another kind is refused. -/
def readTop {α : Type} (held : Elem → Option α) (next : α → Action) : Action := fun machine =>
  match machine.proof.stack with
  | entry :: rest => (held entry).bind fun x => next x (machine.withStack rest)
  | [] => none

def readExpr (next : Reference → Action) : Action :=
  readTop (fun | .expr x => some x | _ => none) fun x machine => next (machine.reference x) machine

def readProof (next : Reference → Action) : Action :=
  readTop (fun | .proof x => some x | _ => none) fun x machine => next (machine.reference x) machine

/-- Bind the two sides of a goal. -/
def readGoal (next : Reference → Reference → Action) : Action :=
  readTop (fun | .goal x y => some (x, y) | _ => none) fun (x, y) machine =>
    next (machine.reference x) (machine.reference y) machine

/-- Bind the two sides of an equality. -/
def readEquality (next : Reference → Reference → Action) : Action :=
  readTop (fun | .conv x y => some (x, y) | _ => none) fun (x, y) machine =>
    next (machine.reference x) (machine.reference y) machine

/-- Put an entry on the stack. -/
def push (entry : Elem) : Action := fun machine =>
  some (machine.withStack (entry :: machine.proof.stack))

/-- Add an entry to the heap. -/
def keep (entry : Elem) : Action := fun machine =>
  some { machine with proof := { machine.proof with heap := machine.proof.heap ++ [entry] } }

/-- Put on the stack what the heap holds, unless it is an equality. -/
def fetch (index : Nat) : Action := fun machine =>
  match machine.proof.heap[index]? with
  | some (.conv _ _) | none => none
  | some entry => push entry machine

/-- Keep what is on top of the stack, unless it is a goal. -/
def remember : Action := fun machine =>
  match machine.proof.stack with
  | .goal _ _ :: _ | [] => none
  | entry :: _ => keep entry machine

/-- Add a hypothesis. -/
def assume (x : Reference) : Action := fun machine =>
  some { machine with proof := { machine.proof with hyps := x.position :: machine.proof.hyps } }

/-- The heap holds this equality. -/
def stored (index : Nat) (x y : Reference) : Action := fun machine =>
  require (machine.proof.heap[index]? = some (.conv x.position y.position)) machine

/-- Applications of one term. -/
def sameHead (x y : Reference) : Action := require (x.head?.isSome && x.head? = y.head?)

/-- The arguments of two applications are to be proved equal, the first ones first. -/
def compareFields (x y : Reference) : Action := fun machine =>
  some (machine.withStack
    ((x.arguments.zip y.arguments).map (fun (left, right) => Elem.goal left right) ++ machine.proof.stack))

/-! ### Making expressions and applying theorems -/

/-- The arguments of a term or a theorem on the stack, the last on top; each must fit the declared
type. -/
def arguments (declared : List ExprType) (state : Formats.MMB.State) :
    Option ((List Nat × List ExprType) × Formats.MMB.State) := do
  let (args, after) ← state.popExprs declared.length
  let types ← args.mapM after.typeOf
  if (types.zip declared).all (fun (source, target) => source.fits target) then
    some ((args, types), after)
  else none

/-- Allocate an expression and bind it. -/
def allocate (alloc : Alloc) (next : Reference → Action) : Action := fun machine =>
  next ⟨machine.proof.store.length, some alloc⟩
    { machine with proof := { machine.proof with store := machine.proof.store ++ [alloc] } }

/-- Apply a term to its arguments on the stack. -/
def makeTerm (tables : Tables) (mode : Mode) (c : Nat) (next : Reference → Action) : Action :=
  fun machine => do
    let entry ← tables.terms[c]?
    let ((args, types), after) ← arguments entry.args machine.proof
    allocate ⟨.app c args, ⟨entry.sort, false, appDeps mode entry.args entry.ret types⟩⟩ next
      { machine with proof := after }

/-- Make a new bound variable of a sort that allows one. -/
def fresh (tables : Tables) (s : Nat) (next : Reference → Action) : Action := fun machine => do
  let info ← tables.sorts[s]?
  if info.strict = false ∧ info.free = false then
    allocate ⟨.var machine.proof.varCount, ⟨s, true, {machine.proof.nextBound}⟩⟩ next
      { machine with proof := { machine.proof with
        nextBound := machine.proof.nextBound + 1, varCount := machine.proof.varCount + 1 } }
  else none

/-- Match against one target, where the first parts are the given arguments; what was being matched
before stays as it was. -/
def matchAt (purpose : UMode) (target : Nat) (args : List Nat) (matching : Action) : Action :=
  fun machine =>
    (matching { machine with matching := some ⟨purpose, [target], args.map (·, false)⟩ }).map
      ({ · with matching := machine.matching })

/-- Take the conclusion and the arguments of a theorem from the stack, check the arguments against
their declared types and the dependencies these allow, match the statement, and bind the conclusion. -/
def instantiate (tables : Tables) (t : Nat) (matching : Action) (next : Reference → Action) : Action :=
  fun machine => do
    let entry ← tables.thms[t]?
    let (conclusion, state) ← machine.proof.popExpr
    let ((args, types), after) ← arguments entry.args state
    if thmArgsDisjoint entry.args types then
      let done ← matchAt .apply conclusion args matching { machine with proof := after }
      next (machine.reference conclusion) done
    else none

/-- Match the body of the term that `x` applies, at its arguments, against `y`. -/
def matchBody (x y : Reference) (matching : Action) : Action :=
  matchAt .definition y.position x.arguments matching

/-! ### Targets and parts -/

/-- Only while a pattern is matched for this purpose. -/
def matchingFor (purpose : UMode) (action : Action) : Action := fun machine =>
  if machine.matching.any (·.purpose = purpose) then action machine else none

/-- A test on the matching in progress. -/
def requireMatching (holds : Matching → Bool) : Action := fun machine =>
  require (machine.matching.any holds) machine

/-- Change the matching in progress. -/
def changeMatching (change : Matching → Matching) : Action := fun machine =>
  machine.matching.map fun now => { machine with matching := some (change now) }

/-- Bind the next target. -/
def readTarget (next : Reference → Action) : Action := fun machine =>
  match machine.matching with
  | some ⟨purpose, x :: rest, parts⟩ =>
      next (machine.reference x) { machine with matching := some ⟨purpose, rest, parts⟩ }
  | _ => none

/-- Bind the latest hypothesis. -/
def readHyp (next : Reference → Action) : Action := fun machine =>
  match machine.proof.hyps with
  | x :: rest => next (machine.reference x) { machine with proof := { machine.proof with hyps := rest } }
  | [] => none

/-- These expressions become the next targets. -/
def target (xs : List Nat) : Action := changeMatching fun now => { now with targets := xs ++ now.targets }

/-- Add a part. -/
def addPart (x : Reference) (saved : Bool) : Action :=
  changeMatching fun now => { now with parts := now.parts ++ [(x.position, saved)] }

/-- The arguments of an application become the next targets. -/
def fields (x : Reference) : Action := target x.arguments

/-- The part with this number is this very expression. -/
def sameReference (index : Nat) (x : Reference) : Action :=
  requireMatching fun now => now.parts[index]?.any (·.1 = x.position)

/-- No part matched before shares a dependency with this variable, parts saved by `UTermSave` aside. -/
def apart (x : Reference) : Action := fun machine =>
  x.type?.bind fun type =>
    requireMatching (fun now => now.parts.all fun (part, saved) =>
      saved || (machine.reference part).type?.any fun other => decide (Disjoint other.deps type.deps)) machine

/-- Every target has been matched. -/
def exhausted : Action := requireMatching fun now => now.targets.isEmpty

/-- A statement that is checked has accounted for every hypothesis. -/
def discharged : Action := fun machine =>
  require (!machine.matching.any (·.purpose = .statement) || machine.proof.hyps.isEmpty) machine

end Effect

/-! ## The host -/

/-- The values of MM0's language of proofs. -/
inductive Value where
  | undefined
  | number (n : Nat)
  | expression (x : Reference)
  | command (command : Command)
  | proof (commands : List Command)
  | part (part : Part)
  | pattern (parts : List Part)
  | action (perform : Action)
  | function (body : Reference → Value)

namespace Value

open Effect

def number? : Value → Option Nat
  | number n => some n
  | _ => none

def expression? : Value → Option Reference
  | expression x => some x
  | _ => none

def command? : Value → Option Command
  | command c => some c
  | _ => none

def proof? : Value → Option (List Command)
  | proof commands => some commands
  | _ => none

def part? : Value → Option Part
  | part u => some u
  | _ => none

def pattern? : Value → Option (List Part)
  | pattern parts => some parts
  | _ => none

/-- What a value does as an action: a value of another kind refuses. -/
def perform : Value → Action
  | action a => a
  | _ => refuse

/-- What a value does with the expression that a read binds. -/
def use : Value → Reference → Action
  | function body, x => (body x).perform
  | _, _ => refuse

/-- What a value does with the two sides that a read binds. -/
def useBoth : Value → Reference → Reference → Action
  | function body, x => (body x).use
  | _, _ => fun _ => refuse

/-- The value formed from a datum; without the datum, it is undefined. -/
def form {α : Type} (datum : Option α) (former : α → Value) : Value := datum.elim undefined former

/-- The action that a datum determines; without the datum, it refuses. -/
def act {α : Type} (datum : Option α) (body : α → Action) : Value := action (datum.elim refuse body)

end Value

section Operations

open Value Effect

/-! The operations of the definition on these values, by the number of their arguments. Outside its
domain a former is undefined, and an action refuses. -/

variable (tables : Tables) (mode : Mode)

def nullary (name : String) : Value :=
  match name with
  | "Hyp" => .command .hyp
  | "Save" => .command .save
  | "Sorry" => .command .hole
  | "Conv" => .command .conv
  | "Refl" => .command .refl
  | "Symm" => .command .symm
  | "Cong" => .command .cong
  | "Unfold" => .command .unfold
  | "ConvCut" => .command .convCut
  | "ConvSave" => .command .convSave
  | "End" => .proof []
  | "UProof" => .part .proof
  | "UHyp" => .part .hyp
  | "UEnd" => .pattern []
  | "Skip" => .action skip
  | "Refuse" => .action refuse
  | "Remember" => .action remember
  | "Exhausted" => .action exhausted
  | "Discharged" => .action discharged
  | _ => .undefined

def unary (name : String) (x : Value) : Value :=
  match name with
  | "Term" => form x.number? (.command <| .term ·)
  | "TermSave" => form x.number? (.command <| .termSave ·)
  | "Dummy" => form x.number? (.command <| .dummy ·)
  | "Thm" => form x.number? (.command <| .thm ·)
  | "ThmSave" => form x.number? (.command <| .thmSave ·)
  | "Ref" => form x.number? (.command <| .ref ·)
  | "ConvRef" => form x.number? (.command <| .convRef ·)
  | "UTerm" => form x.number? (.part <| .term ·)
  | "UTermSave" => form x.number? (.part <| .termSave ·)
  | "URef" => form x.number? (.part <| .ref ·)
  | "UDummy" => form x.number? (.part <| .dummy ·)
  | "run" => act x.proof? fun p => onProof (runStream tables mode p)
  | "prove" => act x.command? fun c => onProof (stepCommand tables mode c)
  | "match" => act x.pattern? fun q => onMatching (unifyPattern q)
  | "unify" => act x.part? fun u => onMatching (unifyPart u)
  | "InTheorem" => .action (if mode = .assertion then x.perform else refuse)
  | "InApplication" => .action (matchingFor .apply x.perform)
  | "InStatement" => .action (matchingFor .statement x.perform)
  | "InDefinition" => .action (matchingFor .definition x.perform)
  | "ReadExpr" => .action (readExpr x.use)
  | "ReadProof" => .action (readProof x.use)
  | "ReadGoal" => .action (readGoal x.useBoth)
  | "ReadEquality" => .action (readEquality x.useBoth)
  | "ReadTarget" => .action (readTarget x.use)
  | "ReadHyp" => .action (readHyp x.use)
  | "Statement" => form x.number? (.pattern <| statementOf tables ·)
  | "Body" => form x.expression? (.pattern <| bodyOf tables ·)
  | "PushExpr" => act x.expression? fun x => push (.expr x.position)
  | "PushProof" => act x.expression? fun x => push (.proof x.position)
  | "KeepExpr" => act x.expression? fun x => keep (.expr x.position)
  | "KeepProof" => act x.expression? fun x => keep (.proof x.position)
  | "Recall" => act x.number? fetch
  | "Assume" => act x.expression? assume
  | "Provable" => act x.expression? fun x =>
      require ((x.type?.bind fun type => tables.sorts[type.sort]?).any (·.provable))
  | "Target" => act x.expression? fun x => target [x.position]
  | "Fields" => act x.expression? fields
  | "SavePart" => act x.expression? (addPart · true)
  | "BindDummy" => act x.expression? (addPart · false)
  | "Apart" => act x.expression? apart
  | _ => .undefined

def binary (name : String) (x y : Value) : Value :=
  match name with
  | "Next" => form x.command? fun c => form y.proof? (.proof <| c :: ·)
  | "UNext" => form x.part? fun u => form y.pattern? (.pattern <| u :: ·)
  | "Then" => .action (andThen x.perform y.perform)
  | "MakeTerm" => act x.number? (makeTerm tables mode · y.use)
  | "Fresh" => act x.number? (fresh tables · y.use)
  | "PushGoal" => act x.expression? fun x => (act y.expression? fun y =>
      push (.goal x.position y.position)).perform
  | "PushEquality" => act x.expression? fun x => (act y.expression? fun y =>
      push (.conv x.position y.position)).perform
  | "KeepEquality" => act x.expression? fun x => (act y.expression? fun y =>
      keep (.conv x.position y.position)).perform
  | "Identical" => act x.expression? fun x => (act y.expression? fun y =>
      require (x.position = y.position)).perform
  | "SameHead" => act x.expression? fun x => (act y.expression? (sameHead x)).perform
  | "CompareFields" => act x.expression? fun x => (act y.expression? (compareFields x)).perform
  | "HasHead" => act x.number? fun c => (act y.expression? fun x => require (x.head? = some c)).perform
  | "SameReference" => act x.number? fun i => (act y.expression? (sameReference i)).perform
  | "BoundSort" => act x.number? fun s => (act y.expression? fun x =>
      require (x.varType?.any fun type => type.bound && type.sort = s)).perform
  | _ => .undefined

def ternary (name : String) (x y z : Value) : Value :=
  match name with
  | "Instantiate" => act x.number? (instantiate tables · y.perform z.use)
  | "MatchBody" => act x.expression? fun x => (act y.expression? (matchBody x · z.perform)).perform
  | "Stored" => act x.number? fun i => (act y.expression? fun x =>
      (act z.expression? (stored i x)).perform).perform
  | _ => .undefined

def operation (name : String) : List Value → Value
  | [] => nullary name
  | [x] => unary tables mode name x
  | [x, y] => binary tables mode name x y
  | [x, y, z] => ternary tables name x y z
  | _ => .undefined

/-- **The host of the verified machine**: `prove`, `run`, `unify` and `match` are its verified steps and
runs, and the operations are the small effects. -/
def host : FiniteModel Value where
  junk := .undefined
  lam body := .function fun x => body (.expression x)
  operation := operation tables mode

end Operations

/-! ## The verified steps are the compositions that the clauses name -/

section Clauses

open Effect Value

variable (tables : Tables) (mode : Mode)

/-- The step for a command that has an opcode of its own. -/
theorem stepCommand_eq {command : Command} {code : ProofCmd} (written : command.code? = some code)
    (own : ∀ heap, Command.read heap code = command) :
    stepCommand tables mode command = fun state => step tables mode state code := by
  funext state
  simp [stepCommand, written, own]

theorem run_nil : onProof (runStream tables mode []) = skip := rfl

theorem run_cons (command : Command) (proof : List Command) :
    onProof (runStream tables mode (command :: proof)) =
      andThen (onProof (stepCommand tables mode command)) (onProof (runStream tables mode proof)) := by
  funext machine
  simp only [onProof, andThen, runStream, stepCommand, List.mapM_cons]
  cases written : command.code? with
  | none => rfl
  | some code =>
    cases writtenAll : proof.mapM Command.code? with
    | none =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, Option.map_none]
      split <;> cases step tables mode machine.proof code <;> simp [onProof, runStream, writtenAll]
    | some codes =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, readStream, Formats.MMB.run]
      rcases Option.eq_none_or_eq_some (step tables mode machine.proof code) with stepped | ⟨after, stepped⟩
      · simp [stepped]
      · by_cases same : Command.read machine.proof.heap code = command <;>
          rcases Option.eq_none_or_eq_some (readStream tables mode after codes) with rest | ⟨read, rest⟩ <;>
          simp [stepped, same, rest, onProof, runStream, writtenAll]

/-- Making a term, up to what is done with it. -/
theorem stepTerm_eq (c : Nat) (save : Bool) : onProof (fun state => stepTerm tables mode state c save) =
    makeTerm tables mode c fun x =>
      if save then andThen (push (.expr x.position)) (keep (.expr x.position)) else push (.expr x.position) := by
  funext machine
  simp only [onProof, stepTerm, makeTerm, arguments, Option.bind_eq_bind]
  cases tables.terms[c]? with
  | none => rfl
  | some entry =>
    simp only [Option.bind_some]
    cases machine.proof.popExprs entry.args.length with
    | none => rfl
    | some popped =>
      simp only [Option.bind_some]
      cases popped.1.mapM popped.2.typeOf with
      | none => rfl
      | some types =>
        simp only [Option.bind_some]
        split <;> cases save <;> rfl

theorem term_clause (c : Nat) : onProof (stepCommand tables mode (.term c)) =
    makeTerm tables mode c fun x => push (.expr x.position) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  exact stepTerm_eq tables mode c false

theorem termSave_clause (c : Nat) : onProof (stepCommand tables mode (.termSave c)) =
    makeTerm tables mode c fun x => andThen (push (.expr x.position)) (keep (.expr x.position)) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  exact stepTerm_eq tables mode c true

theorem dummy_clause (s : Nat) : onProof (stepCommand tables mode (.dummy s)) =
    fresh tables s fun x => andThen (push (.expr x.position)) (keep (.expr x.position)) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  simp only [onProof, step, fresh, Option.bind_eq_bind]
  cases tables.sorts[s]? with
  | none => rfl
  | some info =>
    simp only [Option.bind_some]
    split <;> rfl

theorem hyp_clause : onProof (stepCommand tables mode .hyp) =
    if mode = .assertion then readExpr fun x =>
      andThen (require ((x.type?.bind fun type => tables.sorts[type.sort]?).any (·.provable)))
        (andThen (assume x) (keep (.proof x.position)))
    else refuse := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  by_cases proving : mode = .assertion
  · obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
    simp only [onProof, step, proving, ite_true, readExpr, readTop, State.popExpr, State.pop, Option.bind_eq_bind]
    cases stack with
    | nil => rfl
    | cons entry rest =>
      cases entry with
      | expr x =>
        simp only [Option.bind_some, State.typeOf, Machine.reference, Machine.withStack, Reference.type?]
        cases store[x]? with
        | none => rfl
        | some alloc =>
          simp only [Option.map_some, Option.bind_some, andThen, require]
          rcases Option.eq_none_or_eq_some tables.sorts[alloc.type.sort]? with found | ⟨info, found⟩
          · simp [found]
          · cases provable : info.provable <;> simp [found, provable, andThen, Effect.assume, keep]
      | _ => rfl
  · simp [onProof, step, proving, refuse]

theorem ref_clause (i : Nat) : onProof (stepCommand tables mode (.ref i)) = fetch i := by
  funext machine
  simp only [onProof, stepCommand, Command.code?, Command.read, step, fetch, Option.bind_some]
  cases machine.proof.heap[i]? with
  | none => simp
  | some entry => cases entry <;> simp [push, State.push, Machine.withStack]

theorem convRef_clause (i : Nat) : onProof (stepCommand tables mode (.convRef i)) =
    readGoal fun x y => stored i x y := by
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  simp only [onProof, stepCommand, Command.code?, Command.read, step, Option.bind_some]
  rcases stack with _ | ⟨_ | _ | _ | _, rest⟩ <;> rcases held : heap[i]? with _ | (_ | _ | _ | _) <;>
    simp [held, readGoal, readTop, stored, require, Machine.withStack, Machine.reference]
  grind

theorem conv_clause : onProof (stepCommand tables mode .conv) =
    readProof fun y => readExpr fun x =>
      andThen (push (.proof x.position)) (push (.goal x.position y.position)) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, rest⟩⟩ <;> rfl

theorem refl_clause : onProof (stepCommand tables mode .refl) =
    readGoal fun x y => require (x.position = y.position) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | ⟨left, right⟩, rest⟩
  case cons.goal =>
    by_cases same : left = right <;>
      simp [same, onProof, step, readGoal, readTop, require, Machine.withStack, Machine.reference]
  all_goals rfl

theorem symm_clause : onProof (stepCommand tables mode .symm) =
    readGoal fun x y => push (.goal y.position x.position) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | _, rest⟩ <;> rfl

theorem cong_clause : onProof (stepCommand tables mode .cong) =
    readGoal fun x y => andThen (sameHead x y) (compareFields x y) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | ⟨left, right⟩, rest⟩
  case cons.goal =>
    rcases atLeft : store[left]? with _ | ⟨_ | ⟨c, lefts⟩, _⟩ <;>
      rcases atRight : store[right]? with _ | ⟨_ | ⟨d, rights⟩, _⟩ <;>
      simp [atLeft, atRight, onProof, step, readGoal, readTop, andThen, sameHead, compareFields, require,
        Reference.head?, Reference.arguments, Machine.withStack, Machine.reference]
    split <;> simp [compareFields, Reference.arguments, Machine.withStack]
  all_goals rfl

theorem convCut_clause : onProof (stepCommand tables mode .convCut) =
    readGoal fun x y => andThen (push (.conv x.position y.position)) (push (.goal x.position y.position)) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | _, rest⟩ <;> rfl

theorem convSave_clause : onProof (stepCommand tables mode .convSave) =
    readEquality fun x y => keep (.conv x.position y.position) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | _, rest⟩ <;> rfl

theorem save_clause : onProof (stepCommand tables mode .save) = remember := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, matching⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | _, rest⟩ <;> rfl

theorem hole_clause : onProof (stepCommand tables mode .hole) = refuse := rfl

/-! ### Matching -/

/-- Applying a theorem leaves the hypotheses of the proof alone. -/
theorem unifyStep_apply_hyps (store : List Alloc) (u after : Unifier) (code : UnifyCmd)
    (stepped : unifyStep store .apply u code = some after) : after.hyps = u.hyps := by
  cases code <;> simp only [unifyStep, unifyTerm] at stepped <;> grind

theorem unifyRun_apply_hyps (store : List Alloc) (codes : List UnifyCmd) (u after : Unifier)
    (ran : unifyRun store .apply u codes = some after) : after.hyps = u.hyps := by
  induction codes generalizing u with
  | nil =>
    simp only [unifyRun] at ran
    split at ran
    · rw [← Option.some.inj ran]
    · cases ran
  | cons code codes ih =>
    obtain ⟨next, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    rw [ih next ran, unifyStep_apply_hyps store u next code stepped]

/-- Matching the body of a definition neither reads nor changes the stack and the hypotheses of the
proof. -/
theorem unifyStep_definition (store : List Alloc) (u : Unifier) (main : List Elem) (hyps : List Nat)
    (code : UnifyCmd) : unifyStep store .definition { u with main, hyps } code =
      (unifyStep store .definition u code).map ({ · with main, hyps }) := by
  obtain ⟨targets, parts, main', hyps'⟩ := u
  cases code with
  | hyp => rfl
  | ref i =>
    simp only [unifyStep, Option.bind_eq_bind]
    cases parts[i]? with
    | none => rfl
    | some entry => cases targets with
      | nil => rfl
      | cons x rest => simp only [Option.bind_some]; split <;> rfl
  | dummy s =>
    simp only [unifyStep, Option.bind_eq_bind, ne_eq, not_true_eq_false, ite_false]
    cases targets with
    | nil => rfl
    | cons x rest =>
      rcases found : store[x]? with _ | ⟨_ | _, type⟩ <;> simp only [found, Option.bind_none, Option.bind_some]
      · rfl
      · split <;> rfl
      · rfl
  | term c | termSave c =>
    simp only [unifyStep, unifyTerm, Option.bind_eq_bind]
    cases targets with
    | nil => rfl
    | cons x rest =>
      rcases found : store[x]? with _ | ⟨_ | _, type⟩ <;> simp only [found, Option.bind_none, Option.bind_some]
      · rfl
      · rfl
      · split <;> rfl

theorem unifyRun_definition (store : List Alloc) (main : List Elem) (hyps : List Nat) (codes : List UnifyCmd)
    (u : Unifier) : unifyRun store .definition { u with main, hyps } codes =
      (unifyRun store .definition u codes).map ({ · with main, hyps }) := by
  induction codes generalizing u with
  | nil => simp only [unifyRun]; split <;> simp_all
  | cons code codes ih =>
    simp only [unifyRun, Option.bind_eq_bind, unifyStep_definition store u main hyps code]
    cases unifyStep store .definition u code with
    | none => rfl
    | some next => exact ih next

/-- Matching a pattern of the tables is the verified run of the unifier on its opcodes. -/
theorem matchAt_codes (purpose : UMode) (x : Nat) (args : List Nat) (codes : List UnifyCmd) (machine : Machine) :
    matchAt purpose x args (onMatching (unifyPattern (codes.map (Part.read purpose)))) machine =
      (unifyRun machine.proof.store purpose
        ⟨[x], args.map (·, false), machine.proof.stack, machine.proof.hyps⟩ codes).map fun u =>
          { machine with proof := { machine.proof with stack := u.main, hyps := u.hyps } } := by
  simp only [matchAt, onMatching, unifyPattern, Part.codes_read, ite_true, Option.bind_some, Option.map_map]
  rfl

/-- Applying a theorem, up to what is done with its conclusion. -/
theorem stepThm_eq (t : Nat) (save : Bool) : onProof (fun state => stepThm tables state t save) =
    instantiate tables t (onMatching (unifyPattern (statementOf tables t))) fun x =>
      if save then andThen (push (.proof x.position)) (keep (.proof x.position)) else push (.proof x.position) := by
  funext machine
  simp only [onProof, stepThm, instantiate, statementOf, arguments, Option.bind_eq_bind]
  cases tables.thms[t]? with
  | none => rfl
  | some entry =>
    simp only [Option.bind_some, Option.map_some, Option.getD_some]
    cases machine.proof.popExpr with
    | none => rfl
    | some popped =>
      simp only [Option.bind_some]
      cases popped.2.popExprs entry.args.length with
      | none => rfl
      | some taken =>
        simp only [Option.bind_some]
        cases taken.1.mapM taken.2.typeOf with
        | none => rfl
        | some types =>
          simp only [Option.bind_some, matchAt_codes]
          rcases Bool.eq_false_or_eq_true ((types.zip entry.args).all fun x => x.1.fits x.2) with fits | fits
          · rcases Bool.eq_false_or_eq_true (thmArgsDisjoint entry.args types) with free | free
            · simp only [fits, free, Bool.and_self, ite_true, Option.bind_some]
              rcases ran : unifyRun taken.2.store .apply ⟨[popped.1], taken.1.map (·, false), taken.2.stack,
                taken.2.hyps⟩ entry.unify with _ | after
              · rfl
              · have same : after.hyps = taken.2.hyps := unifyRun_apply_hyps _ _ _ _ ran
                simp only [Option.bind_some, Option.map_some, same]
                cases save <;> rfl
            · simp [fits, free]
          · simp [fits]

theorem thm_clause (t : Nat) : onProof (stepCommand tables mode (.thm t)) =
    if mode = .assertion then
      instantiate tables t (onMatching (unifyPattern (statementOf tables t))) fun x => push (.proof x.position)
    else refuse := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  by_cases proving : mode = .assertion
  · simp only [proving, step, ite_true]
    exact stepThm_eq tables t false
  · simp only [proving, step, ite_false]
    rfl

theorem thmSave_clause (t : Nat) : onProof (stepCommand tables mode (.thmSave t)) =
    if mode = .assertion then
      instantiate tables t (onMatching (unifyPattern (statementOf tables t))) fun x =>
        andThen (push (.proof x.position)) (keep (.proof x.position))
    else refuse := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  by_cases proving : mode = .assertion
  · simp only [proving, step, ite_true]
    exact stepThm_eq tables t true
  · simp only [proving, step, ite_false]
    rfl

theorem unfold_clause : onProof (stepCommand tables mode .unfold) =
    readExpr fun z => readGoal fun x y =>
      andThen (matchBody x z (onMatching (unifyPattern (bodyOf tables x)))) (push (.goal z.position y.position)) := by
  rw [stepCommand_eq tables mode rfl fun _ => rfl]
  funext machine
  obtain ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩ := machine
  rcases stack with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | ⟨left, right⟩, rest⟩⟩
  case cons.expr.cons.goal e =>
    simp only [onProof, step, readExpr, readGoal, readTop, Machine.withStack, Machine.reference, Option.bind_some,
      Option.bind_eq_bind, matchBody, bodyOf, Reference.arguments, Reference.head?, andThen]
    rcases store[left]? with _ | ⟨_ | ⟨c, args⟩, type⟩
    · simp [matchAt, onMatching, unifyPattern, unifyRun]
    · simp [matchAt, onMatching, unifyPattern, unifyRun]
    · simp only [Option.bind_some]
      rcases tables.terms[c]? with _ | entry
      · simp [matchAt, onMatching, unifyPattern, unifyRun]
      · rcases defined : entry.value with _ | codes
        · simp [defined, matchAt, onMatching, unifyPattern, unifyRun]
        · simp only [defined, Option.bind_some, Option.map_some, Option.getD_some, matchAt_codes]
          rcases ran : unifyRun store .definition ⟨[e], args.map (·, false), rest, hyps⟩ codes with _ | after
          · rfl
          · have same := unifyRun_definition store rest hyps codes ⟨[e], args.map (·, false), rest, hyps⟩
            simp only [ran, Option.map_some, Option.some.injEq] at same
            have stack : after.main = rest := congrArg Unifier.main same
            have others : after.hyps = hyps := congrArg Unifier.hyps same
            simp [push, Machine.withStack, stack, others]
  all_goals rfl

theorem match_nil : onMatching (unifyPattern []) = andThen exhausted discharged := by
  funext ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩
  rcases now with _ | ⟨purpose, targets, parts⟩
  · rfl
  · cases targets <;> cases purpose <;> cases hyps <;> rfl

theorem match_cons (part : Part) (pattern : List Part) : onMatching (unifyPattern (part :: pattern)) =
    andThen (onMatching (unifyPart part)) (onMatching (unifyPattern pattern)) := by
  funext ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩
  rcases now with _ | ⟨purpose, targets, parts⟩
  · rfl
  · simp only [onMatching, andThen, unifyPattern, unifyPart, List.map_cons, List.cons.injEq, unifyRun,
      Option.bind_eq_bind, Option.bind_some]
    by_cases first : Part.read purpose part.code = part
    · simp only [first, true_and, ite_true]
      rcases unifyStep store purpose ⟨targets, parts, stack, hyps⟩ part.code with _ | after
      · split <;> rfl
      · split <;> rename_i rest <;>
          simp only [Option.bind_some, Option.map_some, onMatching, unifyPattern, rest] <;> rfl
    · simp [first]

/-- The step for a command that is read alike in every matching. -/
theorem unifyPart_eq {part : Part} (own : ∀ purpose, Part.read purpose part.code = part) :
    unifyPart part = fun store purpose u => unifyStep store purpose u part.code := by
  funext store purpose u
  simp [unifyPart, own]

/-- Matching an application, up to whether it is saved. -/
theorem unifyTerm_eq (c : Nat) (save : Bool) : onMatching (fun store _ u => unifyTerm store u c save) =
    readTarget fun x => andThen (require (x.head? = some c))
      (if save then andThen (fields x) (addPart x true) else fields x) := by
  funext ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩
  rcases now with _ | ⟨purpose, _ | ⟨x, rest⟩, parts⟩
  · rfl
  · rfl
  · rcases found : store[x]? with _ | ⟨_ | ⟨d, args⟩, type⟩
    · simp [onMatching, unifyTerm, found, readTarget, Machine.reference, andThen, require, Reference.head?]
    · simp [onMatching, unifyTerm, found, readTarget, Machine.reference, andThen, require, Reference.head?]
    · by_cases same : d = c <;> cases save <;>
        simp [onMatching, unifyTerm, found, same, readTarget, Machine.reference, andThen, require, Reference.head?,
          fields, Reference.arguments, target, changeMatching, addPart]

theorem uterm_clause (c : Nat) : onMatching (unifyPart (.term c)) =
    readTarget fun x => andThen (require (x.head? = some c)) (fields x) := by
  rw [unifyPart_eq fun _ => rfl]
  exact unifyTerm_eq c false

theorem utermSave_clause (c : Nat) : onMatching (unifyPart (.termSave c)) =
    readTarget fun x => andThen (require (x.head? = some c)) (andThen (fields x) (addPart x true)) := by
  rw [unifyPart_eq fun _ => rfl]
  exact unifyTerm_eq c true

theorem uref_clause (i : Nat) : onMatching (unifyPart (.ref i)) = readTarget fun x => sameReference i x := by
  rw [unifyPart_eq fun _ => rfl]
  funext ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩
  rcases now with _ | ⟨purpose, _ | ⟨x, rest⟩, parts⟩
  · rfl
  · rcases found : parts[i]? with _ | entry <;> simp [onMatching, Part.code, unifyStep, readTarget, found]
  · rcases found : parts[i]? with _ | ⟨part, saved⟩
    · simp [onMatching, Part.code, unifyStep, readTarget, found, sameReference, requireMatching, require]
    · by_cases same : part = x
      · simp [onMatching, Part.code, unifyStep, readTarget, found, sameReference, requireMatching, require, same,
          Machine.reference]
      · simp [onMatching, Part.code, unifyStep, readTarget, found, sameReference, requireMatching, require, same,
          Ne.symm same, Machine.reference]

theorem udummy_clause (s : Nat) : onMatching (unifyPart (.dummy s)) =
    matchingFor .definition (readTarget fun x =>
      andThen (require (x.varType?.any fun type => type.bound && type.sort = s))
        (andThen (apart x) (addPart x false))) := by
  rw [unifyPart_eq fun _ => rfl]
  funext ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩
  rcases now with _ | ⟨_ | _ | _, _ | ⟨x, rest⟩, parts⟩
  case some.definition.cons =>
    rcases found : store[x]? with _ | ⟨_ | _, type⟩
    · simp [onMatching, Part.code, unifyStep, matchingFor, readTarget, found, Machine.reference, andThen, require,
        Reference.varType?]
    · have same (part : Nat) :
          ((store[part]?).map fun other => decide (Disjoint other.type.deps type.deps)).getD false =
          ((store[part]?).map (·.type)).any fun other => decide (Disjoint other.deps type.deps) := by
        cases store[part]? <;> rfl
      by_cases sorted : type.bound = true ∧ type.sort = s
      · simp only [onMatching, Part.code, unifyStep, ne_eq, not_true_eq_false, ite_false, found, Option.bind_eq_bind,
          Option.bind_some, sorted, true_and, same]
        simp only [matchingFor, Option.any_some, decide_true, ite_true, readTarget, Machine.reference, found, andThen,
          require, Reference.varType?, Option.bind_some, sorted, Bool.and_self, apart, Reference.type?, Option.map_some,
          requireMatching, addPart]
        split <;> rename_i free <;> simp [free, changeMatching]
      · simp [onMatching, Part.code, unifyStep, matchingFor, readTarget, found, Machine.reference, andThen, require,
          Reference.varType?, sorted, ← and_assoc]
    · simp [onMatching, Part.code, unifyStep, matchingFor, readTarget, found, Machine.reference, andThen, require,
        Reference.varType?]
  all_goals rfl

theorem uproof_clause : onMatching (unifyPart .proof) =
    matchingFor .apply (readProof fun x => target [x.position]) := by
  funext ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩
  rcases now with _ | ⟨_ | _ | _, targets, parts⟩ <;> rcases stack with _ | ⟨_ | _ | _ | _, rest⟩ <;> rfl

theorem uhyp_clause : onMatching (unifyPart .hyp) =
    matchingFor .statement (andThen exhausted (readHyp fun x => target [x.position])) := by
  funext ⟨⟨store, stack, heap, hyps, nextBound, varCount⟩, now⟩
  rcases now with _ | ⟨_ | _ | _, _ | ⟨x, rest⟩, parts⟩ <;> rcases hyps with _ | ⟨y, others⟩ <;> rfl

/-! ### Without a datum, both sides of a clause refuse -/

theorem andThen_refuse (first : Action) : andThen first refuse = refuse := by
  funext machine
  cases ran : first machine <;> simp [andThen, refuse, ran]

theorem readTop_refuse {α : Type} (held : Elem → Option α) : readTop held (fun _ => refuse) = refuse := by
  funext machine
  simp only [readTop, refuse]
  cases machine.proof.stack with
  | nil => rfl
  | cons entry rest => simp

theorem readTarget_refuse : readTarget (fun _ => refuse) = refuse := by
  funext machine
  simp only [readTarget, refuse]
  split <;> rfl

theorem matchingFor_refuse (purpose : UMode) : matchingFor purpose refuse = refuse := by
  funext machine
  simp only [matchingFor, refuse, ite_self]

theorem closed_clause {clause : RewriteRule} (member : clause ∈ definition.rewrites) : closed clause = true :=
  List.all_eq_true.mp (by decide +kernel : definition.rewrites.all closed = true) clause member

/-- **The verified machine satisfies the definition**: for every command, the step of the machine is the
composition of effects that the command's clause names, and so for streams, for the commands of a
pattern, and for patterns. -/
theorem host_satisfies : Satisfies (host tables mode) definition := by
  intro clause member operands
  rw [question_of_closed (closed_clause member), answer_of_closed (closed_clause member)]
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [eval, evalList, host, operation, nullary, unary, binary, ternary]
  · exact congrArg Value.action (run_nil tables mode)
  · cases (operands "c" []).command? with
    | none => rfl
    | some c => cases (operands "p" []).proof? with
      | none => exact congrArg Value.action (andThen_refuse _).symm
      | some p => exact congrArg Value.action (run_cons tables mode c p)
  · cases (operands "c" []).number? with
    | none => rfl
    | some c => exact congrArg Value.action (term_clause tables mode c)
  · cases (operands "c" []).number? with
    | none => rfl
    | some c => exact congrArg Value.action (termSave_clause tables mode c)
  · cases (operands "s" []).number? with
    | none => rfl
    | some s => exact congrArg Value.action (dummy_clause tables mode s)
  · cases (operands "t" []).number? with
    | none => split <;> rfl
    | some t => exact congrArg Value.action (thm_clause tables mode t)
  · cases (operands "t" []).number? with
    | none => split <;> rfl
    | some t => exact congrArg Value.action (thmSave_clause tables mode t)
  · exact congrArg Value.action (hyp_clause tables mode)
  · cases (operands "i" []).number? with
    | none => rfl
    | some i => exact congrArg Value.action (ref_clause tables mode i)
  · cases (operands "i" []).number? with
    | none => exact congrArg Value.action (readTop_refuse _).symm
    | some i => exact congrArg Value.action (convRef_clause tables mode i)
  · exact congrArg Value.action (save_clause tables mode)
  · exact congrArg Value.action (hole_clause tables mode)
  · exact congrArg Value.action (conv_clause tables mode)
  · exact congrArg Value.action (refl_clause tables mode)
  · exact congrArg Value.action (symm_clause tables mode)
  · exact congrArg Value.action (cong_clause tables mode)
  · exact congrArg Value.action (unfold_clause tables mode)
  · exact congrArg Value.action (convCut_clause tables mode)
  · exact congrArg Value.action (convSave_clause tables mode)
  · exact congrArg Value.action match_nil
  · cases (operands "u" []).part? with
    | none => rfl
    | some u => cases (operands "q" []).pattern? with
      | none => exact congrArg Value.action (andThen_refuse _).symm
      | some q => exact congrArg Value.action (match_cons u q)
  · cases (operands "i" []).number? with
    | none => exact congrArg Value.action readTarget_refuse.symm
    | some i => exact congrArg Value.action (uref_clause i)
  · cases (operands "c" []).number? with
    | none => exact congrArg Value.action readTarget_refuse.symm
    | some c => exact congrArg Value.action (uterm_clause c)
  · cases (operands "c" []).number? with
    | none => exact congrArg Value.action readTarget_refuse.symm
    | some c => exact congrArg Value.action (utermSave_clause c)
  · cases (operands "s" []).number? with
    | none =>
      refine congrArg Value.action (Eq.symm ?_)
      exact (congrArg (matchingFor .definition) readTarget_refuse).trans (matchingFor_refuse _)
    | some s => exact congrArg Value.action (udummy_clause s)
  · exact congrArg Value.action uproof_clause
  · exact congrArg Value.action uhyp_clause

end Clauses

/-! ## Every command of the machine has its clause -/

section Formers

variable {B : Type} (model : FiniteModel B) (number : Nat → B)

namespace Command

/-- The clause of a command. -/
def clause : Command → RewriteRule
  | term _ => definition.rewrites[2]
  | termSave _ => definition.rewrites[3]
  | dummy _ => definition.rewrites[4]
  | thm _ => definition.rewrites[5]
  | thmSave _ => definition.rewrites[6]
  | hyp => definition.rewrites[7]
  | ref _ => definition.rewrites[8]
  | convRef _ => definition.rewrites[9]
  | save => definition.rewrites[10]
  | hole => definition.rewrites[11]
  | conv => definition.rewrites[12]
  | refl => definition.rewrites[13]
  | symm => definition.rewrites[14]
  | cong => definition.rewrites[15]
  | unfold => definition.rewrites[16]
  | convCut => definition.rewrites[17]
  | convSave => definition.rewrites[18]

/-- The number that a command carries, if it carries one. -/
def datum : Command → Nat
  | term n | termSave n | dummy n | thm n | thmSave n | ref n | convRef n => n
  | _ => 0

/-- A command as a value of a host: its former at the number it carries. -/
def value : Command → B
  | term n => model.operation "Term" [number n]
  | termSave n => model.operation "TermSave" [number n]
  | dummy n => model.operation "Dummy" [number n]
  | thm n => model.operation "Thm" [number n]
  | thmSave n => model.operation "ThmSave" [number n]
  | hyp => model.operation "Hyp" []
  | ref n => model.operation "Ref" [number n]
  | convRef n => model.operation "ConvRef" [number n]
  | save => model.operation "Save" []
  | hole => model.operation "Sorry" []
  | conv => model.operation "Conv" []
  | refl => model.operation "Refl" []
  | symm => model.operation "Symm" []
  | cong => model.operation "Cong" []
  | unfold => model.operation "Unfold" []
  | convCut => model.operation "ConvCut" []
  | convSave => model.operation "ConvSave" []

/-- What its clause answers for a command. -/
def answered (command : Command) : B := answer model command.clause fun _ _ => number command.datum

theorem clause_mem (command : Command) : command.clause ∈ definition.rewrites := by
  cases command <;> exact List.getElem_mem _

/-- The clause of a command asks what proving with this command does. -/
theorem asked (command : Command) : question model command.clause (fun _ _ => number command.datum) =
    model.operation "prove" [command.value model number] := by
  rw [question_of_closed (closed_clause command.clause_mem)]
  cases command <;> rfl

/-- Its answer, as an expression over the operations. -/
theorem answered_eq (command : Command) : command.answered model number =
    eval model (fun _ _ => number command.datum) [] command.clause.right :=
  answer_of_closed (closed_clause command.clause_mem) _ _

end Command

namespace Part

/-- The clause of a command of a pattern. -/
def clause : Part → RewriteRule
  | ref _ => definition.rewrites[21]
  | term _ => definition.rewrites[22]
  | termSave _ => definition.rewrites[23]
  | dummy _ => definition.rewrites[24]
  | proof => definition.rewrites[25]
  | hyp => definition.rewrites[26]

/-- The number that a command carries, if it carries one. -/
def datum : Part → Nat
  | term n | termSave n | ref n | dummy n => n
  | _ => 0

/-- A command of a pattern as a value of a host: its former at the number it carries. -/
def value : Part → B
  | term n => model.operation "UTerm" [number n]
  | termSave n => model.operation "UTermSave" [number n]
  | ref n => model.operation "URef" [number n]
  | dummy n => model.operation "UDummy" [number n]
  | proof => model.operation "UProof" []
  | hyp => model.operation "UHyp" []

/-- What its clause answers for a command of a pattern. -/
def answered (part : Part) : B := answer model part.clause fun _ _ => number part.datum

theorem clause_mem (part : Part) : part.clause ∈ definition.rewrites := by
  cases part <;> exact List.getElem_mem _

/-- The clause of a command of a pattern asks what matching with it does. -/
theorem asked (part : Part) : question model part.clause (fun _ _ => number part.datum) =
    model.operation "unify" [part.value model number] := by
  rw [question_of_closed (closed_clause part.clause_mem)]
  cases part <;> rfl

end Part

/-- A stream of commands as a value of a host, formed by `Next` and `End`. -/
def proofValue : List Command → B
  | [] => model.operation "End" []
  | command :: proof => model.operation "Next" [command.value model number, proofValue proof]

/-- What the clauses answer for a stream: one command after the other. -/
def proofAnswered : List Command → B
  | [] => answer model definition.rewrites[0] fun _ _ => model.junk
  | command :: proof => model.operation "Then" [command.answered model number, proofAnswered proof]

/-- A pattern as a value of a host, formed by `UNext` and `UEnd`. -/
def patternValue : List Part → B
  | [] => model.operation "UEnd" []
  | part :: pattern => model.operation "UNext" [part.value model number, patternValue pattern]

/-- What the clauses answer for a pattern: one command after the other. -/
def patternAnswered : List Part → B
  | [] => answer model definition.rewrites[19] fun _ _ => model.junk
  | part :: pattern => model.operation "Then" [part.answered model number, patternAnswered pattern]

variable {model}

/-! In a host that satisfies the definition, its own answers are those of the clauses. -/

theorem prove_eq_answered (satisfies : Satisfies model definition) (command : Command) :
    model.operation "prove" [command.value model number] = command.answered model number :=
  (command.asked model number).symm.trans (satisfies _ command.clause_mem _)

theorem unify_eq_answered (satisfies : Satisfies model definition) (part : Part) :
    model.operation "unify" [part.value model number] = part.answered model number :=
  (part.asked model number).symm.trans (satisfies _ part.clause_mem _)

theorem run_eq_answered (satisfies : Satisfies model definition) (proof : List Command) :
    model.operation "run" [proofValue model number proof] = proofAnswered model number proof := by
  induction proof with
  | nil =>
    have same := satisfies definition.rewrites[0] (List.getElem_mem _) fun _ _ => model.junk
    rwa [question_of_closed (closed_clause (List.getElem_mem _))] at same
  | cons command proof ih =>
    have same := satisfies definition.rewrites[1] (List.getElem_mem _) fun
      | "c", _ => command.value model number
      | _, _ => proofValue model number proof
    rw [question_of_closed (closed_clause (List.getElem_mem _)),
      answer_of_closed (closed_clause (List.getElem_mem _))] at same
    rw [proofAnswered, ← prove_eq_answered number satisfies, ← ih]
    exact same

theorem match_eq_answered (satisfies : Satisfies model definition) (pattern : List Part) :
    model.operation "match" [patternValue model number pattern] = patternAnswered model number pattern := by
  induction pattern with
  | nil =>
    have same := satisfies definition.rewrites[19] (List.getElem_mem _) fun _ _ => model.junk
    rwa [question_of_closed (closed_clause (List.getElem_mem _))] at same
  | cons part pattern ih =>
    have same := satisfies definition.rewrites[20] (List.getElem_mem _) fun
      | "u", _ => part.value model number
      | _, _ => patternValue model number pattern
    rw [question_of_closed (closed_clause (List.getElem_mem _)),
      answer_of_closed (closed_clause (List.getElem_mem _))] at same
    rw [patternAnswered, ← unify_eq_answered number satisfies, ← ih]
    exact same

end Formers

section Machine

variable (tables : Tables) (mode : Mode)

@[simp] theorem Command.value_host (command : Command) :
    command.value (host tables mode) .number = .command command := by cases command <;> rfl

@[simp] theorem Part.value_host (part : Part) : part.value (host tables mode) .number = .part part := by
  cases part <;> rfl

@[simp] theorem proofValue_host (proof : List Command) :
    proofValue (host tables mode) .number proof = .proof proof := by
  induction proof with
  | nil => rfl
  | cons command proof ih => simp only [proofValue, Command.value_host, ih]; rfl

@[simp] theorem patternValue_host (pattern : List Part) :
    patternValue (host tables mode) .number pattern = .pattern pattern := by
  induction pattern with
  | nil => rfl
  | cons part pattern ih => simp only [patternValue, Part.value_host, ih]; rfl

/-- What the clause of a command answers in the host: the verified step. -/
theorem command_answered (command : Command) :
    command.answered (host tables mode) .number = .action (onProof (stepCommand tables mode command)) := by
  rw [← prove_eq_answered _ (host_satisfies tables mode), Command.value_host]
  rfl

/-- What the clause of a command of a pattern answers in the host: the verified step of the unifier. -/
theorem part_answered (part : Part) :
    part.answered (host tables mode) .number = .action (onMatching (unifyPart part)) := by
  rw [← unify_eq_answered _ (host_satisfies tables mode), Part.value_host]
  rfl

/-- **Every opcode of a proof has its clause**: the machine's step at an opcode is what the clause of
the command that it is read as answers. -/
theorem step_answered (code : ProofCmd) (state : Formats.MMB.State) (now : Option Matching) :
    ((Command.read state.heap code).answered (host tables mode) .number).perform ⟨state, now⟩ =
      (step tables mode state code).map (Machine.mk · now) := by
  rw [command_answered]
  simp [Value.perform, onProof, stepCommand]

/-- **The commands that one opcode writes are together the machine's one command**: the machine performs
an opcode exactly when the clause of one of them does, with the same result. -/
theorem step_iff (code : ProofCmd) (state after : Formats.MMB.State) (now : Option Matching) :
    step tables mode state code = some after ↔ ∃ command : Command, command.code? = some code ∧
      (command.answered (host tables mode) .number).perform ⟨state, now⟩ = some ⟨after, now⟩ := by
  constructor
  · intro stepped
    exact ⟨_, Command.code?_read state.heap code, by rw [step_answered, stepped]; rfl⟩
  · rintro ⟨command, written, answered⟩
    rw [command_answered] at answered
    simp only [Value.perform, onProof, stepCommand, written, Option.bind_some, Option.map_eq_some_iff,
      Machine.mk.injEq, and_true, exists_eq_right] at answered
    split at answered
    · exact answered
    · cases answered

/-- The machine after a step of the unifier. -/
def Matching.after (state : Formats.MMB.State) (now : Matching) (u : Unifier) : Machine :=
  ⟨{ state with stack := u.main, hyps := u.hyps }, some ⟨now.purpose, u.stack, u.heap⟩⟩

/-- The unifier's state in the machine. -/
def Matching.unifier (state : Formats.MMB.State) (now : Matching) : Unifier :=
  ⟨now.targets, now.parts, state.stack, state.hyps⟩

/-- **Every opcode of a pattern has its clause**: the unifier's step at an opcode is what the clause of
the command that it is read as answers. -/
theorem unifyStep_answered (code : UnifyCmd) (state : Formats.MMB.State) (now : Matching) :
    ((Part.read now.purpose code).answered (host tables mode) .number).perform ⟨state, some now⟩ =
      (unifyStep state.store now.purpose (now.unifier state) code).map (now.after state) := by
  rw [part_answered]
  simp only [Value.perform, onMatching, unifyPart, Part.code_read, ite_true, Option.bind_some]
  rfl

/-- **The two readings of a hypothesis are together the unifier's one command.** -/
theorem unifyStep_iff (code : UnifyCmd) (state : Formats.MMB.State) (now : Matching) (after : Machine) :
    (unifyStep state.store now.purpose (now.unifier state) code).map (now.after state) = some after ↔
      ∃ part : Part, part.code = code ∧
        (part.answered (host tables mode) .number).perform ⟨state, some now⟩ = some after := by
  constructor
  · intro stepped
    exact ⟨_, Part.code_read now.purpose code, by rw [unifyStep_answered, stepped]⟩
  · rintro ⟨part, rfl, answered⟩
    rw [part_answered] at answered
    simp only [Value.perform, onMatching, unifyPart, Option.bind_some] at answered
    split at answered
    · exact answered
    · cases answered

/-! ## Whole streams -/

theorem readStream_written {codes : List ProofCmd} {state : Formats.MMB.State} {proof : List Command}
    (read : readStream tables mode state codes = some proof) : proof.mapM Command.code? = some codes := by
  induction codes generalizing state proof with
  | nil => simp only [readStream, Option.some.injEq] at read; subst read; rfl
  | cons code codes ih =>
    simp only [readStream, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
    obtain ⟨after, _, rest, read, rfl⟩ := read
    simp [List.mapM_cons, ih read]

theorem run_read {codes : List ProofCmd} {state after : Formats.MMB.State}
    (ran : Formats.MMB.run tables mode state codes = some after) :
    ∃ proof, readStream tables mode state codes = some proof := by
  induction codes generalizing state with
  | nil => exact ⟨[], rfl⟩
  | cons code codes ih =>
    obtain ⟨next, stepped, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨proof, read⟩ := ih ran
    exact ⟨Command.read state.heap code :: proof, by simp [readStream, stepped, read]⟩

/-- **The value of a whole proof is the machine's run**: the machine performs a stream of opcodes exactly
when the definition runs some stream of commands that they write, with the same result. -/
theorem run_iff (codes : List ProofCmd) (state after : Formats.MMB.State) (now : Option Matching) :
    Formats.MMB.run tables mode state codes = some after ↔ ∃ proof, proof.mapM Command.code? = some codes ∧
      ((host tables mode).operation "run" [proofValue (host tables mode) .number proof]).perform ⟨state, now⟩ =
        some ⟨after, now⟩ := by
  constructor
  · intro ran
    obtain ⟨proof, read⟩ := run_read tables mode ran
    have written := readStream_written tables mode read
    refine ⟨proof, written, ?_⟩
    rw [proofValue_host]
    change onProof (runStream tables mode proof) ⟨state, now⟩ = _
    simp [onProof, runStream, written, read, ran]
  · rintro ⟨proof, written, ran⟩
    rw [proofValue_host] at ran
    change onProof (runStream tables mode proof) ⟨state, now⟩ = _ at ran
    simp only [onProof, runStream, written, Option.bind_some, Option.map_eq_some_iff, Machine.mk.injEq, and_true,
      exists_eq_right] at ran
    split at ran
    · exact ran
    · cases ran

/-- **The value of a whole pattern is the unifier's run.** -/
theorem unifyRun_answered (codes : List UnifyCmd) (state : Formats.MMB.State) (now : Matching) :
    ((host tables mode).operation "match"
        [patternValue (host tables mode) .number (codes.map (Part.read now.purpose))]).perform ⟨state, some now⟩ =
      (unifyRun state.store now.purpose (now.unifier state) codes).map (now.after state) := by
  rw [patternValue_host]
  change onMatching (unifyPattern (codes.map (Part.read now.purpose))) ⟨state, some now⟩ = _
  simp only [onMatching, unifyPattern, Part.codes_read, ite_true, Option.bind_some]
  rfl

/-! ## Acceptance -/

/-- From a start, the definition's `run` of the commands reaches a state that passes a test. -/
def accepts (start : Option Formats.MMB.State) (test : Formats.MMB.State → Bool) (proof : List Command) : Bool :=
  (start.bind fun loaded =>
    ((host tables mode).operation "run" [proofValue (host tables mode) .number proof]).perform
      ⟨loaded, none⟩).any (test ·.proof)

theorem accepts_iff (start : Option Formats.MMB.State) (test : Formats.MMB.State → Bool) (codes : List ProofCmd) :
    (start.bind fun loaded => Formats.MMB.run tables mode loaded codes).any test = true ↔
      ∃ proof, proof.mapM Command.code? = some codes ∧ accepts tables mode start test proof = true := by
  cases start with
  | none => simp [accepts]
  | some loaded =>
    simp only [accepts, Option.bind_some, Option.any_eq_true]
    constructor
    · rintro ⟨after, ran, passed⟩
      obtain ⟨proof, written, ran⟩ := (run_iff tables mode codes loaded after none).mp ran
      exact ⟨proof, written, _, ran, passed⟩
    · rintro ⟨proof, written, ⟨after, now⟩, ran, passed⟩
      have kept : now = none := by
        rw [proofValue_host] at ran
        change onProof (runStream tables mode proof) ⟨loaded, none⟩ = _ at ran
        simp only [onProof, Option.map_eq_some_iff, Machine.mk.injEq] at ran
        exact ran.choose_spec.2.2.symm
      subst kept
      exact ⟨after, (run_iff tables mode codes loaded after none).mpr ⟨proof, written, ran⟩, passed⟩

/-- What a finished stream leaves on the stack, and nothing else: the proof of a theorem, or the statement
of an axiom or the body of a defined term. -/
def finished (proved : Bool) (state : Formats.MMB.State) : Option Nat :=
  match proved, state.stack with
  | true, [.proof x] => some x
  | false, [.expr x] => some x
  | _, _ => none

/-- A finished expression matches a pattern, by the definition's `match`, at the arguments that the
stream started from. -/
def fitsPattern (purpose : UMode) (codes : List UnifyCmd) (arguments : Nat) (state : Formats.MMB.State)
    (x : Nat) : Bool :=
  (((host tables mode).operation "match"
    [patternValue (host tables mode) .number (codes.map (Part.read purpose))]).perform
      ⟨{ state with stack := [] }, some ⟨purpose, [x], (List.range arguments).map (·, false)⟩⟩).isSome

/-- A finished stream proves a theorem, or states an axiom: what it leaves has a provable sort and matches
the statement, together with the hypotheses of the proof. -/
def establishes (entry : ThmEntry) (isAxiom : Bool) (state : Formats.MMB.State) : Bool :=
  (finished (!isAxiom) state).any fun x =>
    ((state.typeOf x).bind fun type => tables.sorts[type.sort]?).any (·.provable) &&
      fitsPattern tables .assertion .statement entry.unify entry.args.length state x

/-- A finished stream builds the body of a defined term: what it leaves has the declared sort, depends on
nothing that the declaration does not mention, and matches the body. -/
def builds (entry : TermEntry) (body : List UnifyCmd) (state : Formats.MMB.State) : Bool :=
  (finished false state).any fun x => (state.typeOf x).any fun type =>
    type.fits entry.ret && decide (type.deps ⊆ entry.ret.deps) &&
      fitsPattern tables .definition .definition body entry.args.length state x

/-- The state from which the body of a term is built, if its declaration is in order. -/
def declared (entry : TermEntry) : Option Formats.MMB.State :=
  tables.sorts[entry.sort]?.bind fun info =>
    if !info.pure && entry.ret.sort == entry.sort && entry.ret.bound = false then
      (loadArgs tables.sorts (entry.args ++ [entry.ret])).map (·.forTermProof entry.args.length)
    else none

theorem fitsPattern_eq (purpose : UMode) (codes : List UnifyCmd) (arguments : Nat) (state : Formats.MMB.State)
    (x : Nat) : fitsPattern tables mode purpose codes arguments state x =
      (unifyRun state.store purpose ⟨[x], (List.range arguments).map (·, false), [], state.hyps⟩ codes).isSome := by
  rw [fitsPattern, unifyRun_answered tables mode codes { state with stack := [] }
    ⟨purpose, [x], (List.range arguments).map (·, false)⟩, Option.isSome_map]
  rfl

theorem establishes_eq (entry : ThmEntry) (isAxiom : Bool) (state : Formats.MMB.State) :
    establishes tables entry isAxiom state = finishAssertion tables entry state isAxiom := by
  have provable (sort : Option Mettapedia.Languages.MM0.Kernel.SortInfo) :
      (sort.map (·.provable)).getD false = sort.any (·.provable) := by cases sort <;> rfl
  obtain ⟨store, stack, heap, hyps, nextBound, varCount⟩ := state
  rcases stack with _ | ⟨_ | x | _ | _, _ | ⟨other, rest⟩⟩ <;> cases isAxiom <;> first
    | rfl
    | (simp only [establishes, finished, finishAssertion, Bool.not_true, Bool.not_false, Option.any_some]
       rw [fitsPattern_eq, provable])

theorem checkAssertion_eq (entry : ThmEntry) (codes : List ProofCmd) (isAxiom : Bool) :
    checkAssertion tables entry codes isAxiom = ((loadArgs tables.sorts entry.args).bind fun loaded =>
      Formats.MMB.run tables .assertion loaded codes).any (finishAssertion tables entry · isAxiom) := by
  unfold checkAssertion
  cases (loadArgs tables.sorts entry.args).bind fun loaded => Formats.MMB.run tables .assertion loaded codes <;> rfl

/-- **Acceptance by the definition is acceptance by MM0's checker**, for the proof of a theorem and for the
statement of an axiom: a stream of opcodes is accepted exactly when the definition runs some stream of
commands that they write, from the arguments of the statement, to a state that establishes it. -/
theorem assertion_iff (entry : ThmEntry) (isAxiom : Bool) (codes : List ProofCmd) :
    checkAssertion tables entry codes isAxiom = true ↔ ∃ proof, proof.mapM Command.code? = some codes ∧
      accepts tables .assertion (loadArgs tables.sorts entry.args) (establishes tables entry isAxiom) proof =
        true := by
  rw [checkAssertion_eq, ← accepts_iff, funext (establishes_eq tables entry isAxiom)]

theorem checkTermDecl_eq (entry : TermEntry) {body : List UnifyCmd} (defined : entry.value = some body)
    (codes : List ProofCmd) : checkTermDecl tables entry codes = ((declared tables entry).bind fun loaded =>
      Formats.MMB.run tables .definition loaded codes).any (builds tables entry body) := by
  unfold checkTermDecl declared
  rw [defined]
  cases tables.sorts[entry.sort]? with
  | none => rfl
  | some info =>
    simp only [Option.bind_some]
    cases (!info.pure && entry.ret.sort == entry.sort && decide (entry.ret.bound = false)) with
    | false => rfl
    | true =>
      simp only [Bool.true_and, ite_true]
      cases loadArgs tables.sorts (entry.args ++ [entry.ret]) with
      | none => rfl
      | some loaded =>
        simp only [Option.map_some, Option.bind_some]
        cases Formats.MMB.run tables .definition (loaded.forTermProof entry.args.length) codes with
        | none => rfl
        | some after =>
          obtain ⟨store, stack, heap, hyps, nextBound, varCount⟩ := after
          rcases stack with _ | ⟨x | _ | _ | _, _ | ⟨other, rest⟩⟩
          case cons.expr.nil =>
            simp only [Option.any_some, builds, finished, fitsPattern_eq, State.typeOf]
            rw [unifyRun_definition store [] hyps body ⟨[x], (List.range entry.args.length).map (·, false), [], []⟩,
              Option.isSome_map]
            cases (store[x]?).map (·.type) <;> rfl
          all_goals rfl

/-- **So it is for the body of a defined term.** -/
theorem term_iff (entry : TermEntry) {body : List UnifyCmd} (defined : entry.value = some body)
    (codes : List ProofCmd) :
    checkTermDecl tables entry codes = true ↔ ∃ proof, proof.mapM Command.code? = some codes ∧
      accepts tables .definition (declared tables entry) (builds tables entry body) proof = true := by
  rw [checkTermDecl_eq tables entry defined, ← accepts_iff]

end Machine

/-! ## Which statements have an accepted stream -/

section Completeness
open StreamCompleteness (Admitted Justified TermJustified)
open MeTTa.StreamReading (terms)
open MeTTa.DeclarationSoundness (Allowed sorts)
open MeTTa.FileSoundness (definitions theorems)

variable {tables : Tables}

/-- **The clauses accept some proof for an entry exactly if the entry is justified**, over the tables of an
admitted theory. -/
theorem accepts_iff_justified (admitted : Admitted tables) (entry : ThmEntry) (isAxiom : Bool) :
    (∃ codes proof, proof.mapM Command.code? = some codes ∧
      accepts tables .assertion (loadArgs tables.sorts entry.args) (establishes tables entry isAxiom) proof = true) ↔
      Justified tables entry isAxiom := by
  rw [← StreamCompleteness.accepted_iff_justified admitted]
  exact exists_congr fun codes => (assertion_iff tables entry isAxiom codes).symm

/-- **They accept some proof for a theorem exactly if the kernel derives its statement**, with some dummy
variables of allowed sorts. -/
theorem accepts_iff_derivable (admitted : Admitted tables) {entry : ThmEntry} {declaration : Kernel.TheoremDecl}
    (declares : Statements.theoremDecl tables.terms entry = some declaration)
    (loads : (loadArgs tables.sorts entry.args).isSome)
    (hypotheses : ∀ h ∈ declaration.hypotheses, h.IsStatement (sorts tables) (terms tables) declaration.arguments) :
    (∃ codes proof, proof.mapM Command.code? = some codes ∧
      accepts tables .assertion (loadArgs tables.sorts entry.args) (establishes tables entry false) proof = true) ↔
      ∃ dummies : List Nat, (∀ sort ∈ dummies, Allowed (sorts tables) sort) ∧
        Kernel.Derives (terms tables) (definitions tables) (theorems tables)
          (declaration.arguments ++ dummies.map Kernel.Binder.bound) declaration.hypotheses declaration.conclusion := by
  rw [← StreamCompleteness.accepted_iff_derivable admitted declares loads hypotheses]
  exact exists_congr fun codes => (assertion_iff tables entry false codes).symm

/-- **They accept some proof for the body of a defined term exactly if its declaration is justified.** -/
theorem accepts_iff_term_justified (admitted : Admitted tables) (entry : TermEntry) {body : List UnifyCmd}
    (defined : entry.value = some body) :
    (∃ codes proof, proof.mapM Command.code? = some codes ∧
      accepts tables .definition (declared tables entry) (builds tables entry body) proof = true) ↔
      TermJustified tables entry := by
  rw [← StreamCompleteness.term_accepted_iff_justified admitted]
  exact exists_congr fun codes => (term_iff tables entry defined codes).symm

end Completeness

/-! ## Runtimes -/

section Runtimes

open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)
open Mettapedia.Languages.MM0.Kernel (TermSignature TheoremSignature)

/-- The effects of which the clauses compose their answers. -/
def effects : List String :=
  ["Skip", "Refuse", "Then", "InTheorem", "InApplication", "InStatement", "InDefinition",
    "ReadExpr", "ReadProof", "ReadGoal", "ReadEquality", "ReadTarget", "ReadHyp", "MakeTerm", "Fresh",
    "Instantiate", "MatchBody", "PushExpr", "PushProof", "PushGoal", "PushEquality", "KeepExpr", "KeepProof",
    "KeepEquality", "Recall", "Remember", "Assume", "Provable", "Stored", "Identical", "SameHead",
    "CompareFields", "Target", "Fields", "HasHead", "SameReference", "SavePart", "BoundSort", "Apart",
    "BindDummy", "Exhausted", "Discharged"]

/-- A runtime for MM0's proofs: a meaning in values of its own for the operations of the definition, the
numbers that commands carry as it has them, its step for each command, what its values do to its own
states, and the command that it reads an opcode as in a state. -/
structure Runtime (B S : Type) where
  model : FiniteModel B
  number : Nat → B
  prove : Command → B
  perform : B → S → Option S
  read : S → ProofCmd → Command

variable {B S : Type}

namespace Runtime

/-- A runtime performs a stream opcode by opcode. -/
def run (runtime : Runtime B S) : List ProofCmd → S → Option S
  | [], state => some state
  | code :: codes, state =>
      (runtime.perform (runtime.prove (runtime.read state code)) state).bind (runtime.run codes)

/-- It accepts a stream that leads from the start to a state that passes the test. -/
def check (runtime : Runtime B S) (start : Option S) (test : S → Bool) (codes : List ProofCmd) : Bool :=
  (start.bind (runtime.run codes)).any test

/-- A runtime as a checker of theorems: it loads the arguments of the statement, performs the stream, and
tests the state that it reaches. -/
def checker (runtime : Runtime B S) (load : ThmEntry → Option S) (test : ThmEntry → S → Bool) :
    Checker ThmEntry (List ProofCmd) where
  check entry := runtime.check (load entry) (test entry)

end Runtime

/-- How what a runtime does compares to what the machine does: both refuse, or both go on, to related
states. A runtime with limits of its own may also refuse where the machine goes on. -/
inductive Outcome (states : Machine → S → Prop) (limited : Prop) : Option Machine → Option S → Prop
  | refused : Outcome states limited none none
  | limit {after : Machine} : limited → Outcome states limited (some after) none
  | related {after : Machine} {state : S} : states after state → Outcome states limited (some after) (some state)

theorem Outcome.bind {states : Machine → S → Prop} {limited : Prop} {first : Option Machine} {second : Option S}
    (outcome : Outcome states limited first second) {next : Machine → Option Machine} {next' : S → Option S}
    (rest : ∀ {after state}, states after state → Outcome states limited (next after) (next' state)) :
    Outcome states limited (first.bind next) (second.bind next') := by
  cases outcome with
  | refused => exact .refused
  | @limit after limit =>
    cases ran : next after with
    | none => simpa [ran] using Outcome.refused
    | some final => simpa [ran] using Outcome.limit limit
  | related related => exact rest related

/-- **A runtime represents the verified machine** when its effects correspond to the machine's, where a
read binds expressions that represent those of the machine; its step for each command, and its
matching of a theorem's statement and of a term's body, are what their clauses answer; and on related
states, corresponding actions have related outcomes and opcodes are read alike.

A runtime that runs the clauses has such steps by construction, and one with steps of its own has them
if it satisfies the definition (`of_satisfies`). Nothing else is asked of how it proves, runs, unifies or
matches. -/
structure Represents (tables : Tables) (mode : Mode) (runtime : Runtime B S) (relation : Value → B → Prop)
    (expression : Reference → B → Prop) (states : Machine → S → Prop) (limited : Prop) : Prop where
  corresponds : Corresponds relation (fun value own => ∃ x, value = .expression x ∧ expression x own)
    (host tables mode) runtime.model effects
  numbers : ∀ n, relation (.number n) (runtime.number n)
  proves : ∀ command, runtime.prove command = command.answered runtime.model runtime.number
  statements : ∀ t, runtime.model.operation "match" [runtime.model.operation "Statement" [runtime.number t]] =
    patternAnswered runtime.model runtime.number (statementOf tables t)
  bodies : ∀ x own, expression x own → runtime.model.operation "match" [runtime.model.operation "Body" [own]] =
    patternAnswered runtime.model runtime.number (bodyOf tables x)
  performs : ∀ {action own}, relation (.action action) own → ∀ {machine state}, states machine state →
    Outcome states limited (action machine) (runtime.perform own state)
  reads : ∀ {machine state}, states machine state → ∀ code,
    runtime.read state code = Command.read machine.proof.heap code

namespace Represents

variable {tables : Tables} {mode : Mode} {runtime : Runtime B S} {relation : Value → B → Prop}
  {expression : Reference → B → Prop} {states : Machine → S → Prop} {limited : Prop}

/-- **A runtime with steps of its own**, those that its model gives `prove` and `match`, represents the
machine if it satisfies the definition, its effects correspond, and its tables hold the patterns of the
statements and bodies. Nothing is assumed about how it proves, runs, unifies or matches. -/
theorem of_satisfies (satisfies : Satisfies runtime.model definition)
    (own : ∀ command, runtime.prove command =
      runtime.model.operation "prove" [command.value runtime.model runtime.number])
    (corresponds : Corresponds relation (fun value own => ∃ x, value = .expression x ∧ expression x own)
      (host tables mode) runtime.model effects)
    (numbers : ∀ n, relation (.number n) (runtime.number n))
    (statements : ∀ t, runtime.model.operation "Statement" [runtime.number t] =
      patternValue runtime.model runtime.number (statementOf tables t))
    (bodies : ∀ x own, expression x own → runtime.model.operation "Body" [own] =
      patternValue runtime.model runtime.number (bodyOf tables x))
    (performs : ∀ {action own}, relation (.action action) own → ∀ {machine state}, states machine state →
      Outcome states limited (action machine) (runtime.perform own state))
    (reads : ∀ {machine state}, states machine state → ∀ code,
      runtime.read state code = Command.read machine.proof.heap code) :
    Represents tables mode runtime relation expression states limited where
  corresponds := corresponds
  numbers := numbers
  proves command := (own command).trans (prove_eq_answered _ satisfies command)
  statements t := by rw [statements, match_eq_answered _ satisfies]
  bodies x own same := by rw [bodies x own same, match_eq_answered _ satisfies]
  performs := performs
  reads := reads

/-- The clause of a command of a pattern answers in a runtime with a value that corresponds to the
verified step of the unifier. -/
theorem part (represents : Represents tables mode runtime relation expression states limited) (part : Part) :
    relation (.action (onMatching (unifyPart part))) (part.answered runtime.model runtime.number) := by
  rw [← part_answered tables mode]
  exact represents.corresponds.answer (by cases part <;> simp only [Part.clause] <;> decide +kernel)
    fun _ _ _ _ => represents.numbers _

/-- **Matching by the clauses is the unifier's run**, in every runtime. -/
theorem pattern (represents : Represents tables mode runtime relation expression states limited)
    (pattern : List Part) : relation (.action (onMatching (unifyPattern pattern)))
      (patternAnswered runtime.model runtime.number pattern) := by
  induction pattern with
  | nil =>
    have asked : (.action (onMatching (unifyPattern [])) : Value) = patternAnswered (host tables mode) .number [] := by
      rw [← match_eq_answered _ (host_satisfies tables mode), patternValue_host]
      rfl
    rw [asked]
    exact represents.corresponds.answer (by decide +kernel) fun _ _ _ _ => represents.corresponds.junk
  | cons part pattern ih =>
    rw [match_cons]
    exact represents.corresponds.operation "Then" (by decide) (.cons (represents.part part) (.cons ih .nil))

/-- **A runtime's step for a command corresponds to the machine's.** -/
theorem command (represents : Represents tables mode runtime relation expression states limited)
    (command : Command) :
    relation (.action (onProof (stepCommand tables mode command))) (runtime.prove command) := by
  rw [represents.proves]
  have effect := @(represents.corresponds.operation)
  have introduced {x : Value} {own : B} (same : ∃ y, x = .expression y ∧ expression y own) : relation x own :=
    represents.corresponds.introduced same
  cases command with
  | thm t =>
    rw [Command.answered_eq]
    change relation _ (runtime.model.operation "InTheorem" [runtime.model.operation "Instantiate" [runtime.number t,
      runtime.model.operation "match" [runtime.model.operation "Statement" [runtime.number t]],
      runtime.model.lam fun x => runtime.model.operation "PushProof" [x]]])
    rw [represents.statements, thm_clause]
    exact effect "InTheorem" (by decide) (.cons (effect "Instantiate" (by decide)
      (.cons (represents.numbers t) (.cons (represents.pattern _) (.cons (represents.corresponds.lam fun _ _ same =>
        effect "PushProof" (by decide) (.cons (introduced same) .nil)) .nil)))) .nil)
  | thmSave t =>
    rw [Command.answered_eq]
    change relation _ (runtime.model.operation "InTheorem" [runtime.model.operation "Instantiate" [runtime.number t,
      runtime.model.operation "match" [runtime.model.operation "Statement" [runtime.number t]],
      runtime.model.lam fun x => runtime.model.operation "Then" [runtime.model.operation "PushProof" [x],
        runtime.model.operation "KeepProof" [x]]]])
    rw [represents.statements, thmSave_clause]
    exact effect "InTheorem" (by decide) (.cons (effect "Instantiate" (by decide)
      (.cons (represents.numbers t) (.cons (represents.pattern _) (.cons (represents.corresponds.lam fun _ _ same =>
        effect "Then" (by decide) (.cons (effect "PushProof" (by decide) (.cons (introduced same) .nil))
          (.cons (effect "KeepProof" (by decide) (.cons (introduced same) .nil)) .nil))) .nil)))) .nil)
  | unfold =>
    let shape {A : Type} (model : FiniteModel A) : A :=
      model.operation "ReadExpr" [model.lam fun z => model.operation "ReadGoal" [model.lam fun x => model.lam fun y =>
        model.operation "Then" [model.operation "MatchBody" [x, z, model.operation "match"
          [model.operation "Body" [x]]], model.operation "PushGoal" [z, y]]]]
    rw [← command_answered tables mode, Command.answered_eq, Command.answered_eq]
    change relation (shape (host tables mode)) (shape runtime.model)
    refine effect "ReadExpr" (by decide) (.cons (represents.corresponds.lam fun z own sameZ =>
      effect "ReadGoal" (by decide) (.cons (represents.corresponds.lam fun x own' sameX =>
        represents.corresponds.lam fun y own'' sameY => ?_) .nil)) .nil)
    obtain ⟨x, rfl, same⟩ := sameX
    rw [represents.bodies x own' same]
    exact effect "Then" (by decide) (.cons (effect "MatchBody" (by decide) (.cons (introduced ⟨x, rfl, same⟩)
      (.cons (introduced sameZ) (.cons (represents.pattern _) .nil))))
      (.cons (effect "PushGoal" (by decide) (.cons (introduced sameZ) (.cons (introduced sameY) .nil))) .nil))
  | _ =>
    rw [← command_answered tables mode]
    exact represents.corresponds.answer (by simp only [Command.clause]; decide +kernel) fun _ _ _ _ =>
      represents.numbers _

/-- **On related states every pattern leads to related states.** -/
theorem matched (represents : Represents tables mode runtime relation expression states limited)
    (codes : List UnifyCmd) {state : Formats.MMB.State} {now : Matching} {own : S}
    (related : states ⟨state, some now⟩ own) :
    Outcome states limited
      ((unifyRun state.store now.purpose (now.unifier state) codes).map (now.after state))
      (runtime.perform (patternAnswered runtime.model runtime.number (codes.map (Part.read now.purpose))) own) := by
  have here := represents.performs (represents.pattern (codes.map (Part.read now.purpose))) related
  simp only [onMatching, unifyPattern, Part.codes_read, ite_true, Option.bind_some] at here
  exact here

/-- **On related states every stream leads to related states**: a runtime performs a stream of opcodes as
the machine does. -/
theorem run (represents : Represents tables mode runtime relation expression states limited)
    (codes : List ProofCmd) {machine : Machine} {state : S} (related : states machine state) :
    Outcome states limited ((Formats.MMB.run tables mode machine.proof codes).map (Machine.mk · machine.matching))
      (runtime.run codes state) := by
  induction codes generalizing machine state with
  | nil => exact .related related
  | cons code codes ih =>
    have here := represents.performs (represents.command (Command.read machine.proof.heap code)) related
    have stepped : onProof (stepCommand tables mode (Command.read machine.proof.heap code)) machine =
        (step tables mode machine.proof code).map (Machine.mk · machine.matching) := by
      simp [onProof, stepCommand]
    have split : (Formats.MMB.run tables mode machine.proof (code :: codes)).map (Machine.mk · machine.matching) =
        ((step tables mode machine.proof code).map (Machine.mk · machine.matching)).bind fun after =>
          (Formats.MMB.run tables mode after.proof codes).map (Machine.mk · after.matching) := by
      simp only [Formats.MMB.run]
      cases step tables mode machine.proof code <;> rfl
    rw [stepped] at here
    rw [split, Runtime.run, represents.reads related code]
    exact here.bind ih

/-- **A runtime gives the machine's verdict**, unless a limit of its own makes it refuse, from a start
related to the machine's and with a test that agrees with the machine's on related states. -/
theorem check (represents : Represents tables mode runtime relation expression states limited)
    {start : Option Formats.MMB.State} {test : Formats.MMB.State → Bool} {own : Option S} {ownTest : S → Bool}
    (starts : Outcome states limited (start.map (Machine.mk · none)) own)
    (tests : ∀ {machine state}, states machine state → ownTest state = test machine.proof) (codes : List ProofCmd) :
    runtime.check own ownTest codes =
        (start.bind fun loaded => Formats.MMB.run tables mode loaded codes).any test ∨
      limited ∧ runtime.check own ownTest codes = false := by
  have reached := starts.bind fun related => represents.run codes related
  have same : (start.map (Machine.mk · none)).bind (fun machine =>
        (Formats.MMB.run tables mode machine.proof codes).map (Machine.mk · machine.matching)) =
      (start.bind fun loaded => Formats.MMB.run tables mode loaded codes).map (Machine.mk · none) := by
    cases start <;> rfl
  rw [same] at reached
  unfold Runtime.check
  generalize (start.bind fun loaded => Formats.MMB.run tables mode loaded codes) = after at reached ⊢
  generalize own.bind (runtime.run codes) = ownAfter at reached ⊢
  cases after with
  | none => cases reached; exact .inl rfl
  | some after =>
    cases reached with
    | limit limit => exact .inr ⟨limit, rfl⟩
    | related related => exact .inl (tests related)

section Theorems

variable {load : ThmEntry → Option S} {test : ThmEntry → S → Bool}

/-- **A runtime without limits of its own accepts exactly the streams that MM0's checker accepts**, for the
proof of a theorem and for the statement of an axiom. -/
theorem exact (represents : Represents tables .assertion runtime relation expression states limited)
    (unlimited : ¬ limited) (isAxiom : Bool)
    (starts : ∀ entry, Outcome states limited
      ((loadArgs tables.sorts entry.args).map (Machine.mk · none)) (load entry))
    (tests : ∀ entry {machine state}, states machine state →
      test entry state = finishAssertion tables entry machine.proof isAxiom)
    (entry : ThmEntry) (codes : List ProofCmd) :
    (runtime.checker load test).check entry codes = checkAssertion tables entry codes isAxiom := by
  rw [checkAssertion_eq]
  exact (represents.check (test := (finishAssertion tables entry · isAxiom)) (starts entry) (tests entry)
    codes).resolve_right fun refused => unlimited refused.1

/-- **So it is for the body of a defined term.** -/
theorem exact_term (represents : Represents tables .definition runtime relation expression states limited)
    (unlimited : ¬ limited) {entry : TermEntry} {body : List UnifyCmd} (defined : entry.value = some body)
    {start : Option S} {passes : S → Bool}
    (starts : Outcome states limited ((declared tables entry).map (Machine.mk · none)) start)
    (tests : ∀ {machine state}, states machine state → passes state = builds tables entry body machine.proof)
    (codes : List ProofCmd) : runtime.check start passes codes = checkTermDecl tables entry codes := by
  rw [checkTermDecl_eq tables entry defined]
  exact (represents.check starts tests codes).resolve_right fun refused => unlimited refused.1

/-- **Every runtime of the definition is a sound checker of MM0's proofs**, whatever its limits: a stream
that it accepts for a theorem proves the decoded statement, by the rules of MM0's kernel, when the tables
agree with the kernel's declarations. -/
theorem sound (represents : Represents tables .assertion runtime relation expression states limited)
    (starts : ∀ entry, Outcome states limited
      ((loadArgs tables.sorts entry.args).map (Machine.mk · none)) (load entry))
    (tests : ∀ entry {machine state}, states machine state →
      test entry state = finishAssertion tables entry machine.proof false)
    {termSignature : TermSignature} {definitions : Kernel.Definition.Signature} {theorems : TheoremSignature}
    (declarations : MeTTa.ExecutedSoundness.KernelDeclarations termSignature definitions theorems tables) :
    (runtime.checker load test).Sound (MM0.StreamClaim termSignature definitions theorems tables) := by
  intro entry codes accepted
  refine MM0.streamChecker_sound declarations entry codes ?_
  change checkAssertion tables entry codes false = true
  rw [checkAssertion_eq]
  rcases represents.check (test := (finishAssertion tables entry · false)) (starts entry) (tests entry) codes
    with same | ⟨_, refused⟩
  · exact same.symm.trans accepted
  · exact absurd (accepted.symm.trans refused) (by decide)

end Theorems

end Represents

theorem Outcome.same {limited : Prop} (outcome : Option Machine) : Outcome Eq limited outcome outcome := by
  cases outcome with
  | none => exact .refused
  | some after => exact .related rfl

/-- The machine as a runtime with steps of its own, the verified ones. -/
def verified (tables : Tables) (mode : Mode) : Runtime Value Machine where
  model := host tables mode
  number := .number
  prove command := (host tables mode).operation "prove" [command.value (host tables mode) .number]
  perform := Value.perform
  read machine := Command.read machine.proof.heap

/-- **The conditions on a runtime are met** by the verified steps. -/
theorem verified_represents (tables : Tables) (mode : Mode) :
    Represents tables mode (verified tables mode) Eq (fun x own => own = .expression x) Eq False :=
  .of_satisfies (host_satisfies tables mode) (fun _ => rfl)
    { junk := rfl
      operation := fun _ _ _ _ same => by rw [List.forall₂_eq_eq_eq] at same; rw [same]; rfl
      introduced := by rintro _ _ ⟨x, rfl, rfl⟩; rfl
      lam := fun agree => congrArg Value.function (funext fun x => agree _ _ ⟨x, rfl, rfl⟩)
      lamMulti := fun _ => rfl
      collectionUnit := fun _ => rfl
      collectionJoin := by rintro _ _ _ _ _ rfl rfl; rfl }
    (fun _ => rfl) (fun t => (patternValue_host tables mode (statementOf tables t)).symm)
    (by rintro x _ rfl; exact (patternValue_host tables mode (bodyOf tables x)).symm)
    (by rintro action _ rfl _ _ rfl; exact .same _) (by rintro _ _ rfl _; rfl)

/-- The small effects alone, without the verified steps and runs. Of the questions it answers `match`, as
the clauses answer it. -/
def effectsOnly (tables : Tables) (mode : Mode) : FiniteModel Value where
  __ := host tables mode
  operation name arguments := match name, arguments with
    | "run", _ | "prove", _ | "unify", _ => .undefined
    | "match", arguments => match arguments with
        | [.pattern parts] => patternAnswered (host tables mode) .number parts
        | _ => .undefined
    | _, _ => operation tables mode name arguments

theorem effectsOnly_operation (tables : Tables) (mode : Mode) {name : String} (effect : name ∈ effects)
    (arguments : List Value) :
    (effectsOnly tables mode).operation name arguments = operation tables mode name arguments := by
  simp only [effectsOnly]
  split
  · exact absurd effect (by decide)
  · exact absurd effect (by decide)
  · exact absurd effect (by decide)
  · exact absurd effect (by decide)
  · rfl

/-- The machine as a runtime that runs the clauses, for a pattern as for a command: it has no steps of its
own. It refuses a state that is not allowed. -/
def byClauses (tables : Tables) (mode : Mode) (allowed : Machine → Bool) : Runtime Value Machine where
  model := effectsOnly tables mode
  number := .number
  prove := Command.answered (effectsOnly tables mode) .number
  perform value machine := (value.perform machine).filter allowed
  read machine := Command.read machine.proof.heap

/-- The effects of this runtime are those of the verified machine. -/
theorem effectsOnly_corresponds (tables : Tables) (mode : Mode) :
    Corresponds Eq (fun value own => ∃ x, value = .expression x ∧ own = .expression x)
      (host tables mode) (effectsOnly tables mode) effects where
  junk := rfl
  operation name effect _ _ same := by
    rw [List.forall₂_eq_eq_eq] at same
    rw [same, effectsOnly_operation tables mode effect]
    rfl
  introduced := by rintro _ _ ⟨x, rfl, rfl⟩; rfl
  lam agree := congrArg Value.function (funext fun x => agree _ _ ⟨x, rfl, rfl⟩)
  lamMulti _ := rfl
  collectionUnit _ := rfl
  collectionJoin := by rintro _ _ _ _ _ rfl rfl; rfl

theorem effectsOnly_pattern (tables : Tables) (mode : Mode) (pattern : List Part) :
    patternAnswered (host tables mode) .number pattern =
      patternAnswered (effectsOnly tables mode) .number pattern := by
  induction pattern with
  | nil => exact (effectsOnly_corresponds tables mode).answer (by decide +kernel) fun _ _ _ _ => rfl
  | cons part pattern ih =>
    have same : part.answered (host tables mode) .number = part.answered (effectsOnly tables mode) .number :=
      (effectsOnly_corresponds tables mode).answer (by cases part <;> simp only [Part.clause] <;> decide +kernel)
        fun _ _ _ _ => rfl
    simp only [patternAnswered, same, ih]
    rfl

/-- **They are met by the small effects and the clauses alone**, without a limit if every state is allowed. -/
theorem byClauses_represents (tables : Tables) (mode : Mode) (allowed : Machine → Bool) :
    Represents tables mode (byClauses tables mode allowed) Eq (fun x own => own = .expression x) Eq
      (∃ machine, allowed machine = false) where
  corresponds := effectsOnly_corresponds tables mode
  numbers _ := rfl
  proves _ := rfl
  statements t := effectsOnly_pattern tables mode (statementOf tables t)
  bodies := by rintro x _ rfl; exact effectsOnly_pattern tables mode (bodyOf tables x)
  performs := by
    rintro action _ rfl machine _ rfl
    change Outcome _ _ (action machine) ((action machine).filter allowed)
    cases action machine with
    | none => exact .refused
    | some after =>
      cases passed : allowed after with
      | false => simpa [Option.filter, passed] using Outcome.limit ⟨after, passed⟩
      | true => simpa [Option.filter, passed] using Outcome.related rfl
  reads := by rintro _ _ rfl _; rfl

/-- The checker of theorems that runs the clauses over the small effects, and refuses a proof that comes to
a state that is not allowed. -/
def running (tables : Tables) (allowed : Machine → Bool) : Checker ThmEntry (List ProofCmd) :=
  (byClauses tables .assertion allowed).checker
    (fun entry => (loadArgs tables.sorts entry.args).map (Machine.mk · none))
    fun entry machine => establishes tables entry false machine.proof

/-- **Running the clauses is MM0's checker.** -/
theorem running_check (tables : Tables) (entry : ThmEntry) (codes : List ProofCmd) :
    (running tables fun _ => true).check entry codes = checkAssertion tables entry codes false :=
  (byClauses_represents tables .assertion fun _ => true).exact (by simp) false (fun _ => .same _)
    (fun entry _ _ same => by rw [← same, establishes_eq]) entry codes

/-- **A limit on the states keeps it sound**, such as a limit on the number of bound variables. -/
theorem running_sound {tables : Tables} (allowed : Machine → Bool) {termSignature : TermSignature}
    {definitions : Kernel.Definition.Signature} {theorems : TheoremSignature}
    (declarations : MeTTa.ExecutedSoundness.KernelDeclarations termSignature definitions theorems tables) :
    (running tables allowed).Sound (MM0.StreamClaim termSignature definitions theorems tables) :=
  (byClauses_represents tables .assertion allowed).sound (fun _ => .same _)
    (fun entry _ _ same => by rw [← same, establishes_eq]) declarations

end Runtimes

namespace Controls

/-- The type of a proposition. -/
def prop : ExprType := ⟨0, false, ∅⟩

/-- The type of a number. -/
def num : ExprType := ⟨1, false, ∅⟩

/-- The type of a bound number variable, with its place among the bound variables. -/
def var (rank : Nat) : ExprType := ⟨1, true, {rank}⟩

/-- Two sorts, propositions and numbers, of which only the first is provable. The terms are `p → q`,
`∀ x, p`, `a = b`, and `closed p`, defined as `∀ x, p` for a variable `x` apart from `p`. The theorems are
`a = a`, and `p → ∀ x, p` for a `p` that does not depend on `x`. -/
def tables : Tables where
  sorts := [{ provable := true }, {}]
  terms := [⟨0, [prop, prop], prop, none⟩, ⟨0, [var 0, ⟨0, false, {0}⟩], prop, none⟩,
    ⟨0, [num, num], prop, none⟩, ⟨0, [prop], prop, some [.term 1, .dummy 1, .ref 0]⟩]
  thms := [⟨[num], [.term 2, .ref 0, .ref 0]⟩, ⟨[var 0, prop], [.term 0, .ref 1, .term 1, .ref 0, .ref 1]⟩]

/-- Whether running the clauses accepts a proof of this statement about two bound variables, `x` (heap
entry 0) and `y` (heap entry 1). -/
def accepted (statement : List UnifyCmd) (codes : List ProofCmd) : Bool :=
  (running tables fun _ => true).check ⟨[var 0, var 1], statement⟩ codes

/-! ### A theorem proved -/

/-- In a theory with the single axiom `⊢ p`: running the clauses accepts a stream that applies the axiom, so
`p` is provable by the rules of MM0's kernel. -/
theorem axiom_applied : ∃ dummies : List Nat, (MM0.signature ⟨MM0.Controls.controlTerms,
    MM0.Controls.controlDefinitions, MM0.Controls.controlTheorems,
    Statements.context [] ++ dummies.map Kernel.Binder.bound, []⟩).Provable (.term 0) :=
  running_sound (fun _ => true) MM0.Controls.controlDeclarations ⟨[], [.term 0]⟩
    [.termSave 0, .ref 0, .thm 0, .conv, .refl] (by decide +kernel) ⟨Statements.context [], [], .term 0⟩
    (by simp [Statements.theoremDecl, Statements.decodeExpr, Statements.decodeExprs, Statements.decodeHyps,
      Statements.initial, Statements.arityOf, Formats.MMB.Controls.tables])

/-! ### The clauses run on a stream -/

/-- What `Symm` does: it swaps the sides of a goal. -/
def swap : Pattern := .apply "ReadGoal" [.lambda (some "x") (.lambda (some "y")
  (.apply "PushGoal" [.bvar 0, .bvar 1]))]

/-- What `Refl` does: it compares the sides of a goal. -/
def compare : Pattern := .apply "ReadGoal" [.lambda (some "x") (.lambda (some "y")
  (.apply "Identical" [.bvar 1, .bvar 0]))]

/-- The question what the stream `Symm`, `Refl` does, -/
def swapped : Pattern :=
  .apply "run" [.apply "Next" [.apply "Symm" [], .apply "Next" [.apply "Refl" [], .apply "End" []]]]

/-- and the effects that are left when every question in it is answered. -/
def swappedEffects : Pattern := .apply "Then" [swap, .apply "Then" [compare, .apply "Skip" []]]

/-- The clauses take the one to the other, each question replaced by its answer, -/
theorem swapped_runs : Relation.ReflTransGen (Rewrites definition) swapped swappedEffects := by
  have clause (index : Nat) (within : index < definition.rewrites.length) {asked answered : Pattern}
      (pure : definition.rewrites[index].premises = [])
      (step : answered ∈ answersBelow 0 definition.rewrites[index] asked) : Rewrites definition asked answered :=
    .here (List.getElem_mem within) pure ⟨0, step⟩
  refine .head (b := .apply "Then" [.apply "prove" [.apply "Symm" []],
    .apply "run" [.apply "Next" [.apply "Refl" [], .apply "End" []]]])
    (clause 1 (by decide) rfl (by decide +kernel)) ?_
  refine .head (.argument "Then" [] _ (part' := swap) (clause 14 (by decide) rfl (by decide +kernel))) ?_
  refine .head (.argument "Then" [swap] [] (part' := .apply "Then" [.apply "prove" [.apply "Refl" []],
    .apply "run" [.apply "End" []]]) (clause 1 (by decide) rfl (by decide +kernel))) ?_
  refine .head (.argument "Then" [swap] [] (.argument "Then" [] _ (part' := compare)
    (clause 13 (by decide) rfl (by decide +kernel)))) ?_
  exact .single (.argument "Then" [swap] [] (.argument "Then" [compare] [] (part' := .apply "Skip" [])
    (clause 0 (by decide) rfl (by decide +kernel))))

/-- and so both have one value in the machine. -/
theorem swapped_value (tables : Tables) (mode : Mode) :
    value (host tables mode) swapped = value (host tables mode) swappedEffects :=
  value_of_run (host_satisfies tables mode) (by decide +kernel) (fun _ _ _ _ _ => rfl) swapped_runs

/-! ### Identity of references -/

/-- `y = y` is proved from the theorem `a = a`, and `Refl` turns it into the same expression, used again. -/
theorem same_accepted : accepted [.term 2, .ref 1, .ref 1]
    [.ref 1, .ref 1, .termSave 2, .ref 1, .ref 2, .thm 0, .conv, .refl] = true := by decide +kernel

/-- `Refl` refuses to turn it into another copy of the expression, -/
theorem copy_refused : accepted [.term 2, .ref 1, .ref 1]
    [.ref 1, .ref 1, .term 2, .ref 1, .ref 1, .ref 1, .term 2, .thm 0, .conv, .refl] = false := by decide +kernel

/-- which `Cong` proves equal, since its parts are the same. -/
theorem copy_by_congruence : accepted [.term 2, .ref 1, .ref 1]
    [.ref 1, .ref 1, .term 2, .ref 1, .ref 1, .ref 1, .term 2, .thm 0, .conv, .cong, .refl, .refl] =
      true := by decide +kernel

/-! ### Dependencies -/

/-- `v = v → ∀ x, v = v` from the theorem `p → ∀ x, p`. -/
def generalized (v : Nat) : Bool :=
  accepted [.term 0, .term 2, .ref v, .ref v, .term 1, .ref 0, .term 2, .ref v, .ref v]
    [.ref 0, .ref v, .ref v, .termSave 2, .ref 2, .ref 0, .ref 2, .term 1, .term 0, .thm 1]

/-- The theorem applies to `y = y`, -/
theorem independent_accepted : generalized 1 = true := by decide +kernel

/-- and not to `x = x`, which depends on `x`. -/
theorem dependent_refused : generalized 0 = false := by decide +kernel

/-! ### Scope -/

/-- `closed (y = y)` from the hypothesis `∀ v, y = y`, by unfolding the definition. -/
def folded (v : Nat) : Bool :=
  accepted [.term 3, .term 2, .ref 1, .ref 1, .hyp, .term 1, .ref v, .term 2, .ref 1, .ref 1]
    [.ref v, .ref 1, .ref 1, .termSave 2, .termSave 1, .hyp, .ref 2, .term 3, .ref 4, .conv, .ref 3, .unfold, .refl]

/-- The body `∀ x, p` of `closed p` matches `∀ x, y = y`, -/
theorem apart_accepted : folded 0 = true := by decide +kernel

/-- and not `∀ y, y = y`, which would capture the variable of `p`. -/
theorem captured_refused : folded 1 = false := by decide +kernel

/-! ### Freshness of dummies -/

/-- The statement that `closed (y = y)` follows from itself. -/
def closedAgain : List UnifyCmd := [.term 3, .term 2, .ref 1, .ref 1, .hyp, .term 3, .term 2, .ref 1, .ref 1]

/-- A proof that takes two copies of `closed (y = y)` for equal: it unfolds the first with a new dummy, and
the second with the given bound variable. -/
def unfoldedBoth (bound : ProofCmd) : List ProofCmd :=
  [.ref 1, .ref 1, .termSave 2, .termSave 3, .hyp, .ref 2, .term 3, .ref 4, .conv, .dummy 1, .ref 2, .term 1,
    .unfold, .symm, bound, .ref 2, .term 1, .unfold, .cong, .refl, .refl]

/-- With the first dummy again, both copies unfold to the same formula; -/
theorem dummy_again_accepted : accepted closedAgain (unfoldedBoth (.ref 5)) = true := by decide +kernel

/-- with a new dummy they do not, since it is a different variable. -/
theorem new_dummy_refused : accepted closedAgain (unfoldedBoth (.dummy 1)) = false := by decide +kernel

/-- A runtime with room for two bound variables refuses the first proof, where the dummy is a third. By
`running_sound` it is sound all the same. -/
theorem limit_refuses : (running tables fun machine => decide (machine.proof.nextBound ≤ 2)).check
    ⟨[var 0, var 1], closedAgain⟩ (unfoldedBoth (.ref 5)) = false := by decide +kernel

/-! ### Clauses without their conditions -/

/-- `Sorry` refuses in every state. -/
theorem hole_refused (tables : Tables) (mode : Mode) (machine : Machine) :
    ((Command.answered (host tables mode) .number .hole).perform machine) = none := by
  rw [command_answered]
  rfl

/-- A clause with another answer. -/
def answering (clause : RewriteRule) (answer : Pattern) : RewriteRule := { clause with right := answer }

/-- If the verified step refuses somewhere, and another answer goes on, the host does not satisfy the clause
with this answer. -/
theorem not_satisfied {mode : Mode} {clause : RewriteRule} {other : Pattern} (n : Nat) (machine : Machine)
    (refuses : ((question (host tables mode) clause fun _ _ => .number n).perform machine).isSome = false)
    (goes_on : ((answer (host tables mode) (answering clause other) fun _ _ => .number n).perform
      machine).isSome = true) :
    ¬ Satisfies (host tables mode) { definition with rewrites := [answering clause other] } := by
  intro satisfies
  have same := congrArg (fun value => (value.perform machine).isSome)
    (satisfies (answering clause other) List.mem_cons_self fun _ _ => .number n)
  exact absurd ((refuses.symm.trans same).trans goes_on) (by decide)

/-- A state of a proof with this store and stack. -/
def having (store : List Alloc) (stack : List Elem) : Machine := ⟨⟨store, stack, [], [], 0, 0⟩, none⟩

/-- `Refl` without the comparison of its two sides. -/
theorem refl_without_comparison : ¬ Satisfies (host tables .assertion) { definition with rewrites :=
    [answering Command.refl.clause (.apply "ReadGoal" [.lambda (some "x") (.lambda (some "y")
      (.apply "Skip" []))])] } :=
  not_satisfied 0 (having [] [.goal 0 1]) (by decide +kernel) (by decide +kernel)

/-- `Hyp` without the condition that the sort is provable: here the hypothesis would be a number. -/
theorem hyp_without_provability : ¬ Satisfies (host tables .assertion) { definition with rewrites :=
    [answering Command.hyp.clause (.apply "InTheorem" [.apply "ReadExpr" [.lambda (some "x")
      (.apply "Then" [.apply "Assume" [.bvar 0], .apply "KeepProof" [.bvar 0]])]])] } :=
  not_satisfied 0 (having [⟨.var 0, num⟩] [.expr 0]) (by decide +kernel) (by decide +kernel)

/-- `Thm` without its restriction to proofs of theorems: here it would be used in a definition. -/
theorem thm_without_restriction : ¬ Satisfies (host tables .definition) { definition with rewrites :=
    [answering (Command.thm 0).clause (.apply "Instantiate" [.fvar "t",
      .apply "match" [.apply "Statement" [.fvar "t"]], .lambda (some "x") (.apply "PushProof" [.bvar 0])])] } :=
  not_satisfied 0 (having [⟨.var 0, num⟩, ⟨.app 2 [0, 0], prop⟩] [.expr 1, .expr 0])
    (by decide +kernel) (by decide +kernel)

/-- `UDummy` without `Apart`: here the variable is one on which the argument of the definition depends. -/
theorem dummy_without_apartness : ¬ Satisfies (host tables .definition) { definition with rewrites :=
    [answering (Part.dummy 0).clause (.apply "InDefinition" [.apply "ReadTarget" [.lambda (some "x")
      (.apply "Then" [.apply "BoundSort" [.fvar "s", .bvar 0], .apply "BindDummy" [.bvar 0]])]])] } :=
  not_satisfied 1 ⟨⟨[⟨.var 0, var 0⟩, ⟨.app 2 [0, 0], ⟨0, false, {0}⟩⟩], [], [], [], 1, 1⟩,
    some ⟨.definition, [0], [(1, false)]⟩⟩ (by decide +kernel) (by decide +kernel)

end Controls

end MM0Proofs

end Mettapedia.Logic.TierZero.Certification.Systems
