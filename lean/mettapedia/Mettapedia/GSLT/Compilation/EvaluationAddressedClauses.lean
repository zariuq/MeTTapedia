module

public import Mettapedia.GSLT.Compilation.EvaluationPremiseMachine
public import Mettapedia.GSLT.Control.RecursiveEvaluationSearch
public import Mettapedia.GSLT.Compilation.EvaluationCapturePaths
public import Mettapedia.GSLT.Compilation.EvaluationReadReplacement
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedSession
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationRead
public import Mettapedia.OSLF.MeTTaIL.GeneralFirstOrderProfile
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication

/-! # Evaluation with a placement selected at each authored rule

A literal take has no retained reads. A scoped capture has a separate read
strictly inside its take. Both update the same occurrence store at the focus
chosen by the guest declaration. A constructor rule with metavariables uses
the ordinary matcher and installs its instantiated replacement at that focus.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedElaboration.SchemaElaboration
open ScopedEncoding (fillContext)
open EvaluationScopedSchemaTerms (toFamily toListSchema headsWith)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Control.AuthoredEvaluation (Machine deriveModule DerivationError)
open EvaluationAuthoredScopedRule
open Substitution (freeVars)

/-- Each receipt names the written address and any additional retained reads.
Equal results at distinct declaration ordinals remain separate receipts. -/
structure Hit (O : Type) where
  ordinal : Nat
  taken : Address O
  reads : List (Address O)
  answer : Pattern
  state : State ClosedValues.T O
  derivation : Option ReferenceStep.Witness := none

variable {l : LanguageDef.Source} {j : Fin l.rewrites.length} {ty : TypeExpr}

def captureConvention (r : RewriteRule) : Bool :=
  ReferenceStep.leftByCapture r && ReferenceStep.readsByCapture r

def ordinary (r : RewriteRule) : Bool :=
  GeneralFirstOrderProjection.checkFirstOrder r.left &&
  GeneralFirstOrderProjection.checkFirstOrder r.right && captureConvention r &&
  (freeVars r.right).all (fun n => (freeVars r.left).contains n)

mutual
/-- Each constructor argument has a fixed position in the subject. Binder
wrappers keep their scope, while an unordered collection requires its own matcher footprint. -/
def positionalInput : Pattern → Bool
  | .fvar _ | .bvar _ => true
  | .apply _ xs => positionalArgs xs
  | .lambda _ body | .multiLambda _ _ body => positionalInput body
  | .subst .. | .collection .. => false
def positionalArgs : List Pattern → Bool
  | [] => true
  | x :: xs => positionalInput x && positionalArgs xs
end

def inputPorts (a : AuthoredSchema l j .left ty) : List Path :=
  EvaluationCapturePaths.ports a.compiled.term

def captures (r : RewriteRule) (ports : List Path) : Bool :=
  captureConvention r && positionalInput r.left && !ports.isEmpty && ports.all (fun p => !p.isEmpty) &&
    (freeVars r.right).all (fun n => (freeVars r.left).contains n)

inductive Route where | literal | scoped | firstOrder | captureSubstitution | stepPremises deriving DecidableEq, BEq, Repr

inductive Plan (l : LanguageDef.Source) (j : Fin l.rewrites.length) (ty : TypeExpr) where
  | literal (lhs rhs : Term (signatureOf l) [] ty)
  | scoped (code : EvaluationAuthoredScopedRule.Program l j ty)
  | firstOrder (input : AuthoredSchema l j .left ty) (output : AuthoredOutputSchema l j .right ty)
  | captureSubstitution (input : AuthoredSchema l j .left ty) (output : AuthoredOutputSchema l j .right ty)
      (ports : List Path)
  | stepPremises (calls : List EvaluationPremiseMachine.Request) (guest : EvaluationPremiseMachine.Table)

def Plan.route : Plan l j ty → Route
  | .literal .. => .literal | .scoped .. => .scoped | .firstOrder .. => .firstOrder
  | .captureSubstitution .. => .captureSubstitution
  | .stepPremises .. => .stepPremises

def Plan.capturePorts : Plan l j ty → List Path
  | .captureSubstitution _ _ ps => ps
  | _ => []

def Plan.symbols : Plan l j ty → List Nat
  | .stepPremises .. => []
  | .literal a b => WorldObjects.symbols a ++ WorldObjects.symbols b
  | .scoped c => (EvaluationAuthoredScopedRule.Row.mk j ty c).symbols
  | .firstOrder a b | .captureSubstitution a b _ => EvaluationScopedSchemaTerms.symbols (toFamily a.compiled.term) ++
      EvaluationScopedSchemaTerms.symbols (toFamily (EvaluationAuthoredScopedRule.outputTerm a b))

def literalSides? (l : LanguageDef.Source) (r : RewriteRule) (ty : TypeExpr) := do
  guard (ordinary r && (freeVars r.left).isEmpty)
  let a ← WorldObjects.object? l ty r.left
  let b ← WorldObjects.object? l ty r.right
  return (a,b)

def prepare (l : LanguageDef.Source) (j : Fin l.rewrites.length) (ty : TypeExpr) : Except EvaluationAuthoredScopedRule.Refusal (Plan l j ty) :=
  let r := l.rewrites.get j
  if r.premises = [] then
    match literalSides? l r ty with
    | some (a,b) => .ok (.literal a b)
    | none =>
      match elaborateAuthoredSchema? l j .left ty, elaborateAuthoredOutput? l j .right ty with
      | none,_ => .error .inputSchema
      | _,none => .error .outputSchema
      | some a,some b => match EvaluationAuthoredScopedRule.fromSides a b with
        | .ok code => .ok (.scoped code)
        | .error why =>
          if ordinary r then .ok (.firstOrder a b) else
            let ports := inputPorts a
            if captures r ports then .ok (.captureSubstitution a b ports) else .error why
  else match EvaluationPremiseMachine.requests? r with
    | some qs => .ok (.stepPremises qs (EvaluationPremiseMachine.table l))
    | none => .error .premises

structure Row (l : LanguageDef.Source) where
  ordinal : Fin l.rewrites.length
  sort : TypeExpr
  plan : Plan l ordinal sort

def buildRow (l : LanguageDef.Source) (j : Fin l.rewrites.length) (t : TypeExpr) : Except BuildError (Row l) :=
  ((prepare l j t).mapError (.row j t)).map fun plan => ⟨j,t,plan⟩

def atSorts (l : LanguageDef.Source) := scanSorts l (buildRow l)
def buildRows (l : LanguageDef.Source) := scanRows l (atSorts l)

structure Compiled where
  machine : Control.AuthoredEvaluation.RecursiveSearch.Search
  rows : List (Row (EvaluationAuthoredScopedRule.effective machine.language))
  sourceRows : buildRows (EvaluationAuthoredScopedRule.effective machine.language) = .ok rows

abbrev compileSearch (m : Control.AuthoredEvaluation.RecursiveSearch.Search) :
    Except EvaluationAuthoredScopedRule.BuildError Compiled :=
  match h : buildRows (EvaluationAuthoredScopedRule.effective m.language) with
  | .error why => .error why
  | .ok rows => .ok ⟨m,rows,h⟩

def compile (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Module) (strategy : String)
    (policy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) : Except EvaluationAuthoredScopedRule.BuildError Compiled := do
  let m ← (Control.AuthoredEvaluation.RecursiveSearch.readModule lib src strategy policy).mapError .source
  compileSearch m

variable {O : Type} [DecidableEq O]
local instance clauseTreeEq : DecidableEq Tree := Interchange.Ground.structuralEq

/-- Stage one addressed take/make, retaining its match equation in the store's knowledge. -/
abbrev issueLiteral? (store : Store O) (k : EquationStore Tree) (can : Write O → Bool)
    (dst : Address O) (old made : Tree) := EvaluationReadReplacement.issue? store k can dst old made []

theorem literal_commit {store : Store O} {k : EquationStore Tree} {can : Write O → Bool}
    {dst : Address O} {old made : Tree} {next : State ClosedValues.T O} :
    issueLiteral? store k can dst old made = some next ↔ dst.1 ∈ store.live ∧
      part? (store.label dst.1) dst.2 = some old ∧ consistent? k = true ∧ can (.put dst made) = true ∧
      ∃ updated, Edit (store.label dst.1) dst.2 made updated ∧
        next = Interchange.state () (k ++ [(old,old)]) {store with label := Function.update store.label dst.1 updated} := by
  simp [EvaluationReadReplacement.commit_iff,EvaluationReadReplacement.ValidReads,
    EvaluationReadReplacement.observations,issueLiteral?]

theorem literal_fires {store : Store O} {k : EquationStore Tree} {can : Write O → Bool}
    {dst : Address O} {old made : Tree} {next : State ClosedValues.T O}
    (issued : issueLiteral? store k can dst old made = some next) :
    Fires (E := CollectionPublication.E) (.parts RulePositions.anywhere {clauses := {CollectionPublication.clause old made}})
      ground (Interchange.state () k store) next can := by
  obtain ⟨live,read,valid,grant,out,edit,rfl⟩ := literal_commit.mp issued
  exact CollectionPublication.putLiteral store k can RulePositions.anywhere _ old made (by rfl)
    dst out ((consistent_iff k).mp valid) live (by simpa [RulePositions.anywhere_exact] using read) edit grant

abbrev ObjectFamily (l : LanguageDef.Source) := EvaluationScopedSchemaTerms.Family (signatureOf l) ([] : WorldObjects.Metas l)

/-- The selected object has no metavariables, so its readback is total. -/
def readObject {Γ : List TypeExpr} {s : TypeExpr} (v : Term (ObjectFamily l) Γ s) : Pattern :=
  erase (Mettapedia.OSLF.Binding.instantiate (M := []) (fun i => i.elim0) (toListSchema v))

theorem readObject_embed {Γ : List TypeExpr} {s : TypeExpr} (v : Term (signatureOf l) Γ s) :
    readObject (toFamily (embed v)) = erase v := by
  simp [readObject,EvaluationScopedSchemaTerms.list_roundtrip,instantiate_embed]

/-- Resolve intrinsic capture sites inside the actual selected object. Each
receipt carries both the physical address and the value the firing must read there. -/
def captureReads (table : List Nat) (o : O) (root : Path) {sort : TypeExpr}
    (red : Term (ObjectFamily l) [] sort) (ports : List Path) : Option (List (EvaluationReadReplacement.Read O)) :=
  ports.mapM fun path => do
    let at_ ← PartTransfer.locate red path
    let hc := headsWith l [] table
    return ((o,root ++ EvaluationScopedRootRule.physicalPath hc at_.context),coded hc at_.value)

/-- Local replacements have one take at the focus. Recheck the cached object
against the live label and recover the typed enclosing term after the edit. -/
def publishTargets (ordinal : Nat) (sort : TypeExpr) (targets : Pattern → List (Term (signatureOf l) [] sort))
    (table : List Nat) {outer : TypeExpr} (obj : Term (signatureOf l) [] outer)
    (path : Path) (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) (ports : List Path := []) : List (Hit O) := Id.run do
  let hc := headsWith l [] table
  let s : Term (ObjectFamily l) [] outer := toFamily (embed obj)
  if store.label o ≠ WorldObjects.tree table obj then return []
  let some (ctx,red) := PartTransfer.atAs? s path ([],sort) | return []
  if readObject red ≠ focus then return []
  let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
  let some reads := captureReads table o addr.2 red ports | return []
  return (targets focus).filterMap fun t => do
    let made : Term (ObjectFamily l) [] sort := toFamily (embed t)
    let next ← EvaluationReadReplacement.issue? store k can addr (coded hc red) (coded hc made) reads
    return ⟨ordinal,addr,reads.map Prod.fst,readObject (fillContext ctx made),next,none⟩

def literalTargets {sort : TypeExpr} (a b : Term (signatureOf l) [] sort) (f : Pattern) :=
  if erase a = f then [b] else []

def constructorTargets (l : LanguageDef.Source) (sort : TypeExpr) (r : RewriteRule) (focus : Pattern) :=
  (EvaluationStoredEquation.instances r.left r.right focus).filterMap fun candidate => WorldObjects.object? l sort candidate.2

/-- Instantiate every output use with the same matched bindings. Substitution
beneath or out of a binder uses the capture depth of that name in this rule. -/
def captureTargets (l : LanguageDef.Source) (sort : TypeExpr) (r : RewriteRule) (focus : Pattern) :=
  (Match.matchPattern r.left focus).filterMap fun bindings =>
    WorldObjects.object? l sort (Match.applyBindingsScoped (ReferenceStep.captureSites r) bindings 0 r.right)

def Row.atObject (row : Row l) (table : List Nat) {outer : TypeExpr} (obj : Term (signatureOf l) [] outer)
    (path : Path) (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) : List (Hit O) :=
  match row.plan with
  | .scoped c =>
    ((EvaluationAuthoredScopedRule.Row.mk row.ordinal row.sort c).atObject table obj path focus store o k can).toList.map fun h =>
      ⟨h.ordinal,(o,h.event.writePort),[(o,h.event.readPort)],h.event.answer,h.event.state,none⟩
  | .literal a b =>
    publishTargets row.ordinal row.sort (literalTargets a b)
      table obj path focus store o k can
  | .firstOrder .. =>
    let r := l.rewrites.get row.ordinal
    publishTargets row.ordinal row.sort (constructorTargets l row.sort r) table obj path focus store o k can
  | .captureSubstitution _ _ ports =>
    let r := l.rewrites.get row.ordinal
    publishTargets row.ordinal row.sort (captureTargets l row.sort r) table obj path focus store o k can ports

  | .stepPremises qs guest =>
    let clause : EvaluationPremiseMachine.Clause := ⟨l.rewrites.get row.ordinal,qs⟩
    (clause.fire row.ordinal (EvaluationPremiseMachine.run guest) focus).flatMap fun (witness,candidate) =>
      (publishTargets row.ordinal row.sort (fun _ => (WorldObjects.object? l row.sort candidate).toList)
        table obj path focus store o k can).map fun hit => {hit with derivation := some witness}

structure Session (p : Compiled) where
  table : List Nat
  objects : EvaluationAuthoredScopedRule.Inputs
  store : Store Nat
  knowledge : EquationStore Tree

def Compiled.load? (p : Compiled) (inputs : EvaluationAuthoredScopedRule.Inputs) : Option (Session p) := do
  let l := effective p.machine.language
  let symbols := p.rows.flatMap fun r => r.plan.symbols
  let dictionary := if p.rows.any (fun r => r.plan.route == .stepPremises) then
    symbols ++ EvaluationScopedSchemaTerms.simpleSymbols l else symbols
  let (table,store) ← WorldObjects.loadStore? l dictionary inputs
  return ⟨table,inputs,store,[]⟩

def Session.offers {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) : List (Hit Nat) := Id.run do
  let some (sort,s) := w.objects[o]? | return []
  let .redex path focus := EvaluationAuthoredScopedRule.selectSpec p.machine.spec s | return []
  let some t := WorldObjects.object? (EvaluationAuthoredScopedRule.effective p.machine.language) sort s | return []
  return p.rows.flatMap fun r => r.atObject w.table t path focus w.store o w.knowledge can

def Session.advance {p : Compiled} (w : Session p) (o : Nat) (can : Write Nat → Bool) : List (Hit Nat × Session p) :=
  match w.objects[o]? with
  | none => []
  | some (sort,_) => (w.offers o can).map fun h =>
    (h,⟨w.table,w.objects.set o (sort,h.answer),⟨h.state.present,h.state.label⟩,h.state.knowledge⟩)

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
