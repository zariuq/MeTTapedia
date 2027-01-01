module

public import Mettapedia.GSLT.Compilation.EvaluationScopedObjectStore
public import Mettapedia.GSLT.Compilation.PositionedEvaluation
public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck

/-! # A strategy-directed machine of source-derived addressed clauses

A module scan preserves all rule ordinals and each possible root sort.
Every row is checked before execution. The guest strategy chooses the
redex; the physical observer keeps its exact address and occurrence.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
open Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open Control.AuthoredEvaluation (Machine deriveModule DerivationError)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication
open ScopedHeapTransfer (coded)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

structure Row (l : LanguageDef.Source) where
  ordinal : Fin l.rewrites.length
  sort : TypeExpr
  code : Program l ordinal sort

inductive BuildError where
  | source (why : DerivationError)
  | missingSort (ordinal : Nat)
  | row (ordinal : Nat) (sort : TypeExpr) (why : Refusal)
  deriving Repr

def buildRow (l : LanguageDef.Source) (j : Fin l.rewrites.length) (t : TypeExpr) : Except BuildError (Row l) :=
  ((prepare l j t).mapError (.row j t)).map fun code => ⟨j,t,code⟩

/-- Scan source ordinals and every root sort in authored order. The per-row
classifier determines the representation carried by a successful table. -/
abbrev scanSorts {R : Type} (l : LanguageDef.Source) (classify : Fin l.rewrites.length → TypeExpr → Except BuildError R)
    (j : Fin l.rewrites.length) : Except BuildError (List R) :=
  let sorts := Uniform.WellFormedCheck.ruleSorts l (l.rewrites.get j)
  if sorts = [] then .error (.missingSort j) else sorts.mapM (classify j)

abbrev scanRows {R : Type} (l : LanguageDef.Source) (atRow : Fin l.rewrites.length → Except BuildError (List R)) :=
  ((List.finRange l.rewrites.length).mapM atRow).map List.flatten

def atSorts (l : LanguageDef.Source) := scanSorts l (buildRow l)
def buildRows (l : LanguageDef.Source) := scanRows l (atSorts l)

structure Compiled where
  machine : Machine
  rows : List (Row (effective machine.language))
  sourceRows : buildRows (effective machine.language) = .ok rows

/-- The caller supplies module text (parsed by the ordinary reader) and a
strategy, without preselecting a rule, focus, sort table or binding frame. -/
def compile (lib : ModuleProgram.Library) (src : LanguageDef.ModuleSource.Module) (strategy : String)
    (policy : LanguageDef.ModuleSource.ApplicationPolicy := .nominal) : Except BuildError Compiled := do
  let m ← (deriveModule lib src strategy policy).mapError .source
  match built : buildRows (effective m.language) with
  | .error why => throw why
  | .ok rows => return ⟨m,rows,built⟩

inductive Selection where
  | value
  | blocked
  | redex (path : Path) (focus : Pattern)
  deriving BEq, Repr

def selectSpec (spec : Control.AuthoredEvaluation.Spec) (s : Pattern) : Selection :=
  match spec.declaration.decompose () s with
  | .value _ => .value
  | .blocked .. => .blocked
  | .redex ctx r => .redex (PositionedEvaluation.shell spec.declaration ctx).path r.1

def select (m : Machine) := selectSpec m.spec

def Row.symbols {l : LanguageDef.Source} (r : Row l) :=
  EvaluationScopedSchemaTerms.symbols r.code.generated.rule.left ++
    EvaluationScopedSchemaTerms.symbols (EvaluationScopedSchemaTerms.toFamily (outputTerm r.code.input r.code.output))

structure Occurrence (O : Type) where
  ordinal : Nat
  sort : TypeExpr
  event : Event O

variable {O : Type} [DecidableEq O]

def Row.atObject {l : LanguageDef.Source} (r : Row l) (table : List Nat) {outer : TypeExpr}
    (obj : Mettapedia.OSLF.Binding.Term (signatureOf l) [] outer)
    (p : Path) (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) : Option (Occurrence O) := do
  let e ← r.code.fireAt? table (EvaluationScopedSchemaTerms.toFamily (Mettapedia.OSLF.Binding.embed obj)) p focus store o k can
  return ⟨r.ordinal.val,r.sort,e⟩

def Row.tryAt {l : LanguageDef.Source} (r : Row l) (table : List Nat) (outer : TypeExpr) (s : Pattern)
    (p : Path) (focus : Pattern) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) : Option (Occurrence O) :=
  (WorldObjects.object? l outer s).bind fun obj => r.atObject table obj p focus store o k can

def Compiled.events (machine : Compiled) (table : List Nat) (outer : TypeExpr) (s : Pattern) (store : Store O)
    (o : O) (k : EquationStore Tree) (can : Write O → Bool) : List (Occurrence O) :=
  match select machine.machine s with
  | .value | .blocked => []
  | .redex path focus =>
    match WorldObjects.object? (effective machine.machine.language) outer s with
    | none => []
    | some obj => machine.rows.filterMap fun row => row.atObject table obj path focus store o k can

/-- Reifying the selected object once gives exactly the ordered word from
checking it independently at every eligible declaration. -/
theorem Compiled.event_rows (machine : Compiled) (table : List Nat) (outer : TypeExpr) (s : Pattern) (store : Store O)
    (o : O) (k : EquationStore Tree) (can : Write O → Bool) :
    machine.events table outer s store o k can = match select machine.machine s with
      | .value | .blocked => []
      | .redex path focus => machine.rows.filterMap fun row => row.tryAt table outer s path focus store o k can := by
  cases h : select machine.machine s with
  | value | blocked => simp [Compiled.events,h]
  | redex path focus =>
    cases obj : WorldObjects.object? (effective machine.machine.language) outer s <;>
      simp [Compiled.events,h,Row.tryAt,obj]

end Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
