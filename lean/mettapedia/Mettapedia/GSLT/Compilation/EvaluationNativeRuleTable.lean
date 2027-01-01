module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralValueRuns
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfTree

/-! # Reading the operational rule table exported by the native CEK generator

The table carries the language name, its equations and every rewrite in order.
The reader accepts equation-free, premise-free rows with implicit binding.
It checks that the reconstructed wire form equals the input. The surrounding
grammar is supplied by the authored module. The transition certificate only
inspects the target rule inventory.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LanguageDef.ModuleSource.LbnfDecode (items)
open LanguageDef.WellSorted (HasType FreeTypeContext)
open EvaluationMachineLowering
abbrev Read := Except String

def str (s : String) : Atom := .grounded (.string s)
def list (xs : List Atom) : Atom := xs.foldr (fun a tail => .expression [.symbol "LCons",a,tail]) (.symbol "LNil")
def scalar : Atom → Read String
  | .grounded (.string s) => .ok s
  | _ => .error "expected a quoted name"

def ty : Atom → Read TypeExpr
  | .expression [.symbol "tbase",n] => return .base (← scalar n)
  | .expression [.symbol "tarrow",a,b] => return .arrow (← ty a) (← ty b)
  | _ => .error "unrecognized native parameter type"

def tyWire : TypeExpr → Option Atom
  | .base n => some (.expression [.symbol "tbase",str n])
  | .arrow a b => return .expression [.symbol "tarrow",← tyWire a,← tyWire b]
  | _ => none

mutual
  def pattern : Atom → Read Pattern
    | .expression [.symbol "fvar",n] => return .fvar (← scalar n)
    | .expression [.symbol "bvar",.grounded (.int (.ofNat i))] => return .bvar i
    | .expression [.symbol "apply",n,args] => return .apply (← scalar n) (← patterns args)
    | .expression [.symbol "lambda",.symbol "none",body] => return .lambda none (← pattern body)
    | .expression [.symbol "lambda",.expression [.symbol "some",n],body] => return .lambda (some (← scalar n)) (← pattern body)
    | .expression [.symbol "subst",body,arg] => return .subst (← pattern body) (← pattern arg)
    | _ => .error "unrecognized native pattern"
  def patterns : Atom → Read (List Pattern)
    | .symbol "LNil" => .ok []
    | .expression [.symbol "LCons",x,rest] => return (← pattern x) :: (← patterns rest)
    | _ => .error "expected a list of native operands"
end

mutual
  def patternWire : Pattern → Option Atom
    | .fvar x => some (.expression [.symbol "fvar",str x])
    | .bvar i => some (.expression [.symbol "bvar",.grounded (.int i)])
    | .apply c args => return .expression [.symbol "apply",str c,← patternsWire args]
    | .lambda name body =>
      let binder := name.elim (.symbol "none" : Atom) (fun n => .expression [.symbol "some",str n])
      return .expression [.symbol "lambda",binder,← patternWire body]
    | .subst body arg => return .expression [.symbol "subst",← patternWire body,← patternWire arg]
    | _ => none
  def patternsWire : List Pattern → Option Atom
    | [] => some (.symbol "LNil")
    | x :: rest => return .expression [.symbol "LCons",← patternWire x,← patternsWire rest]
end

def localType : Atom → Read (String × TypeExpr)
  | .expression [n,t] => return (← scalar n,← ty t)
  | _ => .error "expected a named local type"

def row : Atom → Read RewriteRule
  | .expression [.symbol "rewrite",n,ctx,.symbol "LNil",lhs,rhs,.symbol "none"] => do
    return {
      name := ← scalar n
      typeContext := ← (← items ctx).mapM localType
      premises := []
      left := ← pattern lhs
      right := ← pattern rhs }
  | .expression (.symbol "rewrite" :: n :: _) => do throw s!"unsupported premises, binding or shape in native rule {← scalar n}"
  | _ => .error "expected a native rewrite"

def rowWire (r : RewriteRule) : Option Atom := do
  guard (r.premises.isEmpty && r.bindings.isNone)
  let ctx ← r.typeContext.mapM fun (x,t) => do return Atom.expression [str x,← tyWire t]
  return .expression [.symbol "rewrite",str r.name,list ctx,.symbol "LNil",← patternWire r.left,← patternWire r.right,.symbol "none"]

structure Table where
  name : String
  rows : List RewriteRule

def Table.wire (t : Table) : Option Atom := do
  return .expression [.symbol "cek-table",str t.name,.symbol "LNil",list (← t.rows.mapM rowWire)]

def parse : Atom → Read Table
  | .expression [.symbol "cek-table",n,.symbol "LNil",rs] => return ⟨← scalar n,← (← items rs).mapM row⟩
  | _ => .error "expected an equation-free native CEK table"

def read (a : Atom) : Read Table := do
  let t ← parse a
  unless t.wire = some a do throw "native rule table does not round-trip"
  return t

theorem read_faithful {a : Atom} {t : Table} (ok : read a = .ok t) : t.wire = some a := by
  cases h : parse a with
  | error why => simp [read,h,bind,Except.bind] at ok
  | ok r =>
    by_cases valid : r.wire = some a
    · obtain rfl : r = t := by simpa [read,h,valid,bind,Except.bind,pure,Except.pure] using ok
      exact valid
    · simp [read,h,valid,bind,Except.bind,throw] at ok

def readText (text : String) : Read Table := do
  let [a] ← Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics.readSource text
    | throw "expected a single native CEK table"
  read a

def layout : Layout := {stem := "Cek"}

def checks (p : Program) (t : Table) (sort : String) :=
  Physical.check p layout {p.language with rewrites := t.rows} sort

/-- All language metadata outside the rule table is immaterial to this
qualification. A checked live snapshot applies to any reference language
whose operational rule inventory is that exact ordered list. -/
theorem qualified {p : Program} {t : Table} {l : LanguageDef.Source} {sort : String}
    (same : l.rewrites = t.rows) (ok : checks p t sort = true) : Physical.check p layout l sort = true := by
  let base := {p.language with rewrites := t.rows}
  have eq : l.rewrites = base.rewrites := same
  have selected (shape : Administration.ControlShape) : shape.select? l = shape.select? base := by
    simp [Administration.ControlShape.select?,eq]
  have transfer {arity avoid} (a b : Administration.OperandView arity avoid) :
      Administration.transfer l a b = Administration.transfer base a b := by simp [Administration.transfer,selected]
  have stages (g : GrammarRule) (start : Nat) (ps : List (Physical.Port g)) :
      Physical.resumes layout l g start ps = Physical.resumes layout base g start ps := by
    induction ps generalizing start with
    | nil => rfl
    | cons h t ih => simp only [Physical.resumes,transfer,ih]
  have rowEq (g : GrammarRule) : Physical.checkRow layout l p.code g = Physical.checkRow layout base p.code g := by
    simp only [Physical.checkRow,Physical.shallow,Physical.wholeMove,Physical.entry,Physical.exitRow,transfer,stages,Administration.binderMoves,selected]
  simpa only [checks,Physical.check,funext rowEq,Administration.publishes,selected,RootExecution.finishedChecked,eq] using ok

def accept (p : Program) (t : Table) (expected sort : String) : Read Nat :=
  if t.name ≠ expected then .error s!"table for {t.name}, expected {expected}"
  else if checks p t sort then .ok t.rows.length
  else
    let target := {p.language with rewrites := t.rows}
    match p.language.terms.find? (fun g => !Physical.checkRow layout target p.code g) with
    | some g => .error s!"unqualified control rows for {g.label}"
    | none => .error s!"unqualified halt or publication for {sort}"

private theorem accept_iff (p : Program) (t : Table) (name sort : String) (count : Nat) :
    accept p t name sort = .ok count ↔ t.name = name ∧ checks p t sort = true ∧ count = t.rows.length := by
  by_cases same : t.name = name
  · cases h : checks p t sort <;> simp [accept,same,h,eq_comm]; split <;> simp
  · simp [accept,same]

/-- Qualify the actual dump for a locally selected strategy. All accepted
rows round-trip in order. A failure identifies the theory, constructor or
publication boundary responsible. -/
def verify (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (key sort text : String)
    (theoryName : Option String := none) : Read Nat := do
  let p ← compileLocal lib d key theoryName
  let t ← readText text
  let some src := d.atTheory theoryName | throw "no selected theory"
  accept p t ((src.entry.map (String.intercalate "." ·.1)).getD "") sort

theorem verify_iff (lib : ModuleProgram.Library) (d : LanguageDef.ModuleSource.Document) (key sort text : String)
    (which : Option String) (count : Nat) :
    verify lib d key sort text which = .ok count ↔ ∃ p t src, compileLocal lib d key which = .ok p ∧
      readText text = .ok t ∧ d.atTheory which = some src ∧ t.name = (src.entry.map (String.intercalate "." ·.1)).getD "" ∧
      checks p t sort = true ∧ count = t.rows.length := by
  cases build : compileLocal lib d key which with
  | error why => simp [verify,build,bind,Except.bind]
  | ok p =>
    cases readRows : readText text with
    | error why => simp [verify,build,readRows,bind,Except.bind]
    | ok t =>
      cases selected : d.atTheory which <;> simp [verify,build,readRows,selected,bind,Except.bind,throw,accept_iff]

theorem native_value {p : Program} {t : Table} {l : LanguageDef.Source} {sort : String} {term : Pattern}
    (same : l.rewrites = t.rows) (ok : checks p t sort = true) (env : Engine.RelationEnv)
    (val : Control.StructuralValues.Value (V := Control.TermView.ofPattern) p.code.fields term)
    {free : FreeTypeContext} {bound} (typed : HasType p.language free bound term (.base sort))
    (canonical : term.hasCanonicalBinderMetadata = true) :
    Physical.Forced (Step env l) (load layout sort term) (Physical.returnCost p.code term + 1) (value layout sort term) :=
  Physical.loaded_value env (qualified same ok) val typed canonical

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.NativeTable
