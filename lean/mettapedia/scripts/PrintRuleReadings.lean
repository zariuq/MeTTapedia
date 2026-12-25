import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualInputs
import Mettapedia.Tools.Formats.GSLT.SourceFiles
import Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
import Mettapedia.GSLT.Compilation.Correctness.Families.Declarations

/-! Print how the rules of authored modules are read: for every theory without
parameters each reading of each rule, with the sorts of its parameters, its
conclusion and its premises. In a conclusion a parameter is written `#n`, the
last one first. A premise names the parameters, applied to the binders that
they can use, and `s0` is the outermost binder around a premise.

CETTA_ROOT is a CeTTa checkout, whose parser and grammar are used. RULE_FILES
lists the files, separated by spaces. A relative path starts at CETTA_ROOT. -/

set_option autoImplicit false

namespace PrintRuleReadings

open Mettapedia.Tools.Formats.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
open Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)

/-- A term of the core. -/
partial def core {n : Nat} : Term n → String
  | .var i => s!"#{i.val}"
  | .head _ => "Type"
  | .const c => toString c
  | .app f x => s!"({core f} {core x})"
  | .pi A B => s!"(Pi {core A}. {core B})"
  | .lam t => s!"(fun. {core t})"
  | _ => "?"

def sorts : {n : Nat} → Context n → List String
  | _, .nil => []
  | _, .snoc Γ s => sorts Γ ++ [core s]

/-- A term of a premise below the binders `names`, nearest first. -/
partial def written (names : List String) : Pattern → String
  | .fvar x => "$" ++ x
  | .bvar i => names.getD i s!"^{i}"
  | .apply f [] => f
  | .apply f xs =>
    let head := if f == Pattern.evalHead then "@" else f
    s!"({" ".intercalate (head :: xs.map (written names))})"
  | .lambda x b =>
    let v := x.getD "_" ++ toString names.length
    s!"(\\{v}. {written (v :: names) b})"
  | .multiLambda n xs b =>
    let vs := (if xs.length = n then xs else List.replicate n "_").map (· ++ toString names.length)
    s!"(\\{" ".intercalate vs}. {written (vs.reverse ++ names) b})"
  | .subst b x => s!"[{written names x}/]{written ("_" :: names) b}"
  | .collection _ xs r =>
    "{" ++ ", ".intercalate (xs.map (written names) ++ (r.map ("..." ++ ·)).toList) ++ "}"

partial def premise : ParametricDecode.Hypothesis TypeExpr → String
  | .call c => s!"{c.head}({", ".intercalate (c.args.map (written []))})"
  | .absent x t => s!"{x} # {written [] t}"
  | .each xs x p => s!"each {xs} {x}. {premise p}"
  | .fresh x _ ps => s!"new {x}. [{"; ".intercalate (ps.map premise)}]"
  | .assuming c ps =>
    s!"assume {c.head}({", ".intercalate (c.args.map (written []))}) [{"; ".intercalate (ps.map premise)}]"
  | .proving _ bs _ a b =>
    let vs := (List.range bs.length).map fun i => s!"s{i}"
    s!"{if bs.isEmpty then "" else s!"in {vs}: "}{written vs a} ~> {written vs b}"

def rules (P : Program) : IO Unit := do
  for i in List.finRange P.root.source.sites.length do
    let r := P.root.atIndex i
    let line := match r.conclusion with
      | .step l r => s!"{core l.value} : {core l.type}  ~>  {core r.value} : {core r.type}"
      | .equation t x y => s!"{core x}  =  {core y} : {core t}"
      | .path l r => s!"{core l.value}  ~>*  {core r.value}"
      | .judgment c => s!"judgment {c.index.val}"
      | .apart .. => "apart"
      | .absent .. => "absent"
    IO.println s!"    {(P.root.original i).statement.name}: parameters {sorts r.telescope} |- {line}"
    if let .movement m := (P.root.source.sites.get i).statement then
      if let some m := m.ordinary? then
        unless m.premises.isEmpty do
          IO.println s!"        with {m.context.map Prod.fst} when {" and ".intercalate (m.premises.map premise)}"

def main : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw <| IO.userError "set CETTA_ROOT to a CeTTa checkout"
  let some files ← IO.getEnv "RULE_FILES" | throw <| IO.userError "set RULE_FILES to the modules"
  let some reader := ContextualLexer.reader | throw <| IO.userError "missing module grammar"
  let root : System.FilePath := root
  for name in files.splitOn " " |>.filter (· != "") do
    IO.println s!"{(System.FilePath.mk name).fileName.getD name}:"
    try
      let (input,raw) ← SourceFiles.sourceFiles root (root / name)
      let (p,docs) ← IO.ofExcept (ContextualInputs.Guided.check reader input raw)
      let own : FamilyReading.Document := {input := input, parse := p}
      let lookup := fun path => if path == name then some own else none
      for (theory,parameters) in ← IO.ofExcept (ContextualInputs.selectors docs.main) do
        if parameters == 0 then
          match submit reader lookup ⟨name,theory,.symbol "relations"⟩ with
          | .error reason => IO.println s!"  {theory}: not installed: {reason}"
          | .ok submitted =>
            IO.println s!"  {theory}: installed"
            rules submitted.program
    catch reason => IO.println s!"  error: {reason}"

#eval main

end PrintRuleReadings
