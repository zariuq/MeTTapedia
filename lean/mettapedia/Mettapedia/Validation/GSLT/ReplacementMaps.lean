module

public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementControls
public import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementSource
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
meta import Mettapedia.GSLT.Compilation.Correctness.PositionalReplacementSource
meta import Mettapedia.GSLT.LanguageDef.WellSortedChecker

/-!
# Replaying replacement blocks from authored modules

The source of the replacement and the independent receiving declaration
list are both ordinary theory applications. Inspect the emitted operation
on an open term and check the result against the receiving grammar.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ReplacementMaps

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef ModuleSource WellSorted
open Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/NamedReplacementControl.module"
#module_file "../../../../../metta/gslt/module/BinaryCollectionJoin.module"
end

structure Sample where
  before : Value
  after : Value
  rows : List Replacement

def load (file : ModuleSource.Module) (fromName toName : String) : Option Sample := do
  let body ← file.theories.find? (·.name == toName)
  let .extend (some (.ref _)) [.replacements rows] := body.body | none
  let (_,before) ← (applyTheory [] file [fromName] []).toOption
  let (_,after) ← (applyTheory [] file [toName] [.apply [fromName] []]).toOption
  return ⟨before,after,rows⟩

def named := load NamedReplacementControl.module "Source" "Target"
def packed := load BinaryCollectionJoin.module "Monoid" "Words"

def check (input : Option Sample) (free : FreeTypeContext) (x y : Pattern) (t : TypeExpr) : Bool :=
  input.any fun p =>
    (block p.before p.rows).any fun (result,ops) =>
      checkHasType (flattenRaw "source" p.before) free [] x t &&
      result.entries == p.after.entries && ops.length == p.rows.length &&
      transfer ops x == y && checkHasType (flattenRaw "target" p.after) free [] y t

def a := TypeExpr.base "A"
def b := TypeExpr.base "B"
def item := TypeExpr.base "Item"
def input := Pattern.lambda (some "z") (.apply "K" [.bvar 0,.apply "B0" []])
def expected := Pattern.lambda (some "z") (.apply "L" [.apply "B0" [],.bvar 0])
def missed := Pattern.lambda (some "z") (.apply "L" [.bvar 0,.apply "B0" []])

#guard check named FreeTypeContext.empty input expected (.arrow a a)
#guard !check named FreeTypeContext.empty input missed (.arrow a a)

def tree := Pattern.lambda (some "x") (.apply "Op" [.bvar 0,.apply "Op" [.fvar "a",.bvar 0]])
def field (xs : List Pattern) := Pattern.collection .vec xs none
def spine := Pattern.lambda (some "x") (field [.bvar 0,field [.fvar "a",.bvar 0]])
def other := Pattern.lambda (some "x") (field [.bvar 0,field [.bvar 0,.fvar "a"]])

#guard check packed (fun _ => some item) tree spine (.arrow item item)
#guard !check packed (fun _ => some item) tree other (.arrow item item)

def roundTrip : Bool := named.any fun p =>
  let back : GrammarRule := { label := "K", category := "A", syntaxPattern := []
                              params := [.simple "x" a,.simple "y" b] }
  (block p.before (p.rows ++ [⟨"L",back⟩])).any fun (_,ops) =>
    ops.length == 2 && transfer ops input == input && expression ops input == input

#guard roundTrip

def first : GrammarRule := {
  label := "Bind", category := "A", syntaxPattern := []
  params := [.abstractionNamed (some "u") "f" a,.simple "x" b] }
def second : GrammarRule := { first with
  label := "Use"
  params := [.simple "x" b,.abstractionNamed (some "v") "f" (.arrow a a)] }

def call := Pattern.apply "Bind" [.lambda (some "local") (.bvar 1),.fvar "z"]

#guard (read first second).any fun image =>
  Mettapedia.GSLT.Control.OperatorTemplates.term image.action call ==
    .apply "Use" [.fvar "z",.lambda (some "local") (.bvar 1)]

#guard (read first {second with params := [.simple "x" b,.simple "f" (.arrow a a)]}).isNone
#guard (read first {second with category := "B"}).isNone
#guard (read first {second with params := [.simple "x" b,.simple "x" b]}).isNone

def malformed (tooMany : Bool) : Bool := named.any fun p =>
  let bad := Pattern.apply "K" (if tooMany then [.bvar 0,.fvar "y",.fvar "x"] else [.bvar 0])
  let step : RewriteRule :=
    ⟨"Inside",[],[.relationQuery "condition" [.lambda (some "z") bad]],.fvar "a",.fvar "a",none⟩
  let source := {p.before with entries := p.before.entries ++ [newItem 0 .rewrite "Inside" (.rewrite step)]}
  (block source p.rows).isNone

#guard malformed false
#guard malformed true

def extraLaw : Bool := packed.any fun p =>
  match p.rows with
  | [row] =>
    let rule := {row.rule with params := [.simple "xs" (.collection .hashBag item)]}
    (block p.before [{row with rule}]).isNone
  | _ => false

#guard extraLaw

/-- Use the module grammar at the block category. The second row
names fields introduced in the first. The constructor in the original
rewrite has to travel with the open argument under the lambda. -/
def mixedText (last : String) : String :=
  "Replacements { [1,0] K . A => Swapped . rv:B, lv:A |- rv lv : A; " ++
  last ++ " }"

def readMixed (src : String) : Option (List (List Pattern)) := do
  let sample ← named
  let grammar ← Mixed.reader
  let results ← Mixed.alternatives grammar {grammar := sample.before} src 1024
  return results.map fun (_,scope,ops) =>
    let moved := transfer ops input
    moved :: ((flattenRaw "after" scope.grammar).rewrites.map (·.left))

def returns := mixedText "Swapped => Done . lv:A, rv:B |- lv rv : A;"
def wrong := mixedText "Swapped => Done . x:A, y:B |- x y : A;"

#guard (readMixed returns).any fun results =>
  !results.isEmpty && results.all fun xs =>
    xs.head? == some (.lambda (some "z") (.apply "Done" [.bvar 0,.apply "B0" []])) &&
    xs[1]? == some (.apply "Done" [.fvar "x",.fvar "y"])
def refused (src : String) : Bool := Id.run do
  let some grammar := Mixed.reader | return false
  let some readings := grammar.packed ⟨[],src⟩ 1024 some | return false
  return !readings.isEmpty && readMixed src == some []

#guard refused wrong
#guard refused "Replacements { [1,0] K . A => Swapped . A ::= rv:B lv:A ![context 1]; }"
#guard (readMixed "Replacements { [1,0] K . A => Swapped . A ::= rv:B lv:A; }").any
  (fun results => !results.isEmpty)

end Mettapedia.Validation.GSLT.ReplacementMaps
