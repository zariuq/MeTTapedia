module

public import Mettapedia.Validation.GSLT.ReplacementMaps
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementFirings
public import Mettapedia.GSLT.Compilation.Correctness.ReplacementInputs
meta import Mettapedia.Validation.GSLT.ReplacementMaps
meta import Mettapedia.GSLT.Compilation.Correctness.ReplacementFirings

/-!
# Replacement under a binder and two quantified guards

The local parameter shadows a head parameter. Each use must select
the value in its own scope. The result uses the original head value
after both quantified checks return. The first collection contains
two equal elements and has two proof entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.GuardedReplacements

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open Mettapedia.GSLT.LanguageDef ModuleSource WellSorted
open Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
open Mettapedia.GSLT.Control.OperatorTemplates (term)
open ReplacementMaps (a input expected)

def value : TypeExpr := .collection .vec (.collection .vec a)

def before : GrammarRule := {
  label := "Inspect", category := "A", syntaxPattern := []
  params := [.simple "groups" value,.simple "x" a] }

def after : GrammarRule := {before with
  label := "Select"
  params := [.simple "x" a,.simple "groups" value] }

def row : Replacement := ⟨before.label,after⟩

def clause : RewriteRule := {
  name := "All"
  typeContext := [("groups",value),("x",a)]
  premises := [.forAll "groups" "group" (.forAll "group" "x"
    (.freshness ⟨"n",.lambda (some "z") (.fvar "x")⟩))]
  left := .apply "Inspect" [.fvar "groups",.fvar "x"]
  right := .subst (.bvar 0) (.fvar "x") }

def signature : Value := {
  entries := [
    newItem 0 .sort "A" (.sort "A"),
    newItem 0 .term before.label (.term before),
    newItem 0 .rewrite clause.name (.rewrite clause)] }

def inner (x : Pattern) := Pattern.collection .vec [x,x] none
def groups (x : Pattern) := Pattern.collection .vec [inner x,inner (.fvar "a")] none
def point (x : Pattern) := Pattern.apply "Inspect" [groups x,.fvar "n"]

def actual : Bool := ReplacementMaps.named.any fun p =>
  (block p.before p.rows).any fun (out,ops) =>
    match (flattenRaw "source" p.before).rewrites,(flattenRaw "target" out).rewrites with
    | [s],[t] =>
      let x := Pattern.apply "K" [.bvar 0,.apply "B0" []]
      let y := transfer ops x
      (Guarded.find s).isSome && (Guarded.find t).isSome &&
      Guarded.endpoint s x == some (.bvar 0) && Guarded.endpoint t y == some (.bvar 0) &&
      (Guarded.endpoint t x).isNone && y == .apply "L" [.apply "B0" [],.bvar 0]
    | _,_ => false

#guard actual

def transferred (x : Pattern) : Option (Guarded.Output × Guarded.Output) := do
  let (out,op) ← interpret signature row
  let [target] := (flattenRaw "target" out).rewrites | none
  let first ← Guarded.run clause (point x)
  let second ← Guarded.run target (op.apply (point x))
  return (first,second)

def full (result : Guarded.Output) :=
  match result with
  | (_, [.forAll [.forAll [.base _,.base _],.forAll [.base _,.base _]]],.fvar "n") => true
  | _ => false

#guard (Guarded.find clause).isSome
#guard checkHasType (flattenRaw "source" signature) (fun _ => some a) [a] (point (.bvar 0)) a
#guard (transferred (.bvar 0)).any fun p => full p.1 && full p.2 &&
  p.1.1.map Prod.fst == ["x","groups"] && p.2.1.map Prod.fst == ["groups","x"]
#guard (transferred (.fvar "a")).any fun p => full p.1 && full p.2
#guard (transferred (.fvar "n")).isNone

def sourceMember : Pattern := .apply "Inspect" [groups (.fvar "n"),.fvar "a"]

#guard (interpret signature row).any fun (out,op) =>
  (flattenRaw "target" out).rewrites.any fun target =>
    (Guarded.run clause sourceMember).isNone &&
    (Guarded.run target (op.apply sourceMember)).isNone

/-- Under a new binder, the body uses the original argument below
its own bound variable. Leaving that binder again must still fail. -/
def escaping : Pattern := .apply "Inspect" [groups (.bvar 0),.bvar 2]

#guard (read before after).any fun image =>
  (moveBVars 1 0 escaping).isNone &&
  (moveBVars 1 0 (term image.action escaping)).isNone &&
  (moveBVars 2 3 (term image.action escaping)) ==
    (moveBVars 2 3 escaping).map (term image.action)

def caller : Bindings := [("keep",.fvar "given")]
def offers : Bindings :=
  [("x",.bvar 0),("y",.bvar 0),("ignore",.fvar "no"),("keep",.fvar "changed")]
def query : Pattern := .apply "Inspect"
  [.lambda (some "z") (.apply "Both" [.fvar "x",.fvar "keep"]),.fvar "y"]
def offered (p : Pattern) := (Inputs.schematic.enter? caller p offers).map (List.map Prod.fst)

def call (q : Pattern) (d : Nat) (bs : Bindings) :=
  let sites := Pattern.apply "" [.fvar "keep",.fvar "x",.multiLambda d [] (.fvar "y")]
  Inputs.schematic.request? (implicitFrame sites 0) caller 1 q bs

#guard offered query == some ["y","x","keep"]
#guard (read before after).any fun image =>
  let moved := term image.action query
  offered moved == some ["x","y","keep"] &&
  call query 0 offers == some (.apply "Inspect"
    [.lambda (some "z") (.apply "Both" [.bvar 2,.fvar "given"]),.bvar 1]) &&
  call moved 0 offers == (call query 0 offers).map (term image.action) &&
  (call moved 2 offers).isNone && (call query 2 offers).isNone &&
  (call moved 0 [("x",.bvar 0)]).isNone &&
  (call query 0 [("x",.bvar 0)]).isNone

end Mettapedia.Validation.GSLT.GuardedReplacements
