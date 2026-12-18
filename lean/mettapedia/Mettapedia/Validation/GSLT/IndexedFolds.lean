module

public import Mettapedia.GSLT.Compilation.Correctness.DependentEquations
public import Mettapedia.GSLT.Compilation.Correctness.ModuleDependentFamilies

/-!
# Indexed fold equations in an imported telescope

The vector branch has three function arguments. They bind the local
length, the children and their results. Moving that function under
the traversal binder changes the position of its head. Using the
outer traversal binder as the length must fail.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedFolds

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation (allowance resolveEntry)
open DependentFormation.Standard (Entry program defaults qualifies verifies)
open DependentFormation.Standard.Equations

/-- Identify the occurrence of the ternary function under the
traversal's binder and record its four variable indices. The variant
tests an erroneous projection onto the outer three variables. -/
def vectorOccurrence {n : Nat} : Tower.Tm n → Option (List Nat × Tower.Tm n)
  | .app (.app gather (.lam (.app (.app fold (.lam (.lam (.lam
        (.app (.app (.app (.var f) (.var len)) (.var cs)) (.var rs)))))) child))) children =>
    let observed := [f.val,len.val,cs.val,rs.val]
    let altered := Tm.lam (Tm.lam (Tm.lam
      (.app (.app (.app (.var f) (.var 3)) (.var 2)) (.var 1))))
    some (observed,.app (.app gather (.lam (.app (.app fold altered) child))) children)
  | _ => none

/-- The branch can also be supplied explicitly. Two names here shadow
the outer length and children, as they do in the declared argument. -/
def grouped (e : Entry) : Except String Unit := do
  let outer := locals e ["P","leaf","node","n","children"]
  let child := DependentBinders.push outer (some "child")
  let read := term e child 3
  let some reference := read (.fvar "node") | throw "missing branch"
  let body := Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.apply
    Mettapedia.OSLF.MeTTaIL.Syntax.Pattern.evalHead
    [.fvar "node",.fvar "n",.fvar "children",.fvar "results"]
  unless read (.multiLambda 3 ["n","children","results"] body) == some reference do
    throw "the grouped branch and its implicit expansion differ"
  if (read (.multiLambda 3 ["n","results"] body)).isSome then
    throw "the branch omitted one argument name"
  if (read (.multiLambda 3 [] (.bvar 9))).isSome then
    throw "the branch used a variable outside both telescopes"

def checkScope (e : Entry) (b : Boundaries e) : Except String Unit := do
  grouped e
  let some (seen,wrong) := vectorOccurrence b.right
    | throw "no ternary branch under the traversal"
  unless seen == [6,2,1,0] do throw s!"unexpected variable indices {seen}"
  let some proof := propose e (allowance e) b | throw "missing positive evidence"
  let p := (program e).profile b.operation
  unless verifies e p.arguments b.right p.result proof.right do
    throw "the original proof was not accepted"
  if verifies e p.arguments wrong p.result proof.right then
    throw "the traversal child was taken for a branch length"

def inspect (lib : DependentFormation.Library) (src : ModuleData) (name : String)
    (expected : List (String × Bool)) : Except String Unit := do
  let chosen := {src with entry := some ([name],[])}
  let some e := resolveEntry defaults lib chosen .staticInclusion | throw s!"{name} declaration failed"
  let fuel := allowance e
  unless qualifies e fuel do throw s!"{name} has an ill-formed signature or missing evidence"
  let laws := (presented e.name e.value).equations
  unless laws.map (·.name) == expected.map Prod.fst do throw s!"unexpected equations of {name}"
  for eq in laws, (_,good) in expected do
    let some b := form e eq | throw s!"could not read {eq.name}"
    if good then
      unless review e fuel b && !incompatible e b do throw s!"no typed witnesses for {eq.name}"
      if name = "VectorTree" then checkScope e b
    else
      unless incompatible e b && !review e fuel b do throw s!"no rigid refutation for {eq.name}"

def check (input : ModuleGrammar.Files Atom) : Except String Unit := do
  let src ← LbnfDecode.decode input.main
  let lib ← input.library.mapM fun (file,tree) => do
    return (file,← LbnfDecode.decode tree)
  inspect lib src "Search" [("MapFoldBody@0",true)]
  inspect lib src "VectorTree" [("AllFoldBody@0",true)]
  inspect lib src "WrongIndex" [("AllFoldBody@1",true),("WrongAllFoldBody@0",false)]

end Mettapedia.Validation.GSLT.IndexedFolds
