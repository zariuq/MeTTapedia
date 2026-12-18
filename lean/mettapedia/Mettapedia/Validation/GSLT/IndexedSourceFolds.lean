module

public import Mettapedia.Validation.GSLT.IndexedSource

/-!
# Open fold methods and deferred traversals

The branch method can be an unknown function in the caller's context.
The branch step produces an application of this function. Traversal
enters separately via an equation and the map operation. A head rule
can resume after a child fold returns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Execution
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource (ModuleData)

variable {n : Nat}

def answer : Expr n := lit "Answer"
def yes : Expr n := lit "Yes"
def leaf : Expr n := .lam (.var 0)
def vectorTree : Expr n := lit "VectorTree"
def searchTree : Expr n := app "SearchTree" [answer]

def equation {p : Program} (Γ : Tower.Ctx n) (t : Ticket p (n := n))
    (x y : Point n) : Result Unit := do
  let .law a b := t.citation.result | throw "expected an equation"
  unless check p Γ (.law a b) (record t []) do throw "the equation did not replay"
  for (fromSource,displayed) in [(a,x),(b,y)] do
    let some h := Execution.propose p Γ p.fuel fromSource displayed
      | throw "no conversion at an equation endpoint"
    unless Execution.compare p Γ fromSource displayed h do
      throw "the conversion at an equation endpoint did not replay"

def search (p : Program) : Result Unit := do
  inventory p (["SearchTree","solved","branch","Answer","Yes","No"] ++ lists ++ ["Fold","MapFold"])
    (["FoldSolved","FoldBranch"] ++ listSteps) ["MapFoldBody@0"] [.searchTree]
  let Γ : Tower.Ctx 1 := .snoc .nil (.pi (app "List" [answer]) answer)
  let node : Expr 1 := .var 0
  let long : Expr 1 := .lam (.app (.var 1) (.var 0))
  let input := app "solved" [answer,yes]
  let tail := app "lnil" [searchTree]
  let children := app "lcons" [searchTree,input,tail]
  let branch ← chosen p Γ "FoldBranch" [answer,answer,leaf,node,children]
  let folded := app "Fold" [answer,answer,leaf,long,app "branch" [answer,children]]
  let mapped := app "MapFold" [answer,answer,leaf,long,children]
  run Γ branch ⟨folded,answer⟩ ⟨.app node mapped,answer⟩
  let ignored : Expr 1 := .lam (lit "No")
  let use ← chosen p Γ "FoldBranch" [answer,answer,leaf,ignored,children]
  run Γ use ⟨app "Fold" [answer,answer,leaf,ignored,app "branch" [answer,children]],answer⟩
    ⟨lit "No",answer⟩
  let eq ← chosen p Γ "MapFoldBody@0" [answer,answer,leaf,node,children] .equation
  let mapper : Expr 1 := .lam (app "Fold" [answer,answer,leaf,rename wk long,.var 0])
  let start := app "MapList" [searchTree,answer,mapper,children]
  let ty : Expr 1 := app "List" [answer]
  equation Γ eq ⟨mapped,ty⟩ ⟨start,ty⟩
  let more := app "MapList" [searchTree,answer,mapper,tail]
  let first := app "Fold" [answer,answer,leaf,long,input]
  let cons := app "lcons" [answer,first,more]
  let step ← chosen p Γ "MapListCons" [searchTree,answer,mapper,input,tail]
  run Γ step ⟨start,ty⟩ ⟨cons,ty⟩
  let solved ← chosen p Γ "FoldSolved" [answer,answer,leaf,node,yes]
  let child := solved.citation.result
  let head ← chosen p Γ "ListHead" [answer,child.left.term,more,child.right.term]
  run Γ head ⟨cons,ty⟩ ⟨app "lcons" [answer,yes,more],ty⟩ [(child,record solved [])]

def methodType : Expr 0 :=
  .pi (lit "Nat") (.pi (app "Vector" [.var 0,vectorTree]) (.pi (app "Vector" [.var 1,answer]) answer))

def method : Expr 1 := .lam (.lam (.lam (applyTerms (.var 3) [.var 2,.var 1,.var 0])))

def vectorFold (p : Program) : Result Unit := do
  inventory p (["VectorTree","solved","branch","Answer","Yes","No"] ++ vectors ++ ["Fold","AllFold"])
    (["FoldSolved","FoldBranch"] ++ vectorSteps) ["AllFoldBody@0"] [.vectorTree]
  let Γ : Tower.Ctx 1 := .snoc .nil methodType
  let node : Expr 1 := .var 0
  let zero : Expr 1 := lit "Zero"
  let one := app "Succ" [zero]
  let input := app "solved" [yes]
  let tail := app "vnil" [vectorTree]
  let children := app "vcons" [zero,vectorTree,input,tail]
  let branch ← chosen p Γ "FoldBranch" [answer,leaf,node,one,children]
  let source := app "Fold" [answer,leaf,method,app "branch" [one,children]]
  let mapped := app "AllFold" [answer,leaf,method,one,children]
  let target := applyTerms node [one,children,mapped]
  run Γ branch ⟨source,answer⟩ ⟨target,answer⟩
  unless (named p Γ p.fuel .step "FoldBranch" [answer,leaf,node,zero,children]).isEmpty do
    throw "the vector branch accepted a changed length"
  let eq ← chosen p Γ "AllFoldBody@0" [answer,leaf,node,one,children] .equation
  let mapper : Expr 1 := .lam (app "Fold" [answer,leaf,rename wk method,.var 0])
  let start := app "MapVector" [one,vectorTree,answer,mapper,children]
  let ty := app "Vector" [one,answer]
  equation Γ eq ⟨mapped,ty⟩ ⟨start,ty⟩
  let more := app "MapVector" [zero,vectorTree,answer,mapper,tail]
  let first := app "Fold" [answer,leaf,method,input]
  let cons := app "vcons" [zero,answer,first,more]
  let step ← chosen p Γ "MapVectorCons" [zero,vectorTree,answer,mapper,input,tail]
  run Γ step ⟨start,ty⟩ ⟨cons,ty⟩
  let solved ← chosen p Γ "FoldSolved" [answer,leaf,node,yes]
  let child := solved.citation.result
  let head ← chosen p Γ "VectorHead" [zero,answer,child.left.term,more,child.right.term]
  run Γ head ⟨cons,ty⟩ ⟨app "vcons" [zero,answer,yes,more],ty⟩ [(child,record solved [])]

def folds (lib : Library) (m : ModuleData) : Result Unit := do
  search (← prepare lib m)
  vectorFold (← prepareAt lib m "VectorTree")
  let .error why := prepareAt lib m "WrongIndex" | throw "the off-index equation was admitted"
  unless why == "WrongAllFoldBody@0: unequal rigid equation indices" do
    throw s!"expected an index refusal, found {why}"
  let syntaxForms : Notation := {abstractions := [("Delay",1)]}
  let p ← prepareAt lib m "Notation" (forms := syntaxForms)
  inventory p ["Answer","Yes","No","Start","Hold"] ["KeepOuter"] []
  let keep ← closed p "KeepOuter" []
  run .nil keep ⟨lit "Start",answer⟩ ⟨app "Hold" [.lam (.lam (.var 1))],answer⟩
  noStep .nil keep ⟨lit "Start",answer⟩ ⟨app "Hold" [.lam (.lam (.var 0))],answer⟩
  let clash : Notation := {abstractions := [("Delay",1),("Hold",1)]}
  if (prepareAt lib m "Notation" (forms := clash)).toOption.isSome then
    throw "notation replaced a declared operation"

end Mettapedia.Validation.GSLT.IndexedSource
