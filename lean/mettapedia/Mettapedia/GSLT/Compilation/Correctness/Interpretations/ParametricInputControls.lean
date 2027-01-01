module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualParametric
public meta import Mettapedia.GSLT.Compilation.Correctness.ContextualParametric
public meta import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ParametricInputs
public meta import Mettapedia.GSLT.Compilation.Correctness.DependentConstructorNames

/-! # Sort families, inferred arguments and alternative collection readings -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParametricInputControls

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open ModuleSource
open ParametricDeclarations (Written)
open ParametricDecode (Rule)
open LbnfDecode (Decode)
open DependentJudgments
open JudgmentTelescopes (Section)

/-- The header enters the sort namespace with its original telescope.
A user operation returning `Type` follows a different route. -/
theorem family_slot (f : ParametricDecode.Family) :
    ConstructorNames.family (IndexedSchemes.familyHeader f) =
      [(.family,IndexedSchemes.sortOperation f)] := by
  simp [ConstructorNames.family,IndexedSchemes.header_signature,
    DependentFormation.interface,IndexedSchemes.sortOperation,
    ContextualOperationDeclarations.Operation.declaration,Function.comp_def,IndexedSchemes.formal,
    ContextualOperationDeclarations.Argument.binder,ContextualOperationDeclarations.abstractSort]

def header : Section :=
  .objects (.inductives [IndexedSchemes.familyHeader ⟨.plain "Both",["A","B"]⟩])

def ordinary : Section := .objects (.operations [⟨"Both",[],.name "Type"⟩])

def kinds (s : List Section) : Option (List ConstructorNames.Kind) :=
  ((s.foldlM ConstructorNames.add []).toOption).map (List.map (·.kind))

#guard kinds [ordinary] == some [.operation]
#guard kinds [header,ordinary] == some [.family,.operation]
#guard (kinds [header,header]).isNone
#guard (kinds [ordinary,ordinary]).isNone

def field (s : String) : Written Parametric.Constructor :=
  ⟨[],by simp,⟨s,[⟨"elements",[],.collection .hashBag (.con "Proc" [])⟩],.con "Proc" [],[]⟩⟩

def fact : Written ParametricDecode.Judgment :=
  ⟨[],by simp,⟨⟨"quiet",[⟨"p",[],.con "Proc" []⟩],[]⟩,.ordinary⟩⟩

def claim : Written Rule :=
  ⟨[],by simp,
    {label := "Together",context := [],hypotheses := [.call ⟨"quiet",[.fvar "p"]⟩],
     goal := .judgment ⟨"quiet",[.collection .hashBag [.fvar "p"] (some "r")]⟩}⟩

def readings (labels : List String) : Decode (List MovementTelescopes.Site) := do
  let d ← ParametricDeclarations.extend ⟨[],{}⟩
    ⟨[⟨.plain "Proc",[]⟩],labels.map field,[fact],[claim]⟩
  let results ← ParametricInputs.formed (ParametricInputs.grammar d) (Motion.specialize d) claim
  let sites := Motion.numbered ⟨[],0,"Lists",1,2,0⟩ 2 results
  MovementTelescopes.distinctSites sites

def heads (labels : List String) : Option (List (Nat × String)) := do
  let sites ← (readings labels).toOption
  sites.mapM fun s => do
    let .inference r := s.statement | none
    let [.apply f [.collection .hashBag [.fvar "p"] (some "r")]] := r.conclusion.args | none
    guard ((r.arguments.map (·.name)) == ["r","p"])
    return (s.origin.reading,f)

#guard (readings []).toOption.isNone
#guard heads ["Par"] == some [(0,"Par")]
#guard heads ["Par","Sum"] == some [(0,"Par"),(1,"Sum")]

/-- A common residual parameter may be named once. The declaration
cannot supply two different parameters for that position or reuse a
parameter whose meaning already comes from another field. -/
def noSorts : Parametric.Sorts := fun _ => none

def rest : SortInference.Problem noSorts String :=
  {next := 2, constraints := [(.param (.inr 0),.collection .hashBag (.param (.inr 1)))]}

def filled (names : List String) (used : Bool) :=
  let ctx := if used then [("y",Parametric.SortExpr.param "A")] else []
  let p := ParametricRemainders.assign names ctx rest 2
  (ParametricRemainders.determine p 2).map (List.map (·.expr))

#guard filled ["A"] false == some [.collection .hashBag (.param "A"),.param "A"]
#guard (filled ["A"] true).isNone
#guard (filled ["A","B"] false).isNone
#guard (filled [] false).isNone

/-- A constructor in the argument determines `m`. Two binder levels
between a use of `x` and its own introduction still determine the
sort of the value supplied for `x`. -/
def termSort : TypeExpr := .base "Term"
def name : TypeExpr := .base "Name"

def grammar : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source :=
  .mk "Under" [.plain "Name",.plain "Term"] [
    {label := "A",category := "Term",params := [],syntaxPattern := []},
    {label := "Var",category := "Term",params := [.simple "n" name],syntaxPattern := []},
    {label := "Pair",category := "Term",params := [.simple "u" termSort,.simple "v" termSort],
     syntaxPattern := []},
    {label := "Lam",category := "Term",
     params := [.abstractionNamed (some "y") "p" (.arrow name termSort)],syntaxPattern := []},
    {label := "Bind",category := "Term",
     params := [.abstractionNamed (some "x") "p" (.arrow termSort termSort)],syntaxPattern := []}] [] []

def useName (p : Pattern) := Pattern.apply "Var" [p]
def pair (p q : Pattern) := Pattern.apply "Pair" [p,q]
def openBody (p arg : Pattern) := Pattern.apply Pattern.evalHead [.lambda (some "x") p,arg]

def inside (arg : Pattern) : Movements.Movement :=
  ⟨"InValue",[],[],false,.apply "Bind" [.lambda (some "x") (.fvar "p")],
    openBody (pair (.fvar "p") (.bvar 0)) arg⟩

def under (atUse : Pattern) : Movements.Movement :=
  ⟨"AtBinder",[],[],false,.apply "A" [],
    openBody (.apply "Lam" [.lambda (some "y") (pair atUse (useName (.bvar 0)))]) (.fvar "n")⟩

#guard (ParametricInputs.ordinary grammar (inside (useName (.fvar "m"))) ["p","m"]).toOption ==
  some [("p",termSort),("m",name)]
#guard (ParametricInputs.ordinary grammar (under (useName (.bvar 1))) ["n"]).toOption ==
  some [("n",name)]
#guard (ParametricInputs.ordinary grammar (under (.bvar 1)) ["n"]).toOption ==
  some [("n",termSort)]
#guard (ParametricInputs.ordinary grammar (under (.apply "A" [])) ["n"]).toOption.isNone
#guard (ParametricInputs.ordinary grammar (under (pair (.bvar 1) (useName (.bvar 1)))) ["n"]).toOption.isNone

/-- The answer to a step on a body can have either result sort.
Excluding either binder leaves the source dependent on both names. -/
def choices (excluded : String) : Decode (List (TypeExpr × TypeExpr)) := do
  let op : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule :=
    {label := "Two", category := "Term", syntaxPattern := [],
     params := [.multiAbstractionNamed ["x","z"] "p" (.arrow name (.arrow name termSort))]}
  let l := {grammar with terms := op :: grammar.terms}
  let source := Pattern.apply "Two" [.lambda (some "x") (.lambda (some "z") (.fvar "b"))]
  let m := IndCompiler.Contextual.Ordinary.lexical l
    ⟨"Go",[],[.proving (.holds .step) [] none (.fvar "b") (.fvar "y"),.absent excluded (.fvar "y")],
      false,source,.apply "A" []⟩
  (IndCompiler.Contextual.Ordinary.openings l m).mapM fun branch => do
    let sorted ← IndCompiler.Contextual.Ordinary.fill l [] [] branch
    let checked ← IndCompiler.Contextual.Ordinary.dependencies l sorted
    let some b := checked.context.lookup "b" | throw "no source parameter"
    let some y := checked.context.lookup "y" | throw "no answer parameter"
    return (b,y)

def expected := [name,termSort].map fun y => (TypeExpr.arrow name (.arrow name termSort),TypeExpr.arrow name y)
#guard (choices "x").toOption == some expected
#guard (choices "z").toOption == some expected

/-- A constant imported as a contextual operation has the same
lexical treatment in a conclusion and in a premise. A declared
parameter, a fresh local and a binder of the same name shadow it. -/
def shadows : Decode Bool := do
  let c : Written Parametric.Constructor :=
    ⟨[],by simp,⟨"Top",[],.con "Term" [],[.terminal "⊤"]⟩⟩
  let d ← ParametricDeclarations.extend ⟨[],{}⟩ ⟨[⟨.plain "Term",[]⟩],[c],[],[]⟩
  let call := Judgments.Call.mk "true" [.fvar "Top"]
  let r : Rule TypeExpr := {
    label := "TopDef", context := [],
    hypotheses := [.call call,.fresh "Top" termSort [.call call]],
    goal := .equation (.fvar "Top") (.lambda (some "Top") (.fvar "Top"))}
  let exposed := ParametricInputs.resolve d r
  let hidden := ParametricInputs.resolve d {r with context := [("Top",termSort)]}
  let .equation (.apply "Top" []) (.lambda _ (.bvar 0)) := exposed.goal | return false
  let .equation (.fvar "Top") _ := hidden.goal | return false
  let [.call first,.fresh _ _ [.call second]] := exposed.hypotheses | return false
  return first.args == [.apply "Top" []] && second == call

#guard shadows.toOption == some true

#print axioms family_slot
#print axioms Motion.numbered_origin

end Mettapedia.GSLT.Compilation.Correctness.ParametricInputControls
