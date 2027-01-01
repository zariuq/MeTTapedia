module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualOrdinary
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Named exchanges, shadowing and nested exclusions

Slots are numbered from the innermost binder. A formal below different
binders keeps those of its shallowest place. They keep their identity and
their sort at every other place.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.SlotExamples

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.BinderPositions (select)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (Binding)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Captures (Place decisive retained)

def exchange : Place :=
  { name := "p", names := [some "C", some "B", some "A"]
    sorts := some [.base "C", .base "B", .base "A"] }

def exchanged : Place :=
  { name := "p", names := [some "A", some "B"], sorts := some [.base "A", .base "B"] }

theorem shallowest_place :
    (decisive [] [exchange,exchanged] "p").map (·.names) = some [some "A", some "B"] ∧
    (decisive [] [exchanged,exchange] "p").map (·.names) = some [some "A", some "B"] := by
  decide

theorem named_exchange : select exchanged.names exchange.names = some [2,1] := by
  decide

theorem partial_exchange : select [some "A", some "D"] exchange.names = none := by
  decide

theorem renamed_outer : select [some "E", some "D"] exchange.names = some [1,2] := by
  decide

/-- The excluded binder is gone at every place. The others keep their sorts. -/
theorem excluded_binder :
    (retained [⟨"B",.fvar "p"⟩] exchange).names = [some "C", some "A"] ∧
    (retained [⟨"B",.fvar "p"⟩] exchange).sorts = some [.base "C", .base "A"] := by
  decide +kernel

/-- The first binder of the subject supplies the outermost slot, so the test
speaks of the binders below it only. -/
theorem supplied_slot :
    (retained [⟨"A",.lambda (some "x") (.fvar "p")⟩] exchange).names = exchange.names ∧
    (retained [⟨"B",.lambda (some "x") (.fvar "p")⟩] exchange).names = [some "C", some "A"] := by
  decide +kernel

/-- A name denotes the nearest binder with that name. -/
def shadow : Place :=
  { name := "r", names := [some "a", some "a"], sorts := some [.base "Term", .base "Name"] }

theorem nearest_binder : select [some "a"] shadow.names = some [0] := by
  decide

theorem ambiguous_target : select [some "b"] shadow.names = none := by
  decide

/-- A slot without a name keeps its distance from the root, whatever the
names of the binders there are. A visible name decides first. -/
theorem anonymous_slot :
    Captures.positional [none] shadow.names = some [1] ∧
    Captures.positional [none] [none,none] = some [1] ∧
    Captures.positional [some "x"] [none,none] = some [1] ∧
    Captures.positional [some "x"] [some "x",none] = some [0] := by
  decide

/-- If an exclusion took a binder away, a formal gets only the binders that
are left at its place. The distance from the root says nothing. -/
theorem slots_after_an_exclusion :
    let p : Captures.Telescope :=
      ⟨⟨"p",[none,none],[.base "Term",.base "Name"],.base "Term"⟩,[⟨"x",.fvar "p"⟩]⟩
    p.slots [none,some "x",none] = some [0,2] ∧
    p.slots [some "x",none,none] = some [1,2] ∧
    p.slots [some "x",none] = none := by
  decide +kernel

/-- An exclusion under the same binder already has the slot that it needs.
Inserting another scope would change its argument. -/
theorem exclusion_already_scoped :
    Captures.missing [⟨⟨"r",[some "a"],[.base "Term"],.base "Term"⟩,[]⟩] []
      (.lambda (some "a") (.lambda (some "a") (.fvar "r"))) = [] := by
  decide +kernel

theorem exclusion_at_the_root :
    Captures.missing [⟨⟨"r",[some "a"],[.base "Term"],.base "Term"⟩,[]⟩] [] (.fvar "r") =
      [(some "a",.base "Term")] := by
  decide +kernel

/-- In a test on the members of a body the slots of the body are at hand. -/
theorem exclusion_in_a_member_test :
    Captures.missing [⟨⟨"r",[some "a"],[.base "Term"],.base "Term"⟩,[]⟩]
      (Captures.slotted [some "a"]) (.fvar "r") = [] := by
  decide +kernel

def nested (name : String) : ParametricDecode.Hypothesis TypeExpr :=
  .assuming ⟨"Given",[]⟩ [.fresh name (.base "Name") [.each "items" "v"
    (.absent "A" (.apply "Pair" [.fvar "p",.fvar "A"]))]]

theorem conflict_under_assumptions :
    Ordinary.scopeConflicts [("p","A",0)] (nested "Z") = ["A"] := by
  simp [nested, Ordinary.scopeConflicts]
  decide +kernel

theorem fresh_shadows_outer :
    Ordinary.scopeConflicts [("p","A",0)] (nested "A") = [] := by
  simp [nested, Ordinary.scopeConflicts]
  decide +kernel

/-! ### The binders of a formal in a rule

`Lam` binds a name in a term. A step on the body of such a term runs below
its binder. -/

def name : TypeExpr := .base "Name"
def term : TypeExpr := .base "Term"

def language : LanguageDef.Source := LanguageDef.Source.mk "Binders" [.plain "Name",.plain "Term"]
  [{ label := "Ok", category := "Term", params := [], syntaxPattern := [] },
    { label := "Var", category := "Term", params := [.simple "n" name], syntaxPattern := [] },
    { label := "Pair", category := "Term", params := [.simple "p" term,.simple "q" term],
      syntaxPattern := [] },
    { label := "Lam", category := "Term", params := [.abstraction "p" (.arrow name term)],
      syntaxPattern := [] },
    { label := "Bag", category := "Term", params := [.simple "xs" (.collection .hashBag term)],
      syntaxPattern := [] }] [] []

def ok : Pattern := .apply "Ok" []
def var (n : Pattern) : Pattern := .apply "Var" [n]
def pair (p q : Pattern) : Pattern := .apply "Pair" [p,q]
def lam (x : String) (p : Pattern) : Pattern := .apply "Lam" [.lambda (some x) p]

def step (p q : Pattern) : ParametricDecode.Hypothesis TypeExpr := .proving (.holds .step) [] none p q

def rule (names : List String) (premises : List (ParametricDecode.Hypothesis TypeExpr))
    (left right : Pattern) : Movements.Movement :=
  ⟨"Rule",names.map (·,term),premises,false,left,right⟩

/-- For each formal in the context the names of its binders, nearest first. -/
def binders (m : Movements.Movement) : List (Option (List (Option String))) :=
  m.context.map fun x => (decisive [] (Captures.places language m []) x.1).map (·.names)

/-- The reply of a step on a body stands below the binder of the body, and
the next step runs there. The order of the premises does not matter. -/
theorem chain :
    let first := step (.fvar "p") (.fvar "q")
    let second := step (.fvar "q") (.fvar "r")
    let rule := fun premises =>
      rule ["p","q","r"] premises (lam "y" (.fvar "p")) (lam "z" (.fvar "r"))
    binders (rule [first,second]) = [some [some "y"],some [some "y"],some [some "z"]] ∧
      binders (rule [second,first]) = binders (rule [first,second]) := by
  decide +kernel

/-- The last step of a long chain gets its place from all the others, also if
the chain is written from its end. -/
theorem long_chain :
    let names := ["a","b","c","d","e","f","g","h"]
    let steps := (names.zip names.tail).map fun (p,q) => step (.fvar p) (.fvar q)
    binders (rule names steps.reverse (lam "y" (.fvar "a")) ok) =
      List.replicate 8 (some [some "y"]) := by
  decide +kernel

/-- A formal that stands only in the source of a premise has no binders. If
it also stands on a side, that place decides. -/
theorem question :
    let premise := step (lam "a" (.fvar "p")) ok
    binders (rule ["p"] [premise] ok ok) = [none] ∧
      binders (rule ["p"] [premise] ok (lam "a" (.fvar "p"))) = [some [some "a"]] := by
  decide +kernel

/-- The slots of a scoped step belong to its answer. -/
theorem scoped_answer :
    binders (rule ["p","q"] [.proving (.holds .step) [name] none (.fvar "p") (.fvar "q")] ok ok) =
      [none,some [none]] := by
  decide +kernel

/-- A step on a formal that nothing else places runs at the root. -/
theorem no_place :
    let first := step (.fvar "p") (lam "v" (.fvar "q"))
    let second := step (.fvar "q") (.fvar "r")
    let rule := fun premises => rule ["p","q","r"] premises ok ok
    binders (rule [first,second]) = [some [],some [some "v"],some [some "v"]] ∧
      binders (rule [second,first]) = binders (rule [first,second]) := by
  decide +kernel

/-- Two steps that wait for each other both run at the root. -/
theorem circle :
    binders (rule ["p","q"] [step (.fvar "p") (lam "v" (.fvar "q")),
      step (.fvar "q") (lam "u" (.fvar "p"))] ok ok) = [some [],some []] := by
  decide +kernel

/-- The answers of the steps, after the names of binders are found. -/
def answers (m : Movements.Movement) : List Pattern :=
  (Captures.resolveBinders language m m).premises.filterMap fun
    | .proving _ _ _ _ answer => some answer
    | _ => none

/-- In a step on a body the undeclared name `w` is the binder of the body.
As a parameter of the rule it stays the parameter. -/
theorem binder_in_a_step :
    let rule := fun names => rule names [step (.fvar "p") (pair (var (.fvar "w")) (.fvar "q"))]
      (lam "w" (.fvar "p")) (lam "w" (.fvar "q"))
    answers (rule ["p","q"]) =
        [pair (var (.fvar (Captures.binderName "p" "w"))) (.fvar "q")] ∧
      answers (rule ["p","q","w"]) = [pair (var (.fvar "w")) (.fvar "q")] := by
  decide +kernel

/-! ### A test inside another one -/

def bag (xs : String) : Pattern := .apply "Bag" [.collection .hashBag [] (some xs)]

/-- The test on the members of a bag in the scope of `b`, after
resolution of the names in its premises. -/
def readMembers (ctx : List (String × TypeExpr)) (premises : List (ParametricDecode.Hypothesis TypeExpr)) :=
  let m : Movements.Movement :=
    ⟨"Go",("xs",.collection .hashBag term) :: ctx,premises,false,lam "b" (bag "xs"),ok⟩
  (Captures.read language m).toOption.map (·.premises)

/-- A tested parameter has a closed value for each member. It does
not receive the binder of the bag as an argument. -/
theorem tested_parameter :
    let test := ParametricDecode.Hypothesis.each "xs" "x" (.absent "b" (.fvar "x"))
    readMembers [("b",name)] [test] =
      some [.fresh (DependentJudgments.scopeSlot 0) name [test]] := by
  dsimp only
  kernel_reflexivity

/-- The declared parameter shadows the binder. A free name other than
the binder stays free. Only the third reading opens the binder. -/
theorem name_in_member :
    let body : Place := {name := "xs", names := [some "b"], sorts := some [name]}
    let test := fun n => ParametricDecode.Hypothesis.absent (S := TypeExpr) n (.fvar "x")
    Captures.resolveNames [] ["b", "x"] [] body (test "b") = test "b" ∧
    Captures.resolveNames [] ["x"] [] body (test "n") = test "n" ∧
    Captures.resolveNames [] ["x"] [] body (test "b") = test (Captures.binderName "xs" "b") := by
  refine ⟨?_,?_,?_⟩ <;> kernel_reflexivity

/-- An undeclared name that refers to the binder instead uses its slot. -/
theorem tested_binder :
    Captures.premise [] (Captures.slotted [some "b"])
        (.absent (Captures.binderName "xs" "b") (.fvar "x")) =
      .ok (.absent (DependentJudgments.scopeSlot 0) (.fvar "x")) := by
  rw [Captures.premise, Captures.binder_name]
  kernel_reflexivity

/-- An answer computed at each member has to keep the binder of
the test, even when an exclusion tries to remove that binder. -/
theorem excluded_reply :
    readMembers [("y",term)] [.each "xs" "x" (step (.fvar "x") (.fvar "y")),
      .absent (Captures.binderName "" "b") (.fvar "y")] = none := by
  simp only [readMembers,Captures.read,List.filterMap_cons,List.filter_cons,
    Captures.own,Captures.binder_name]
  kernel_reflexivity

/-- Each member of the bag `xs` moves to each member of the bag `ys`. -/
def pairwise (left : Pattern) : Movements.Movement :=
  ⟨"Rule",[("xs",.collection .hashBag term),("ys",.collection .hashBag term)],
    [.each "xs" "a" (.each "ys" "b" (step (.fvar "a") (.fvar "b")))],false,left,ok⟩

/-- The premises, with every formal applied to its binders. -/
def opened (m : Movements.Movement) : Option (List (ParametricDecode.Hypothesis TypeExpr)) :=
  let seen := Captures.places language m []
  (m.context.mapM fun (x,t) => Captures.telescope m.label [] seen x t).toOption.bind fun env =>
    (Captures.premises (env.filterMap id) [] m.premises).toOption

/-- The inner test stays below the binder of the outer one. So both members
speak of the same `x`. -/
theorem one_binder :
    opened (pairwise (lam "x" (pair (bag "xs") (bag "ys")))) =
      some [.fresh (DependentJudgments.scopeSlot 0) name
        [.each "xs" "a" (.each "ys" "b" (step (.fvar "a") (.fvar "b")))]] := by
  kernel_reflexivity

/-- The inner collection takes the binders on which it depends. Here that is
only the outer one of the two. -/
theorem outer_binder :
    opened (pairwise (lam "x" (pair (bag "ys") (lam "y" (bag "xs"))))) =
      some [.fresh (DependentJudgments.scopeSlot 1) name [.fresh (DependentJudgments.scopeSlot 0) name
        [.each "xs" "a" (.each (DependentJudgments.Motion.LocalReplies.atSlots "ys" [1]) "b"
          (step (.fvar "a") (.fvar "b")))]]] := by
  kernel_reflexivity

/-- A test at the root opens the body of the test inside it. -/
theorem outer_test_at_the_root :
    opened (pairwise (pair (bag "xs") (lam "x" (bag "ys")))) =
      some [.each "xs" "a" (.fresh (DependentJudgments.scopeSlot 0) name
        [.each "ys" "b" (step (.fvar "a") (.fvar "b"))])] := by
  kernel_reflexivity

/-! ### Names without a declaration -/

def readings (m : Movements.Movement) : List (List (String × TypeExpr)) :=
  (Ordinary.openings language m).filterMap fun m =>
    (Ordinary.fill language [] [] m).toOption.map (·.context)

/-- A bare side has the sort of the other side. If that is bare as well, there
is one reading for each sort, and a step stays inside the sort. -/
theorem bare_sides :
    readings (rule [] [] ok (.fvar "y")) = [[("y",term)]] ∧
    readings (rule [] [] (.fvar "x") (.fvar "x")) = [[("x",name)],[("x",term)]] ∧
    readings (rule [] [] (.fvar "x") (.fvar "y")) =
      [[("x",name),("y",name)],[("x",term),("y",term)]] := by
  decide +kernel

/-- An equation between two bare names has no reading. -/
theorem bare_equation :
    readings ⟨"Rule",[],[],true,.fvar "x",.fvar "y"⟩ = [] ∧
    readings ⟨"Rule",[],[],true,.fvar "x",.fvar "x"⟩ = [[("x",name)],[("x",term)]] := by
  constructor
  · have one : Ordinary.openings language ⟨"Rule",[],[],true,.fvar "x",.fvar "y"⟩ =
        [⟨"Rule",[],[],true,.fvar "x",.fvar "y"⟩] := by kernel_reflexivity
    simp only [readings, one, List.filterMap_cons, List.filterMap_nil, Ordinary.fill,
      ParametricInputs.ordinary, ParametricReplacements.operands, ite_true,
      ParametricReplacements.results, Option.toList_none, List.flatMap_nil, List.nil_append,
      List.append_nil, List.any_cons, List.any_nil, ParametricInputs.applied]
    decide +kernel
  · decide +kernel

def absent (p : Pattern) : ParametricDecode.Hypothesis TypeExpr := .absent "n" p

/-- The sorts that a rule without open ends gives to its names, if the
judgments in `declared` are known. -/
def sorts (m : Movements.Movement) (declared : List LogicRelationDecl := []) :
    Option (List (String × TypeExpr)) :=
  (Ordinary.fill language declared [] m).toOption.map (·.context)

/-- The kernel does not evaluate the recursion that finds the names of the
premises, so its equations are used first. -/
local macro "read_sorts" : tactic => `(tactic| (
  simp only [sorts,Ordinary.fill,ModuleGrammar.Movements.missing,List.flatMap_cons,List.flatMap_nil,
    ModuleGrammar.Movements.inPremise,rule,step,absent,ok,var,pair,lam,
    ParametricInputs.ordinary, ParametricReplacements.operands, ParametricReplacements.terms,
    ParametricReplacements.results, ite_true, Bool.false_eq_true, ite_false, Option.toList_none, List.nil_append,
    List.cons_append, List.append_nil, List.any_cons, List.any_nil,
    ParametricInputs.applied]
  decide +kernel))

/-- The term of an exclusion has sorted fields like every other term. An
exclusion of which the name is the whole term says nothing about the sort,
and two fields of different sorts refuse the rule. -/
theorem excluded_field :
    sorts (rule [] [absent (pair ok (var (.fvar "m")))] ok ok) = some [("m",name)] ∧
    sorts (rule [] [absent (.fvar "m")] ok ok) = none ∧
    sorts (rule [] [absent (var (.fvar "m")),absent (lam "z" (.fvar "m"))] ok ok) = none := by
  refine ⟨?_,?_,?_⟩ <;> read_sorts

/-- If only an exclusion gives the sort of a side, the step can change the
sort. The other side has it too if it is a name that stands nowhere else. -/
theorem excluded_side :
    sorts (rule [] [absent (var (.fvar "x"))] (.fvar "x") ok) = some [("x",name)] ∧
    sorts (rule [] [absent (var (.fvar "x"))] ok (.fvar "x")) = some [("x",name)] ∧
    sorts (rule [] [absent (var (.fvar "x"))] (.fvar "x") (.fvar "y")) =
      some [("x",name),("y",name)] := by
  refine ⟨?_,?_,?_⟩ <;> read_sorts

/-- The term of an exclusion in a test on members can speak of the member. -/
theorem excluded_member :
    sorts (rule [] [.each "xs" "x" (absent (pair (.fvar "x") (.fvar "y")))] (bag "xs") ok) =
      some [("xs",.collection .hashBag term),("y",term)] := by
  read_sorts

/-- A premise can give the sort of an equation between two names, but the end
of a step does not. -/
theorem equated_names :
    let equation := fun premises => (⟨"Rule",[],premises,true,.fvar "x",.fvar "y"⟩ : Movements.Movement)
    let ask := .call ⟨"ask",[.fvar "y"]⟩
    sorts (equation [absent (var (.fvar "x"))]) = some [("x",name),("y",name)] ∧
    sorts (equation [ask,step (.fvar "x") ok]) [⟨"ask",[term]⟩] = some [("x",term),("y",term)] ∧
    sorts (equation [step (.fvar "x") ok]) = none ∧
    sorts (equation [step (.fvar "x") (.fvar "y")]) = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> read_sorts

/-- A step can change the sort, so an undeclared name at the end of a premise
has one reading for each sort, unless a field of a constructor names it too. -/
theorem open_end :
    let premise := step (.fvar "p") (.fvar "s")
    let readings := fun right => (Ordinary.openings language (rule ["p"] [premise] ok right)).map
      (·.context)
    readings ok = [[("p",term),("s",name)],[("p",term),("s",term)]] ∧
      readings (var (.fvar "s")) = [[("p",term)]] := by
  decide +kernel

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.SlotExamples
