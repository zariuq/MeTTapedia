module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationJoint
meta import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationConversion

/-! # Two vector operations and one contextual operand

Both constructors take vectors of the same element sort and return
the same sort. The first equation tests every element of a remainder.
The second supplies an argument under a binder. Its selected head is
part of the argument itself and can affect the result. The last two
write a computed argument with the supplying side on the left and on
the right, respectively.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Controls

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ScopedEquationExecution (Orientation orientedRule)
open AuthoredCompilation (Family)

def item := TypeExpr.base "Item"
def vector := TypeExpr.collection .vec item

def op (style : CollectionRepresentation) (name : String) : GrammarRule where
  label := name
  category := "Item"
  params := [.simple "items" vector]
  syntaxPattern := [.nonTerminal "items"]
  collectionRepresentation := style

def atom (name : String) : GrammarRule where
  label := name
  category := "Item"
  params := []
  syntaxPattern := []

def constructors (style : CollectionRepresentation) :=
  [op style "Red",op style "Blue",atom "A",atom "B"]

def literal : Pattern := .collection .vec [] (some "seq")

def guarded : Equation :=
  ⟨"Change",[("seq",vector)],[.forAll "seq" "x" (.relationQuery "ok" [.fvar "x"])],
    literal,literal,some ⟨[("seq",[])],[⟨"seq",.left,[0],[]⟩,⟨"seq",.right,[0],[]⟩]⟩⟩

def nested (p : Pattern) := Pattern.lambda none (.collection .vec [p] none)
def formal (site : RulePatternSite) (path : List Nat) (arg : Pattern) : MetavariableOccurrence :=
  ⟨"f",site,path,[arg]⟩

def contextual : Equation :=
  ⟨"Scope",[("f",item)],[],nested (.fvar "f"),nested (.fvar "f"),
   some ⟨[("f",[item])],[formal .left [0,0] (.bvar 0),
     formal .right [0,0] (.collection .vec [.bvar 0] none)]⟩⟩

def call (input : Pattern) := Pattern.apply Pattern.evalHead [.fvar "f",input]

def block (name : String) (fields : List Pattern) :=
  Pattern.lambda (some name) (.collection .vec fields none)

/-- The member x is an operand of the second application of f. -/
def supplied : Equation :=
  ⟨"Supply",[("f",.arrow item item),("x",item)],[],
    block "bound" [call (.fvar "bound"),.fvar "x"],
    block "bound" [call (.collection .vec [.fvar "x"] none)],none⟩

def received := {EquationFormation.inOrder .reverse supplied with name := "Receive"}

def changed : Equation :=
  {guarded with
    left := .apply "Red" [literal]
    right := .apply "Blue" [literal]
    bindings := some ⟨[("seq",[])],[⟨"seq",.left,[0,0],[]⟩,⟨"seq",.right,[0,0],[]⟩]⟩}

def document : Document :=
  let blocks : List Block := [.types [.plain "Item"],.terms (constructors .bare) ["Red","Blue"],
    .equations [guarded,contextual,supplied,received,{changed with name := "Recolor"}]]
  Document.mk ⟨[],"Variants",[⟨"Choices",[],.extend none blocks⟩],some (["Choices"],[])⟩ []

def family : Except String Family := do
  let some e := ModuleGrammar.Entry.choose ⟨[],document⟩ .nominal | throw "no entry"
  Family.read e [⟨"ok",[item]⟩]

def a := Pattern.apply "A" []
def b := Pattern.apply "B" []
def data (name : String) (values : List Pattern) :=
  Pattern.apply name [.collection .vec values none]

def env : Engine.RelationEnv := ⟨fun rel xs => if rel == "ok" && xs == [a] then [xs] else []⟩

def notation_ := LanguageDef.Source.ofRows "Choices" [.plain "Item"] (constructors .bare) [] []
def grammar (q : Equation) := LanguageDef.Source.ofRows "Choices" [.plain "Item"] (constructors .wrapped) [q] []

abbrev red : CollectionViews.Choice notation_ := some ⟨0,by decide⟩
abbrev blue : CollectionViews.Choice notation_ := some ⟨1,by decide⟩

def start := Pattern.lambda (some "a") (data "Red" [.bvar 0])
def finish (name : String) := Pattern.lambda none (data "Blue" [data name [.bvar 0]])

def supplying := Pattern.lambda (some "u") (data "Red" [.bvar 0,a])
def receiving := Pattern.lambda (some "bound") (data "Blue" [data "Red" [a]])

def applyLaw (l : LanguageDef.Source) (q : Equation) (dir : Orientation) (x : Pattern) :=
  ConditionalSearch.outputs (RelationReads.image env l) [] ScopedSearch.unchanged 1 0 x
    (EquationFormation.atSide q dir)

def chosen (name : String) : Equation :=
  {contextual with
    left := .lambda none (data "Red" [.fvar "f"])
    right := .lambda none (data "Blue" [.fvar "f"])
    bindings := some ⟨[("f",[item])],[formal .left [0,0,0] (.bvar 0),
      formal .right [0,0,0] (data name [.bvar 0])]⟩}

/-- Inspect the actual family issued by the module reader. A repeated
visit can choose a different operand at the very same ordinal. -/
def inspect : Except String Bool := do
  let f ← family
  let vs := table f.source.literals f.reading 0
  let names (v : f.LawVisit) := v.offer.annotations.collections.map fun x =>
    x.map fun i => (f.source.literals.terms.get i).label
  let find (i : Nat) (labels : List (Option String)) :=
    vs.find? fun v => v.offer.position.val == i && names v == labels
  let some same := find 0 [some "Red",some "Red"] | throw "missing quantified reading"
  let some g := find 4 [none,none] | throw "missing explicit change of constructor"
  let some r := find 1 [some "Red",some "Blue",some "Red"] | throw "missing Red operand"
  let some u := find 1 [some "Red",some "Blue",some "Blue"] | throw "missing Blue operand"
  let some up := find 2 [some "Red",some "Blue",some "Red"] | throw "missing supplied argument"
  let some down := find 3 [some "Blue",some "Red",some "Red"] | throw "missing reverse supply"
  let applyAt (v : f.LawVisit) := applyLaw f.signature v.law
  let installed (v : f.LawVisit) (q : Equation) := v.law == {q with name := v.source.name}
  let replay := accept f.source.literals f.reading
  let incorrect := {r.offer.annotations with collections := r.offer.annotations.collections.take 2 ++ [none]}
  let localLaws : Tables f.source.literals f.reading := ⟨[r,u,r],[]⟩
  let outputs := (localLaws.readings env 0 start 1).map (fun h => (names h.1,h.2))
  let row (v : f.LawVisit) (n : String) := (names v,Orientation.forward,finish n)
  let indices := List.replicate 3 0 ++ [1,2,3].flatMap (List.replicate 10) ++ [4]
  return vs.map (·.offer.position.val) == indices &&
    outputs == [row r "Red",row u "Blue",row r "Red"] &&
    installed g changed && installed r (chosen "Red") && installed u (chosen "Blue") &&
    (find 0 [some "Red",none]).isNone &&
    (find 0 [some "Red",some "Blue"]).isNone &&
    applyAt same .forward (data "Red" [a,a]) == [data "Red" [a,a]] &&
    (replay r.offer).isSome && (replay u.offer).isSome &&
    (replay {r.offer with annotations := incorrect}).isNone &&
    (replay {r.offer with arguments := []}).isNone &&
    applyAt g .forward (data "Red" [a,a]) == [data "Blue" [a,a]] &&
    applyAt g .reverse (data "Blue" [a]) == [data "Red" [a]] &&
    (applyAt g .forward (data "Red" [a,b])).isEmpty &&
    (applyAt g .reverse (data "Red" [a])).isEmpty &&
    applyAt r .forward start == [finish "Red"] && applyAt u .forward start == [finish "Blue"] &&
    (applyAt r .reverse (finish "Red")).isEmpty &&
    up.first == .forward && down.first == .reverse &&
    installed down (EquationFormation.inOrder .reverse up.law) &&
    (EquationFormation.tests (down.compiled.atSide .forward)).isNone &&
    (EquationFormation.tests (down.compiled.atSide .reverse)).isSome &&
    (replay down.offer).isSome &&
    applyAt up .forward supplying == [receiving] && applyAt down .reverse supplying == [receiving] &&
    (applyAt up .reverse receiving).isEmpty && (applyAt down .forward receiving).isEmpty

#guard inspect.toOption == some true

/-- The third selection is the actual argument, after both endpoints.
Both too few and too many selections are rejected. -/
theorem operands :
    (resolve notation_ (grammar contextual) contextual [red,blue,red]).toOption = some (chosen "Red") ∧
    (resolve notation_ (grammar contextual) contextual [red,blue,blue]).toOption = some (chosen "Blue") ∧
    (resolve notation_ (grammar contextual) contextual [red,blue]).toOption = none ∧
    (resolve notation_ (grammar contextual) contextual [red,blue,red,blue]).toOption = none := by
  decide +kernel

/-- The order on the occurrence list is the order recovered by reading
from the right. The executable equation still has its written endpoints. -/
def fromRight : Equation :=
  ⟨received.name,[("f",item),("x",item)],[],
    block "bound" [.fvar "f"],block "bound" [.fvar "f",.fvar "x"],
    some ⟨[("f",[item])],[formal .right [0,0] (.bvar 0),
      formal .left [0,0] (.collection .vec [.fvar "x"] none)]⟩⟩

theorem reverse_supply :
    let read := (resolve notation_ (grammar fromRight) fromRight [blue,red,red]).toOption
    (ContextualApplications.lowerEquation (CoreReduction.bindNamesEquation received)).toOption =
      some fromRight ∧
    (DeclaredApplications.prepare (orientedRule fromRight .forward)).isOk = false ∧
    CollectionViews.sortSide fromRight = .reverse ∧
    read.map (fun q => applyLaw (grammar q) q .reverse supplying) = some [receiving] ∧
    read.map (fun q => applyLaw (grammar q) q .forward receiving) = some [] := by
  decide +kernel

/-- The assigned argument is well scoped as a raw value. A binder
named x would capture that argument when its application is read back. -/
theorem shadowed_operand :
    let hidden := {fromRight with left := block "x" [.fvar "f"]}
    (DeclaredApplications.prepare (orientedRule hidden .reverse)).isOk ∧
    (resolve notation_ (grammar hidden) hidden [blue,red,red]).toOption = none := by
  decide +kernel

theorem reversed_address :
    let source := orientedRule contextual .reverse
    let dest := orientedRule (chosen "Red") .reverse
    let old := formal .left [0,0] (data "Red" [.bvar 0])
    let actual := formal .left [0,0,0] (data "Red" [.bvar 0])
    ResolvedCollections.move source dest old = some actual ∧
      ResolvedCollections.move dest source actual = some old ∧
      RuleBinding.occurrenceDepthAtSite? dest actual.site actual.path = some 1 := by
  decide +kernel

theorem actual_argument :
    applyLaw (grammar (chosen "Red")) (chosen "Red") .forward start = [finish "Red"] ∧
    applyLaw (grammar (chosen "Blue")) (chosen "Blue") .forward start = [finish "Blue"] ∧
    finish "Red" ≠ finish "Blue" := by
  decide +kernel

theorem both_matchers :
    (resolve notation_ (grammar guarded) guarded [red,blue]).toOption = some changed ∧
    applyLaw (grammar changed) changed .forward (data "Red" [a,a]) = [data "Blue" [a,a]] ∧
    applyLaw (grammar changed) changed .reverse (data "Blue" [a]) = [data "Red" [a]] ∧
    applyLaw (grammar changed) changed .reverse (data "Red" [a]) = [] := by
  decide +kernel

/-- The second element is checked, even if the first one passed. No
choice of conversion can supply a missing result of the query on B. -/
theorem rejected_member (T : Setoid Pattern) (t : Pattern) :
    ¬ EquationClosure.Instance .schematic env (grammar changed) T changed .forward 0 (data "Red" [a,b]) t := by
  let bs : Match.Bindings := [("seq",.collection .vec [a,b] none)]
  let body := Premise.relationQuery "ok" [.fvar "x"]
  let f := Inputs.schematic.start (orientedRule changed .forward)
  have read : EquationClosure.ordinary .schematic (orientedRule changed .forward).left
      (data "Red" [a,b]) = [bs] := by decide +kernel
  have empty : Guard.provided (.some (Inputs.schematic.localSites f "seq" "x" body))
      env (grammar changed) (bindParameter bs "x" b) "ok" [.fvar "x"] = [] := by decide +kernel
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_left (by decide +kernel),read]
  rintro ⟨_,initial,hit,ws,final,tests,_⟩
  obtain rfl := List.mem_singleton.mp hit
  change Inputs.PremisesValid .schematic env (grammar changed) f bs
    [.forAll "seq" "x" body] ws final (.equational T) at tests
  cases tests with
  | equationalCons head _ =>
    cases head with
    | equationalStep impossible => contradiction
    | equationalForAll captured checks =>
      have exact_ : bs.lookup "seq" = some (.collection .vec [a,b] none) := by decide +kernel
      cases exact_.symm.trans captured
      cases checks with
      | equationalCons _ tail =>
        cases tail with
        | equationalCons second _ =>
          dsimp only [body] at second empty
          cases second with
          | equationalStep impossible => contradiction
          | equationalQuery query =>
            obtain ⟨_,member,_⟩ := query
            rw [Inputs.scope,empty] at member
            contradiction

/-- Matching the reverse side would have to invert a non-variable
operand. This failure does not invalidate reverse travel in equality. -/
theorem no_reverse_match (T : Setoid Pattern) (t : Pattern) :
    ¬ EquationClosure.Instance .schematic env (grammar (chosen "Red")) T
      (chosen "Red") .reverse 0 (finish "Red") t := by
  let r := orientedRule (chosen "Red") .reverse
  let spec := ScopedEquationExecution.exchangeBindings
    ⟨[("f",[item])],[formal .left [0,0,0] (.bvar 0),formal .right [0,0,0] (data "Red" [.bvar 0])]⟩
  have absent : EquationClosure.captures .schematic r spec 0 (finish "Red") = [] := by decide +kernel
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_right (by decide +kernel),ite_eq_right (by decide +kernel)]
  rintro ⟨d,h,_,_,_,captured,matched,_⟩
  obtain rfl := Option.some.inj (show some spec = some d from h)
  rw [absent] at matched
  contradiction

theorem reverse_conversion :
    ConditionalExecution.conversion (ConditionalClosure.compile .schematic env (grammar (chosen "Red")))
      (finish "Red") start := by
  let q := chosen "Red"
  let l := grammar q
  have valid : EquationClosure.Instance .schematic env l ⊥ q .forward 0 start (finish "Red") := by
    apply (ConditionalExecution.fires_iff _ _ _ _ _ _ _ _ _).mp
    rw [← EquationFirings.atSide_declareWith]
    apply (ConditionalSearch.outputs_exact ScopedSearch.unchanged_exact
      (RelationReads.image env l) [] 0 start _).sound 1
    change finish "Red" ∈ applyLaw (grammar (chosen "Red")) (chosen "Red") .forward start
    rw [actual_argument.1]
    exact List.mem_cons_self
  have established : EquationClosure.Instance .schematic env l (equivalentSetoid env l)
      q .forward 0 start (finish "Red") :=
    (EquationClosure.instance_reads .schematic env l valid).weaken (fun _ _ h => ⟨0,h⟩)
  apply (ConditionalExecution.conversion_iff _ _ _ _ _).mpr
  change (equivalentSetoid env l).r _ _
  rw [← equivalent_fixed]
  exact .symm _ _ (.rel _ _ (.apply .hole (.inr ⟨q,List.mem_cons_self,.forward,0,established⟩)))

#print axioms reverse_supply
#print axioms shadowed_operand
#print axioms operands
#print axioms both_matchers
#print axioms rejected_member
#print axioms no_reverse_match
#print axioms reverse_conversion

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Controls
