module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseShared
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseSearch
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationControls
meta import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseSearch
meta import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseJoint
meta import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationControls

/-! # Assignment-sensitive equation controls

The supplier returns two alternatives for one local variable. They
have different sorts but lead to identical endpoints. A second guard
requires conversion of a supplied tuple. A third uses a rewrite on
the variable of an opened local binder. A scoped equation has an
explicit substitution whose domain is hidden by the exterior sorts.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use.Examples

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open ScopedEquationExecution (Orientation orientedRule)
open ResolvedEquations.Controls

def outside := Pattern.apply "O" []

def pick : Equation :=
  ⟨"Choose",[("y",item)],[.relationQuery "pick" [.fvar "y"]],a,b,
   some ⟨[("y",[])],[⟨"y",.premise 0 0 0,[],[]⟩]⟩⟩

def gate : Equation :=
  ⟨"Gate",[],[.relationQuery "pair" [a]],a,b,some ⟨[],[]⟩⟩

def aliasLaw : Equation := ⟨"Alias",[],[],b,a,some ⟨[],[]⟩⟩

def localLaw : Equation :=
  ⟨"Apply",[],[.scopedStep ⟨[item],item,.bvar 0,a⟩],a,b,some ⟨[],[]⟩⟩

def consume : RewriteRule :=
  ⟨"Consume",[("z",item)],[],.fvar "z",a,some ⟨[("z",[])],[⟨"z",.left,[],[]⟩]⟩⟩

def hide (p : Pattern) := Pattern.subst a p

def hidden : Equation :=
  ⟨"Hidden",[("y",item)],[],hide (.fvar "y"),b,
   some ⟨[("y",[])],[⟨"y",.left,[1],[]⟩]⟩⟩

def language :=
  LanguageDef.Source.ofRows "Sorts" [.plain "Item",.plain "Other"]
    [atom "A",atom "B",{atom "O" with category := "Other"}] [pick,gate,aliasLaw,localLaw,hidden] [consume]

def service : Engine.RelationEnv :=
  ⟨fun name _ => if name == "pick" then [[outside],[a]] else if name == "pair" then [[b]] else []⟩

def reading := (TypedOccurrenceReader.read language
  [⟨"pick",[item]⟩,⟨"pair",[item]⟩]).toOption.get (by decide +kernel)

def arg := ((ParametricImports.ordinarySort (ParametricDecode.heads reading.source.families)
  item).toOption).get (by decide +kernel)

def row := (accept language reading ⟨⟨4,by decide⟩,{},[arg]⟩).get (by decide +kernel)

def receiptOf (p : Pattern) : Receipt :=
  let cap : ScopedRuleMatching.Assignment := [("y",⟨[],0,p⟩)]
  .declared cap [("y",p)] cap

abbrev judge := HasType language .empty
def inspect := OpenTypingSearch.typed language .empty

def unchecked (p : Pattern) :=
  runWith (finish service language ScopedSearch.unchanged ScopedSearch.unchanged_exact [a,b])
    0 (hide p) b (EquationFirings.orient hidden .forward .schematic) (receiptOf p)

private theorem checked_at {p : Pattern} (yes : (unchecked p).run 1) :
    InstanceAt (conditions service language ⊥) hidden .forward 0 (hide p) b (receiptOf p) :=
  (matching_iff (condition_tests service language ⊥) hidden .forward 0 (hide p) b (receiptOf p)).mpr
    ((unchecked p).sound 1 yes)

theorem row_eq : row.law = hidden := by decide +kernel

/-- Both exterior terms have sort Item. The raw matcher succeeds,
capturing an object of sort Other as the formal y. -/
theorem mixed :
    judge [] (hide outside) item ∧ judge [] b item ∧
    InstanceAt (conditions service language ⊥) hidden .forward 0 (hide outside) b (receiptOf outside) := by
  exact ⟨.subst ((inspect [.base "Other"] a item).sound 0 (by decide +kernel))
      ((inspect [] outside (.base "Other")).sound 0 (by decide +kernel)),
    (inspect [] b item).sound 0 (by decide +kernel),checked_at (p := outside) (by decide +kernel)⟩

private theorem recovered :
    formation row .forward = .ok ⟨item,item,[("y",[],item)],[]⟩ := by
  have found : (formation row .forward).toOption = some ⟨item,item,[("y",[],item)],[]⟩ := by
    decide +kernel
  cases h : formation row .forward <;> simp [h,Except.toOption] at found
  exact congrArg Except.ok found

theorem accepted :
    Instance row .forward judge [] (hide a) b (receiptOf a) service language ⊥ := by
  unfold Instance Source
  rw [row_eq]
  exact ⟨_,recovered,⟨.subst ((inspect [item] a item).sound 0 (by decide +kernel))
    ((inspect [] a item).sound 0 (by decide +kernel)),mixed.2.1,
    (substitutions [] inspect [("y",[],item)] (receiptOf a)).sound 0 (by decide +kernel),
    (TypedOccurrences.residualTest inspect [] (receiptOf a).output [("y",[],item)]).sound 0
      (by decide +kernel)⟩,
    checked_at (p := a) (by decide +kernel)⟩

/-- No equality can repair the incorrect sort of the stored value. -/
theorem rejected (T : Setoid Pattern) :
    ¬ Instance row .forward judge [] (hide outside) b (receiptOf outside) service language T := by
  rintro ⟨f,computed,ok,_⟩
  have known := ((formation_iff row .forward _).mp recovered).2.2.1
  obtain ⟨ctx,Δ,u,read,declared,typed⟩ :=
    Formed.value row .forward judge [] (hide outside) b (receiptOf outside) ⟨f,computed,ok⟩
      (x := "y") (u := outside) (by decide +kernel)
  cases Except.ok.inj (read.symm.trans known)
  simp only [List.mem_singleton,Prod.mk.injEq,true_and] at declared
  obtain ⟨rfl,rfl⟩ := declared
  obtain ⟨n,later⟩ := (inspect [] outside item).complete typed
  exact Bool.false_ne_true (later n le_rfl)

private theorem identified : (equivalentSetoid service language).r b a := by
  have law : EquationClosure.Instance .schematic service language (equivalentSetoid service language)
      aliasLaw .forward 0 b a := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],by decide +kernel,[],[],.equationalNil _,by decide +kernel⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨aliasLaw,by decide +kernel,.forward,0,law⟩))

/-- The provider sees A and responds with B. The Alias equation lets
the matcher inspect A in its place. The original tuple does not match. -/
theorem needs_conversion :
    InstanceAt (conditions service language (equivalentSetoid service language))
      gate .forward 0 a b (.rule [] []) ∧
    ¬ InstanceAt (conditions service language ⊥) gate .forward 0 a b (.rule [] []) := by
  constructor
  · unfold InstanceAt
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    refine ⟨by decide +kernel,⟨[.base []],.equationalCons (.equationalQuery ?_) (.equationalNil _)⟩,
      by decide +kernel⟩
    exact ⟨[b],by decide +kernel,[a],.cons identified .nil,[],by decide +kernel,by decide +kernel⟩
  · intro possible
    obtain ⟨ws,guarded⟩ := possible.guards.1
    have read := premisesValid_presentation_of_equational (fun _ _ => Iff.rfl) ws guarded
    have absent : Guard.observe (some (frame gate .forward)) service language []
        (.relationQuery "pair" [a]) = [] := by decide +kernel
    change Inputs.PremisesValid .schematic service language (frame gate .forward)
      [] [.relationQuery "pair" [a]] ws [] at read
    cases read with
    | cons head _ =>
      cases head with
      | base _ member => rw [Inputs.scope,absent] at member; contradiction
      | step ends => contradiction

def guardAnswers : Except String Bool := do
  let B := level language reading 0
  let some choice := B.equations[0]? | throw "no choice"
  let some tests := EquationFormation.tests (choice.compiled.atSide .forward) | throw "no tests"
  let replies := ConditionalSearch.finish (RelationReads.image service B.language) [a,b]
    ScopedSearch.unchanged 1 tests []
  let checkAt (last : Bindings) :=
    let d := Receipt.rule [] last
    ((replayAt choice .forward inspect [] a b d service B.language
      ScopedSearch.unchanged ScopedSearch.unchanged_exact).run 1,
      (replayDirect choice .forward [] a b d service B.rules [.base last] [] inspect).run 1)
  let small : Tables language reading := ⟨[choice,choice],[]⟩
  let typed := (Use.readings inspect service [] a small 1).map Prod.snd
  let kept := (Orientation.forward,Receipt.rule [] [("y",a)],b)
  let changed := (Use.readings inspect service [] a B 2).any fun z =>
    z.1.offer.position.val == 1 && z.2 == (Orientation.forward,Receipt.rule [] [],b)
  return replies == [[("y",outside)],[("y",a)]] && replies.map checkAt == [(false,false),(true,true)] &&
    (small.readings service 0 a 1).map (·.2.2) == [b,b,b,b] && typed == [kept,kept] && changed

#guard guardAnswers.toOption == some true

def localWitness : List Witness := [.premiseStep (.rule 0 [("z",.bvar 0)] []) a [] []]

def localCall : Except String Bool := do
  let B := level language reading 0
  let some i := (List.finRange B.language.rewrites.length).head? | throw "no rewrite"
  let some v := B.equations[3]? | throw "no local law"
  let checkAt ws ids := (replayDirect v .forward [] a b (.rule [] []) service B.rules ws ids inspect).run 1
  return checkAt localWitness [i] && !(checkAt localWitness []) &&
    !(checkAt [.premiseStep (.rule 0 [("z",.bvar 1)] []) a [] []] [i])

#guard localCall.toOption == some true

/-- Quantified members, scoped captures and an operand computed by
the right endpoint use the same local checker. -/
def familyChecks : Except String Bool := do
  let f ← family
  let vs := table f.source.literals f.reading 0
  let names (v : f.LawVisit) := v.offer.annotations.collections.map fun x =>
    x.map fun i => (f.source.literals.terms.get i).label
  let find (i : Nat) (labels : List (Option String)) :=
    vs.find? fun v => v.offer.position.val == i && names v == labels
  let some q := find 4 [none,none] | throw "no explicit quantified law"
  if (find 0 [some "Red",some "Blue"]).isSome then throw "an implicit update changed its constructor"
  let some r := find 1 [some "Red",some "Blue",some "Red"] | throw "no contextual law"
  let some down := find 3 [some "Blue",some "Red",some "Red"] | throw "no reverse supply"
  let B : Tables f.source.literals f.reading := ⟨[q,r,down],[]⟩
  let checkAt (v : f.LawVisit) side Γ s t d ws :=
    (replayDirect v side Γ s t d env B.rules ws [] (OpenTypingSearch.typed f.signature .empty)).run 1
  let bs : Bindings := [("seq",.collection .vec [a,a] none)]
  let one := Witness.base (bindParameter bs "x" a)
  let each ws := checkAt q .forward [] (data "Red" [a,a]) (data "Blue" [a,a]) (.rule bs bs) [.forAll ws]
  let startAt (name : String) := Pattern.lambda none (data name [.bvar 1])
  let under Γ n :=
    let xs : ScopedRuleMatching.Assignment := [("f",⟨[item],n,.bvar 1⟩)]
    checkAt r .forward Γ (startAt "Red") (startAt "Blue") (.declared xs [("f",.bvar 1)] xs) []
  let operands : Bindings := [("x",a),("f",.bvar 0)]
  return each [one,one] && !(each [one]) && under [item] 1 && !(under [] 1) && !(under [item] 0) &&
    checkAt down .reverse [] supplying receiving (.rule operands operands) [] &&
    !(checkAt down .forward [] supplying receiving (.rule operands operands) [])

#guard familyChecks.toOption == some true

#print axioms needs_conversion
#print axioms mixed
#print axioms accepted
#print axioms rejected

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use.Examples
