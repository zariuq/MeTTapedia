module

public import Mettapedia.GSLT.Compilation.Correctness.RequestInputControls
public import Mettapedia.GSLT.Compilation.Correctness.ScopedContexts
public import Mettapedia.OSLF.MeTTaIL.PresentedAgreement

/-!
# Scoped requests and conditional laws on the same instruction vector

A returned occurrence may depend on the caller's binder but not on
a binder private to the reply. A law can use its contextual capture
at the other end without making the name available at the root.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedComputationControls

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open RequestInputControls

abbrev env := Engine.RelationEnv.empty

/-- Decomposition into contexts is arbitrary, including for the child
which returns a value under a binder. -/
theorem enclosing (select : Nat → Bool) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile env (exampleLanguage false))
      subject (proof false) (under yes) :=
  (ScopedContexts.fires_iff ..).mpr ((checkStep_eq_some_iff _ _ _).mp outer_recovered)

theorem no_capture (select : Nat → Bool) (t : Pattern) :
    ¬ ScopedContexts.fires .presentation select (ScopedContexts.compile env (exampleLanguage true))
      subject (proof true) t := by
  intro valid
  have accepted := (checkStep_eq_some_iff _ _ _).mpr ((ScopedContexts.fires_iff ..).mp valid)
  rw [private_declined] at accepted
  contradiction

theorem private_not_aligned : ¬ Fixed.Aligned (exampleLanguage true) (proof true) := by
  intro ok
  have clash := (Fixed.check env ok subject (by decide +kernel)).symm.trans equal_indices_do_not_identify_binders.2
  rw [show Inputs.schematic.checkStep env (exampleLanguage true) subject (proof true) = none
    from private_declined] at clash
  contradiction

def groundProof : Witness :=
  let known : Bindings := [("x",yes)]
  .rule 1 known [.premiseStep (.rule 2 [("z",yes)] []) (under yes) known known]

private theorem same : Fixed.SameDepths (captureSites consume) (Inputs.schematic.sites consume) := by
  intro x
  by_cases h : "x" = x <;>
    simp [Inputs.sites,dependencySites,Inputs.sitesOf,Inputs.inputSites,captureSites,captureSitesOf,
      consume,premiseSites,stepEndpoints,stepDepth,inPlaceDepth,echo,ask,under,
      Pattern.freeFvarNames,Pattern.freeFvarNamesList,captureDepth,captureDepthList,h]

private theorem stable : Fixed.Stable (Inputs.schematic.sites consume) 0 (under (.fvar "x")) (under yes) := by
  intro x d v h
  cases h with
  | argument m n c =>
    cases List.mem_singleton.mp m
    cases List.mem_singleton.mp n
    cases c with
    | under inner => cases inner; exact .inr (by decide +kernel)

theorem ground_aligned : Fixed.Aligned (exampleLanguage false) groundProof := by
  refine .rule (r := consume) (final := [("x", yes)]) (by decide +kernel) rfl (.inl ⟨rfl,by decide +kernel⟩) same
    (.cons (.step same rfl (by decide +kernel) stable (by decide +kernel)
      (by simp [Canonical.Values,yes,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList])
      (by simp [Canonical.Values,yes,Pattern.hasCanonicalBinderMetadata,Pattern.hasCanonicalBinderMetadataList])
      (by intro u h; exact Option.some.inj h ▸ (by decide +kernel)) ?_) .nil) (by intro spec h; cases h)
  exact .rule (r := produce false) (by decide +kernel) rfl (.inl ⟨rfl, by decide +kernel⟩) (fun _ => rfl) .nil (by intro spec h; cases h)

theorem ground_fires : StepValid env (exampleLanguage false) (ask yes) groundProof yes :=
  (Fixed.valid_iff env ground_aligned (by decide +kernel)).mp
    ((Inputs.checkStep_eq_some_iff .literal env _ groundProof).mp (by decide +kernel))

/-- A supplied request can be answered by a fixed-input table, with
alternative representatives available at every recursive call. -/
theorem listed_fires :
    StepValid env (exampleLanguage false) (ask yes) groundProof yes
      (.presented fun s => [s,yes]) := by
  apply (Fixed.Presented.valid_iff ground_aligned (by decide +kernel) ?_).mp
  · apply stepValid_of_checkPresentedStep groundProof
    decide +kernel
  · intro s clean t member
    rcases List.mem_cons.mp member with rfl | m
    · exact clean
    · cases List.mem_singleton.mp m
      decide +kernel

theorem ground_tabled : ∃ w, (w,yes) ∈ tabledSteps env (exampleLanguage false)
    (fun s => [s,yes]) 5 (ask yes) ∧ w.ruleIndex = some 1 := by
  apply tabledSteps_complete (witness := groundProof)
  · decide +kernel
  · apply stepValid_of_checkPresentedStep groundProof
    decide +kernel

theorem private_listing : ¬ Fixed.CanonicalPresentations (fun s => [s, .lambda (some "x") s]) :=
  fun claimed => (by decide +kernel : ¬ (Pattern.lambda (some "x") yes).hasCanonicalBinderMetadata)
    (claimed yes (by decide +kernel) _ (List.mem_cons_of_mem _ List.mem_cons_self))

#print axioms listed_fires
#print axioms Fixed.Presented.table_iff
#print axioms enclosing
#print axioms no_capture
#print axioms private_not_aligned
#print axioms ground_fires

namespace Law

def spec : RuleBindingSpec where
  dependencies := [("x",[.base "Term"])]
  occurrences := [⟨"x",.left,[0,0,0],[.bvar 0]⟩,⟨"x",.right,[0,0,0],[.bvar 0]⟩]

def wrap (c : String) (p : Pattern) := under (.apply c [p])
def request := Pattern.apply "Go" [.fvar "x"]
def gate : Equation where
  name := "Gate"
  typeContext := [("x",.base "Term")]
  premises := [.congruence request yes]
  left := wrap "F" (.fvar "x")
  right := wrap "G" (.fvar "x")
  bindings := some spec

def captured : ScopedRuleMatching.Assignment := [("x",⟨[.base "Term"],0,.bvar 0⟩)]

open ScopedEquationExecution (orientedRule)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (closedRoot)

theorem matched :
    let r := orientedRule gate .forward
    RuleBinding.admittedFor r spec = true ∧
    EquationClosure.captures .schematic r spec 0 (wrap "F" (.bvar 0)) = [captured] ∧
    ScopedRuleMatching.reduct? r spec 0 captured = some (wrap "G" (.bvar 0)) := by
  decide +kernel

/-- Even a child language proving every closed request cannot supply
a different value for the binder-dependent x. -/
theorem no_unrelated_input (e : Engine.RelationEnv) (lang : LanguageDef.Source) (T : Setoid Pattern)
    (t : Pattern) :
    ¬ EquationClosure.Instance .schematic e lang T gate .forward 0 (wrap "F" (.bvar 0)) t := by
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_right (by decide +kernel)]
  rintro ⟨decl,h,_,_,_,cap,hit,actual,completed,_⟩
  have eq : spec = decl := Option.some.inj h
  subst decl
  rw [matched.2.1,List.mem_singleton] at hit
  subst cap
  rw [ite_eq_right (by decide +kernel)] at completed
  obtain ⟨ws,final,valid,ok⟩ := completed
  have stops : ∀ answer, Inputs.schematic.request? (EquationClosure.guardFrame .schematic
      (orientedRule gate .forward) spec) (ScopedRuleMatching.bodies captured) 0 request answer = none := by
    intro answer
    rw [Inputs.request?, Fixed.supplied (by decide +kernel)]
    exact (by decide +kernel : Inputs.schematic.send (EquationClosure.guardFrame .schematic
      (orientedRule gate .forward) spec) (ScopedRuleMatching.bodies captured) 0 request = none)
  cases valid with
  | equationalCons head tail =>
    cases tail
    cases head with
    | equationalStep ends moved _ _ _ _ _ =>
      cases Option.some.inj ends
      change Inputs.schematic.request? _ _ 0 request final = _ at moved
      cases (stops final).symm.trans moved

theorem no_compiled_instance (e : Engine.RelationEnv) (lang : LanguageDef.Source) (T : Setoid Pattern)
    (t : Pattern) :
    ¬ ConditionalExecution.fires T (ScopedContexts.compile e lang).image 0 (wrap "F" (.bvar 0)) t
      (EquationFirings.orient gate .forward .schematic) :=
  fun hit => no_unrelated_input e lang T t
    ((ConditionalExecution.fires_iff T e lang .schematic gate .forward _ _ _).mp hit)

#print axioms matched
#print axioms no_unrelated_input
#print axioms no_compiled_instance

/-- The same law, now with the premise under its binder. -/
def opened : Equation :=
  { gate with
    premises := [.scopedStep ⟨[.base "Term"],.base "Term",request,yes⟩]
    bindings := some {spec with occurrences :=
      spec.occurrences ++ [⟨"x",.premise 0 0 0,[0],[.bvar 0]⟩]} }

def child : RewriteRule := ⟨"Child",[("x",.base "Term")],[],request,yes,none⟩
def lang := LanguageDef.Source.ofRows "ScopedLaw" [] [] [opened] [child]

/-- Both orientations exchange the same open term with the child. -/
theorem guarded (T : Setoid Pattern) (dir : ScopedEquationExecution.Orientation) :
    let a := if dir = .forward then "F" else "G"
    let b := if dir = .forward then "G" else "F"
    ConditionalExecution.fires T (ScopedContexts.compile env lang).image 0
      (wrap a (.bvar 0)) (wrap b (.bvar 0)) (EquationFirings.orient opened dir .schematic) := by
  apply (ConditionalExecution.fires_iff T env lang .schematic opened dir _ _ _).mpr
  let decl := (orientedRule opened dir).bindings.getD spec
  have sides :
      (orientedRule opened dir).bindings = some decl ∧
      RuleBinding.admittedFor (orientedRule opened dir) decl = true ∧
      captured ∈ EquationClosure.captures .schematic (orientedRule opened dir) decl 0
        (wrap (if dir = .forward then "F" else "G") (.bvar 0)) ∧
      ScopedRuleMatching.reduct? (orientedRule opened dir) decl 0 captured =
        some (wrap (if dir = .forward then "G" else "F") (.bvar 0)) := by
    cases dir <;> decide +kernel
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_right (by decide +kernel)]
  rw [EquationClosure.needsAssignment_static sides.1 sides.2.1, ite_eq_right (by decide)]
  refine ⟨decl, sides.1, sides.2.1, ?_, ?_, captured,sides.2.2.1,captured,?_,sides.2.2.2⟩
  · cases dir <;> decide +kernel
  · cases dir <;> decide +kernel
  · rw [ScopedEquationExecution.orientedRule_premises, ite_eq_right (by decide +kernel)]
    change ∃ ws final, Inputs.PremisesValid _ _ _ _ _ [_] ws final _ ∧ _ = _
    let proof := Witness.premiseStep (.rule 0 held []) yes [] held
    refine ⟨[proof],held,?_,?_⟩
    · apply premisesValid_equational_of_presentation
      apply (Inputs.checkPremises_eq_some_iff ..).mp
      cases dir <;> decide +kernel
    · cases dir <;> decide +kernel

#print axioms guarded

end Law

namespace Labels

def sort := TypeExpr.base "T"
def lam (x : String) (p : Pattern) := Pattern.apply "Bind" [.lambda (some x) p]
def ident (x : String) := lam x (.bvar 0)
def pair (x y : Pattern) := Pattern.apply "Pair" [x,y]
def diagonal (x : Pattern) := pair x x
def input := pair (ident "x") (ident "y")
def changed := pair (ident "x") (lam "y" yes)
def raw : Equation := ⟨"Diagonal",[("v",sort)],[],diagonal (.fvar "v"),yes,none⟩
def spec : RuleBindingSpec where
  dependencies := [("F",[sort])]
  occurrences := [⟨"F",.left,[0,0,0],[.bvar 0]⟩,⟨"F",.left,[1,0,0],[.bvar 0]⟩]
def closed : Equation :=
  ⟨"Closed",[("F",sort)],[],diagonal (lam "a" (.fvar "F")),yes,some spec⟩
def values : ScopedRuleMatching.Assignment := [("F",⟨[sort],0,ident "x"⟩)]
def opening := pair (lam "a" (ident "x")) (lam "b" (ident "y"))
def distinct := pair (lam "a" (ident "x")) (lam "b" (lam "y" (.bvar 1)))
def same := ScopedEquationExecution.orientedRule closed .forward
def language := LanguageDef.Source.ofRows "Labels" [] [] [raw,closed] []

/-- A second display spelling supplies neither a new variable nor a
reason to refuse. The structural reader really does miss both matches. -/
theorem ordinary :
    EquationClosure.ordinary .literal raw.left input = [] ∧
    EquationClosure.ordinary .schematic raw.left input = [[("v",ident "x")]] ∧
    EquationClosure.ordinary .schematic raw.left changed = [] := by decide +kernel

theorem declared :
    EquationClosure.captures .literal same spec 0 opening = [] ∧
    EquationClosure.captures .schematic same spec 0 opening = [values] ∧
    EquationClosure.captures .schematic same spec 0 distinct = [] := by decide +kernel

theorem ordinary_fires (T : Setoid Pattern) :
    ConditionalExecution.fires T (ScopedContexts.compile env language).image 0
      input yes (EquationFirings.orient raw .forward .schematic) := by
  apply (ConditionalExecution.fires_iff T env language .schematic raw .forward _ _ _).mpr
  change _ ∧ ∃ b ∈ EquationClosure.ordinary .schematic raw.left input, _
  exact ⟨by decide +kernel,_,List.mem_singleton.mpr rfl,[],_,.equationalNil _,by decide +kernel⟩

theorem declared_fires (T : Setoid Pattern) :
    ConditionalExecution.fires T (ScopedContexts.compile env language).image 0
      opening yes (EquationFirings.orient closed .forward .schematic) := by
  apply (ConditionalExecution.fires_iff T env language .schematic closed .forward _ _ _).mpr
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_right (by decide +kernel)]
  exact ⟨spec,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    values,by decide +kernel,values,by change values = values; rfl,by decide +kernel⟩

/-- This difference can occur inside an equation's guard too. -/
def child : RewriteRule :=
  ⟨"Same",[("v",sort)],[],raw.left,yes,none⟩
def condition : Equation :=
  ⟨"Conditional",[],[.congruence input yes],.apply "Gate" [],yes,none⟩
def tested := LanguageDef.Source.ofRows "Tested" [] [] [condition] [child]

theorem guard_fires (T : Setoid Pattern) :
    ConditionalExecution.fires T (ScopedContexts.compile env tested).image 0
      (.apply "Gate" []) yes (EquationFirings.orient condition .forward .schematic) := by
  apply (ConditionalExecution.fires_iff T env tested .schematic condition .forward _ _ _).mpr
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_left (by decide +kernel)]
  refine ⟨by decide +kernel,[],by decide +kernel,
    [.premiseStep (.rule 0 [("v",ident "x")] []) yes [] []],[],?_,by decide +kernel⟩
  apply premisesValid_equational_of_presentation
  exact (Inputs.checkPremises_eq_some_iff ..).mp (by decide +kernel)

#print axioms ordinary
#print axioms declared
#print axioms ordinary_fires
#print axioms declared_fires
#print axioms guard_fires

/-- The diagonal occurrence gives only a constraint. It may precede
or follow the occurrence that determines the body. -/
def either {α : Type} (flip : Bool) (x y : α) := if flip then [y,x] else [x,y]

def anchor (p : Pattern) := Pattern.multiLambda 2 ["a","b"] p
def selected := pair (.bvar 0) (.bvar 1)
def diagonalRule (flip : Bool) : Equation where
  name := "DiagonalUse"
  typeContext := [("F",sort)]
  premises := []
  left := .apply "Two" (either flip (anchor (.fvar "F")) (lam "v" (.fvar "F")))
  right := anchor (.fvar "F")
  bindings := some {
    dependencies := [("F",[sort,sort])]
    occurrences := [
      ⟨"F",.left,[if flip then 1 else 0,0],[.bvar 1,.bvar 0]⟩,
      ⟨"F",.left,[if flip then 0 else 1,0,0],[.bvar 0,.bvar 0]⟩,
      ⟨"F",.right,[0],[.bvar 0,.bvar 1]⟩] }

def subjectAt (flip : Bool) (test : Pattern) :=
  Pattern.apply "Two" (either flip (anchor (pair (.bvar 1) (.bvar 0))) (lam "w" test))

def observations (flip : Bool) (test : Pattern) :=
  let r := ScopedEquationExecution.orientedRule (diagonalRule flip) .forward
  EquationClosure.captures .schematic r (r.bindings.getD spec) 0 (subjectAt flip test)

theorem both_orders (flip : Bool) :
    observations flip (diagonal (.bvar 0)) = [[("F",⟨[sort,sort],0,selected⟩)]] ∧
    observations flip (pair (.bvar 0) yes) = [] := by
  cases flip <;> decide +kernel

def pairLanguage (flip : Bool) := LanguageDef.Source.ofRows "Pending" [] [] [diagonalRule flip] []

theorem delayed_fires (T : Setoid Pattern) (flip : Bool) :
    ConditionalExecution.fires T (ScopedContexts.compile env (pairLanguage flip)).image 0
      (subjectAt flip (diagonal (.bvar 0))) (anchor selected)
      (EquationFirings.orient (diagonalRule flip) .forward .schematic) := by
  apply (ConditionalExecution.fires_iff T env (pairLanguage flip) .schematic (diagonalRule flip) .forward _ _ _).mpr
  unfold EquationClosure.Instance
  dsimp only
  rw [ite_eq_right (by cases flip <;> decide +kernel)]
  rw [ite_eq_right (by cases flip <;> decide +kernel)]
  let ds := (ScopedEquationExecution.orientedRule (diagonalRule flip) .forward).bindings.getD spec
  let cap : ScopedRuleMatching.Assignment := [("F",⟨[sort,sort],0,selected⟩)]
  refine ⟨ds,?_,?_,?_,?_,cap,?_,cap,?_,?_⟩
  · cases flip <;> rfl
  · cases flip <;> decide +kernel
  · cases flip <;> decide +kernel
  · decide +kernel
  · change cap ∈ observations flip (diagonal (.bvar 0))
    rw [(both_orders flip).1]
    exact List.mem_singleton.mpr rfl
  · change cap = cap; rfl
  · cases flip <;> decide +kernel

/-- An outer name is lifted past the inner binder. Keeping the same
numeric index on both sides would capture it. -/
theorem crossing :
    let pat := pair (.fvar "x") (lam "z" (.fvar "x"))
    let fits := pair (.bvar 0) (lam "x" (.bvar 1))
    let captures := pair (.bvar 0) (lam "x" (.bvar 0))
    EquationClosure.ordinary .schematic pat fits = [[("x",.bvar 0)]] ∧
    EquationClosure.ordinary .schematic pat captures = [] ∧
    EquationClosure.ordinary .literal pat captures ≠ [] := by decide +kernel

#print axioms both_orders
#print axioms delayed_fires
#print axioms crossing

end Labels


namespace Tables

def twice (p : Pattern) := Pattern.lambda none (.lambda none p)
def idArgs : List Pattern := [.bvar 0,.bvar 1]
def flipArgs : List Pattern := [.bvar 1,.bvar 0]
def ty := TypeExpr.base "T"

def use : RewriteRule where
  name := "Read"
  typeContext := [("F",ty),("G",ty)]
  left := twice (.fvar "F")
  right := twice (.fvar "G")
  premises := [.relationQuery "edge" [twice (.fvar "F"), twice (.fvar "G"), twice (.fvar "G")]]
  bindings := some {
    dependencies := [("F",[ty,ty]),("G",[ty,ty])]
    occurrences := [⟨"F",.left,[0,0],idArgs⟩, ⟨"F",.premise 0 0 0,[0,0],flipArgs⟩,
      ⟨"G",.premise 0 0 1,[0,0],flipArgs⟩, ⟨"G",.premise 0 0 2,[0,0],idArgs⟩,
      ⟨"G",.right,[0,0],idArgs⟩] }

def theory := LanguageDef.Source.ofRows "Tables" [] [] [] [use]

/-- Only the request at the exchanged binders receives a tuple. The
first returned field determines the value to check at the next one. -/
def table (n : Nat) : Engine.RelationEnv where
  tuples name args :=
    if name == "edge" && args.head? == some (twice (.bvar 1)) then
      [[twice (.bvar 1),twice (.bvar 0),twice (.bvar n)]] else []

def evidence : Witness :=
  let initial : Bindings := [("F",.bvar 0)]
  .rule 0 initial [.base (("G",.bvar 1) :: initial)]

theorem exchange (select : Nat → Bool) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile (table 1) theory)
      (twice (.bvar 0)) evidence (twice (.bvar 1)) :=
  (ScopedContexts.fires_iff ..).mpr ((checkStep_eq_some_iff ..).mp (by decide +kernel))

theorem wrong_column (select : Nat → Bool) (out : Pattern) :
    ¬ ScopedContexts.fires .presentation select (ScopedContexts.compile (table 0) theory)
      (twice (.bvar 0)) evidence out := by
  intro valid
  have h := (checkStep_eq_some_iff ..).mpr ((ScopedContexts.fires_iff ..).mp valid)
  rw [show checkStep (table 0) theory (twice (.bvar 0)) evidence = none from by decide +kernel] at h
  contradiction

def avoid (p : Pattern) := LanguageDef.Source.ofRows "Names" [] [] []
  [⟨"Fresh",[("X",ty)],[.freshness ⟨"atom",p⟩],under (.fvar "X"),yes,none⟩]

def test (p : Pattern) : Witness := .rule 0 [("X",p)] [.base [("X",p)]]

/-- Testing support opens the operand where it was captured. A bound
index can occur there without depending on the literal name. That same
test still sees a free occurrence of the name in either spelling. -/
theorem fresh_in_context :
    checkStep env (avoid (under (.fvar "X"))) (under (.bvar 0)) (test (.bvar 0)) = some yes ∧
    checkStep env (avoid (.fvar "X")) (under (.bvar 0)) (test (.bvar 0)) = some yes ∧
    checkStep env (avoid (.fvar "X")) (under (.fvar "atom")) (test (.fvar "atom")) = none ∧
    checkStep env (avoid (under (.fvar "X"))) (under (.fvar "atom")) (test (.fvar "atom")) = none :=
  by decide +kernel

#print axioms exchange
#print axioms wrong_column
#print axioms fresh_in_context

end Tables

end Mettapedia.GSLT.Compilation.Correctness.ScopedComputationControls
