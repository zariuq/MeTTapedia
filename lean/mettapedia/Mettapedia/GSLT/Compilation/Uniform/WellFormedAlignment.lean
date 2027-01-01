module

public import Mettapedia.GSLT.LanguageDef.CaptureAlignment
public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck

/-!
# Well-formed presentations are aligned

A well-formed presentation (`Totality.WellFormed`) whose rules declare no bindings, whose scoped steps declare no
binders and whose quantified collections are captured satisfies the reference profile (`ReferenceProfile`), every rule
aligned (`referenceProfile_of_wellFormed`, from `SortedRewriting.MatchSorted.ruleAligned`): alignment is a consequence of
well-formedness, not a separate condition. A scoped step under a declared binder is well-formed and not aligned
(`Controls.stepUnderScoped_not_aligned`). The same holds for the orientations the compiler emits of an undeclared
equation (`emittedAligned_of_wellFormed`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile ruleAligned captureSites premiseAligned)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (scopedBindersEmpty collectionsCaptured MatchSorted.ruleAligned)
open Totality (WellFormed)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule orientedRule_premises)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (readsRaw_of_none)

/-- **A well-formed presentation whose rules declare no bindings is aligned**, when their scoped steps declare no
binders and the collections their premises quantify over are captured: alignment follows from well-formedness. -/
theorem referenceProfile_of_wellFormed {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (wellFormed : WellFormed signatures language)
    (shapes : ∀ rule ∈ language.rewrites, rule.bindings = none ∧ rule.premises.all scopedBindersEmpty = true ∧
      rule.premises.all (collectionsCaptured (captureSites rule)) = true) :
    ReferenceProfile language := by
  intro rule inside
  obtain ⟨scope, type, sorted⟩ := (wellFormed.rules rule inside).sorted
  obtain ⟨undeclared, unscoped, collections⟩ := shapes rule inside
  exact sorted.ruleAligned undeclared unscoped collections

/-- **The orientations the compiler emits of an undeclared, sorted equation are aligned**, when its scoped steps
declare no binders and the collections its premises quantify over are captured in each orientation: an emitted
orientation binds its variables and has a sort, where it matches sorted. -/
theorem emittedAligned_of_matchSorted {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {contexts : Set (List TypeExpr)} {equation : Equation}
    (sorted : TypedEquations.OrientationsMatchSorted signatures language contexts equation)
    (undeclared : equation.bindings = none) (unscoped : equation.premises.all scopedBindersEmpty = true)
    (collections : ∀ orientation,
      equation.premises.all (collectionsCaptured (captureSites (orientedRule equation orientation))) = true) :
    ∀ orientation, EquationRules.orientationEmitted language equation orientation = true →
      ruleAligned (orientedRule equation orientation) = true := by
  intro orientation emitted
  simp only [EquationRules.orientationEmitted, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at emitted
  obtain ⟨type, member⟩ := List.exists_mem_of_ne_nil _ emitted.2
  have orientedUndeclared : (orientedRule equation orientation).bindings = none := by
    cases orientation <;> simp [orientedRule, undeclared]
  exact (sorted orientation emitted.1 member).ruleAligned orientedUndeclared
    (by simpa only [orientedRule_premises] using unscoped)
    (by simpa only [orientedRule_premises] using collections orientation)

/-- **A well-formed presentation emits only aligned orientations of its undeclared equations**, when their scoped
steps declare no binders and the collections their premises quantify over are captured in each orientation. -/
theorem emittedAligned_of_wellFormed {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    (wellFormed : WellFormed signatures language) {equation : Equation} (inside : equation ∈ language.equations)
    (undeclared : equation.bindings = none) (unscoped : equation.premises.all scopedBindersEmpty = true)
    (collections : ∀ orientation,
      equation.premises.all (collectionsCaptured (captureSites (orientedRule equation orientation))) = true) :
    ∀ orientation, EquationRules.orientationEmitted language equation orientation = true →
      ruleAligned (orientedRule equation orientation) = true :=
  emittedAligned_of_matchSorted ((wellFormed.equations equation inside).sorted (readsRaw_of_none undeclared))
    undeclared unscoped collections

namespace Controls

def declare (name : String) (param : Option TypeExpr) : GrammarRule :=
  { label := name, category := "T",
    params := param.toList.map (TermParam.simple "item"),
    syntaxPattern := [.terminal name] ++ param.toList.map (fun _ => .nonTerminal "item"),
    collectionRepresentation := .wrapped }

/-- `F(G(t)) ~> F(u)` when `G(t) ~> u`: a step premise whose source is a term, at the root. -/
def stepAtRoot : RewriteRule where
  name := "stepAtRoot"
  typeContext := [("t", .base "T"), ("u", .base "T")]
  premises := [.congruence (.apply "G" [.fvar "t"]) (.fvar "u")]
  left := .apply "F" [.apply "G" [.fvar "t"]]
  right := .apply "F" [.fvar "u"]

def steppingAtRoot : LanguageDef.Source :=
  { LanguageDef.Source.empty "steppingAtRoot" with
    types := [{ name := "T" }], terms := [declare "F" (some (.base "T")), declare "G" (some (.base "T"))],
    rewrites := [stepAtRoot] }

/-- **Positive**: the presentation is well-formed, so its rule is aligned without computing alignment. -/
theorem stepAtRoot_aligned : WellFormed [] steppingAtRoot ∧ ReferenceProfile steppingAtRoot := by
  have wellFormed : WellFormed [] steppingAtRoot := WellFormedCheck.wellFormed_of_check (by decide_cbv)
  exact ⟨wellFormed, referenceProfile_of_wellFormed wellFormed fun rule inside => by
    simp only [steppingAtRoot, List.mem_singleton] at inside
    subst inside
    exact ⟨rfl, by decide_cbv, by decide_cbv⟩⟩

/-- The step of `G(t)` to `u` under one declared binder of sort `T`. -/
def underOneBinder : ScopedStepPremise where
  binders := [.base "T"]
  resultType := .base "T"
  source := .apply "G" [.fvar "t"]
  target := .fvar "u"

/-- `Abs(λ.G(t)) ~> Abs(λ.u)` when `G(t) ~> u` under one declared binder. -/
def stepUnderScoped : RewriteRule where
  name := "stepUnderScoped"
  typeContext := [("t", .base "T"), ("u", .base "T")]
  premises := [.scopedStep underOneBinder]
  left := .apply "Abs" [.lambda none (.apply "G" [.fvar "t"])]
  right := .apply "Abs" [.lambda none (.fvar "u")]

def absRule : GrammarRule :=
  { label := "Abs", category := "T", params := [.abstraction "body" (.arrow (.base "T") (.base "T"))],
    syntaxPattern := [] }

def steppingUnderScoped : LanguageDef.Source :=
  { LanguageDef.Source.empty "steppingUnderScoped" with
    types := [{ name := "T" }], terms := [absRule, declare "G" (some (.base "T"))], rewrites := [stepUnderScoped] }

/-- **Negative**: a scoped step under a declared binder is well-formed but not aligned, so the condition that scoped
steps declare no binders cannot be dropped. -/
theorem stepUnderScoped_not_aligned :
    WellFormed [] steppingUnderScoped ∧ ruleAligned stepUnderScoped = false ∧
      stepUnderScoped.premises.all scopedBindersEmpty = false := by
  refine ⟨WellFormedCheck.wellFormed_of_check (by decide_cbv), by decide_cbv, by decide_cbv⟩

/-- `Pair(x, y) = Pair(y, x)`. -/
def swap : Equation where
  name := "swap"
  typeContext := [("x", .base "T"), ("y", .base "T")]
  premises := []
  left := .apply "Pair" [.fvar "x", .fvar "y"]
  right := .apply "Pair" [.fvar "y", .fvar "x"]

def pairRule : GrammarRule :=
  { label := "Pair", category := "T", params := [.simple "a" (.base "T"), .simple "b" (.base "T")],
    syntaxPattern := [] }

def swapping : LanguageDef.Source :=
  { LanguageDef.Source.empty "swapping" with
    types := [{ name := "T" }], terms := [pairRule, declare "A" none], equations := [swap] }

/-- **Positive**: the presentation is well-formed, so both orientations of its equation, which the compiler emits, are
aligned without computing alignment. -/
theorem swap_aligned : WellFormed [] swapping ∧
    ∀ orientation, EquationRules.orientationEmitted swapping swap orientation = true →
      ruleAligned (orientedRule swap orientation) = true := by
  have wellFormed : WellFormed [] swapping := WellFormedCheck.wellFormed_of_check (by decide_cbv)
  exact ⟨wellFormed, emittedAligned_of_wellFormed wellFormed List.mem_cons_self rfl rfl
    fun orientation => by cases orientation <;> rfl⟩

/-- A universal premise over the collection `c`, stepping each element `x`. -/
def overEach : Premise := .forAll "c" "x" (.congruence (.fvar "x") (.fvar "y"))

/-- **The collection of a universal premise is captured** where the sites bind it, at any depth (positive), and not
where nothing binds it (negative). -/
theorem collectionsCaptured_examples :
    collectionsCaptured (.apply "" [.apply "Bag" [.lambda none (.fvar "c")]]) overEach = true ∧
      collectionsCaptured (.apply "" [.apply "Bag" [.fvar "d"]]) overEach = false := by
  decide_cbv

end Controls

end Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment

#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment.referenceProfile_of_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment.emittedAligned_of_matchSorted
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment.emittedAligned_of_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment.Controls.stepAtRoot_aligned
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment.Controls.stepUnderScoped_not_aligned
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment.Controls.collectionsCaptured_examples
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedAlignment.Controls.swap_aligned
