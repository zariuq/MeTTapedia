module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Recognizer
public import Mettapedia.GSLT.LanguageDef.EquationSemantics
public import Mettapedia.OSLF.MeTTaIL.MatchSpec

/-!
# The refused matchings are not principal

The recognizer refuses a presentation by reading sorts (`Recognizer`). Here both refusals are witnessed in the
equational theory of the presentation itself, `EquationSemantics.EquationEquiv`: its equations at every instance,
the laws its collections derive, in every context. A member matches a closed process modulo the theory when an
instance of it is equal to the process in the theory; the matching is principal when all such instances agree.

* **Outputs that commute** (`swap_not_principal`): in `rhoSwap`, the output member of communication matches
  `@0!(@(@0!(0))!(0))` on the channel `@0` and, modulo the extra equation, on the channel `@(@0!(0))`. The theory
  does not identify the two channels: every generator keeps the number of outputs (`countLabel_equationEquiv`),
  and the channels hold none and one.
* **Summands** (`sum_not_principal`): in CCS without restriction, the member of `Tau` matches the sum
  `[τ.0 + τ.[τ.0]]` by the matcher itself, once for each summand, with the continuations `0` and `[τ.0]`, which
  the theory does not identify (one more `τ`). The presentation has no closed name
  (`ccsWithoutRestriction_no_names`), so `Tau` is the reaction that fires on closed processes.

**The invariant.** A former whose count every generator keeps (`KeepsCount`): every authored equation instance
keeps it, it is no declared unit, and the presentation declares no set. Equation instances are read by the ordinary
matcher: an equation that is premise-free, has plain sides with as many of the former and the same unknowns,
keeps the count at every instance (`KeepsAtEveryInstance`, `equationInstance_keeps`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (matchPattern_correct)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator PremisesAt)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.EquationSemantics

/-! ## Counting a former -/

mutual
  /-- How many times a former occurs in a pattern. -/
  def countLabel (c : String) : Pattern → ℕ
    | .bvar _ => 0
    | .fvar _ => 0
    | .apply d args => (if d = c then 1 else 0) + countLabelList c args
    | .lambda _ body => countLabel c body
    | .multiLambda _ _ body => countLabel c body
    | .subst body r => countLabel c body + countLabel c r
    | .collection _ elems _ => countLabelList c elems
  termination_by structural p => p

  /-- How many times a former occurs in a list of patterns. -/
  def countLabelList (c : String) : List Pattern → ℕ
    | [] => 0
    | p :: ps => countLabel c p + countLabelList c ps
  termination_by structural ps => ps
end

theorem countLabelList_append (c : String) (ps qs : List Pattern) :
    countLabelList c (ps ++ qs) = countLabelList c ps + countLabelList c qs := by
  induction ps with
  | nil => simp [countLabelList]
  | cons p ps ih =>
      simp only [List.cons_append, countLabelList, ih]
      omega

theorem countLabelList_perm (c : String) {ps qs : List Pattern} (perm : ps.Perm qs) :
    countLabelList c ps = countLabelList c qs := by
  induction perm with
  | nil => rfl
  | cons p _ ih => simp only [countLabelList, ih]
  | swap p q ps =>
      simp only [countLabelList]
      omega
  | trans _ _ one two => exact one.trans two

/-- Counts that agree on a redex and a contractum agree in every context. -/
theorem countLabel_fill (c : String) {a b : Pattern} (same : countLabel c a = countLabel c b) :
    ∀ C : OneHoleContext, countLabel c (C.fill a) = countLabel c (C.fill b)
  | .hole => same
  | .apply _ before inner after => by
      simp only [OneHoleContext.fill, countLabel, countLabelList_append, countLabelList,
        countLabel_fill c same inner]
  | .lambda _ inner => by simp only [OneHoleContext.fill, countLabel, countLabel_fill c same inner]
  | .multiLambda _ _ inner => by simp only [OneHoleContext.fill, countLabel, countLabel_fill c same inner]
  | .substBody inner _ => by simp only [OneHoleContext.fill, countLabel, countLabel_fill c same inner]
  | .substReplacement _ inner => by simp only [OneHoleContext.fill, countLabel, countLabel_fill c same inner]
  | .collection _ before inner after _ => by
      simp only [OneHoleContext.fill, countLabel, countLabelList_append, countLabelList,
        countLabel_fill c same inner]

/-! ## Equation instances -/

mutual
  /-- **The count of an instance of a plain pattern**: the pattern's own, and the count of the value of each of its
  unknowns, once per occurrence. -/
  theorem countLabel_applyBindings (b : Bindings) (c : String) :
      ∀ p : Pattern, isMatchCorrectAux p = true →
        countLabel c (applyBindings b p) =
          countLabel c p + ((Pattern.freeFvarNames p).map fun x => countLabel c (applyBindings b (.fvar x))).sum
    | .fvar x, _ => by simp [countLabel, Pattern.freeFvarNames]
    | .bvar n, _ => by
        have unfolded : applyBindings b (.bvar n) = .bvar n := by rw [applyBindings]
        simp [unfolded, countLabel, Pattern.freeFvarNames]
    | .apply d args, correct => by
        have inner := countLabelList_applyBindings b c args (by simpa [isMatchCorrectAux] using correct)
        have unfolded : applyBindings b (.apply d args) = .apply d (args.map (applyBindings b)) := by
          rw [applyBindings]
        rw [unfolded]
        simp only [countLabel, Pattern.freeFvarNames, inner]
        omega
    | .lambda _ _, correct => by simp [isMatchCorrectAux] at correct
    | .multiLambda _ _ _, correct => by simp [isMatchCorrectAux] at correct
    | .subst _ _, correct => by simp [isMatchCorrectAux] at correct
    | .collection _ _ _, correct => by simp [isMatchCorrectAux] at correct
  termination_by structural p _ => p

  theorem countLabelList_applyBindings (b : Bindings) (c : String) :
      ∀ ps : List Pattern, isMatchCorrectListAux ps = true →
        countLabelList c (ps.map (applyBindings b)) =
          countLabelList c ps +
            ((Pattern.freeFvarNamesList ps).map fun x => countLabel c (applyBindings b (.fvar x))).sum
    | [], _ => by simp [countLabelList, Pattern.freeFvarNamesList]
    | p :: ps, correct => by
        simp only [isMatchCorrectListAux, Bool.and_eq_true] at correct
        have head := countLabel_applyBindings b c p correct.1
        have tail := countLabelList_applyBindings b c ps correct.2
        simp only [List.map_cons, countLabelList, Pattern.freeFvarNamesList, List.map_append, List.sum_append,
          head, tail]
        omega
  termination_by structural ps _ => ps
end

/-- **An equation that keeps the count of a former at every instance**: premise-free, read by the ordinary
matcher, its sides plain patterns with as many of the former and the same unknowns. -/
def KeepsAtEveryInstance (c : String) (e : Equation) : Prop :=
  e.premises = [] ∧ keepsPlace e = true ∧ Pattern.isMatchCorrect e.left = true ∧
    Pattern.isMatchCorrect e.right = true ∧ countLabel c e.left = countLabel c e.right ∧
    e.left.freeFvarNames.Perm e.right.freeFvarNames

instance (c : String) : DecidablePred (KeepsAtEveryInstance c) := fun e =>
  inferInstanceAs (Decidable (e.premises = [] ∧ keepsPlace e = true ∧ Pattern.isMatchCorrect e.left = true ∧
    Pattern.isMatchCorrect e.right = true ∧ countLabel c e.left = countLabel c e.right ∧
    e.left.freeFvarNames.Perm e.right.freeFvarNames))

theorem countLabel_instance {c : String} {e : Equation} (b : Bindings) (keeps : KeepsAtEveryInstance c e) :
    countLabel c (applyBindings b e.left) = countLabel c (applyBindings b e.right) := by
  obtain ⟨-, -, left, right, formers, unknowns⟩ := keeps
  rw [countLabel_applyBindings b c _ left, countLabel_applyBindings b c _ right, formers,
    (unknowns.map _).sum_eq]

/-- **Every instance of such equations keeps the count.** -/
theorem equationInstance_keeps {base : BasePremiseEvaluator} {L : LanguageDef} {c : String}
    (every : ∀ e ∈ L.equations, KeepsAtEveryInstance c e) {fuel : ℕ} {s t : Pattern}
    (inst : EquationInstanceAt base L fuel s t) : countLabel c s = countLabel c t := by
  cases inst with
  | forward member _ matched premises made =>
      have keeps := every _ member
      have noPremises := keeps.1
      rw [noPremises] at premises
      cases premises
      have source := matchPattern_correct matched keeps.2.2.1
      subst source
      subst made
      exact countLabel_instance _ keeps
  | reverse member _ matched premises made =>
      have keeps := every _ member
      have noPremises := keeps.1
      rw [noPremises] at premises
      cases premises
      have source := matchPattern_correct matched keeps.2.2.2.1
      subst source
      subst made
      exact (countLabel_instance _ keeps).symm
  | declared member raw _ =>
      have keeps := every _ member
      rw [readsRaw_of_keepsPlace keeps.2.1] at raw
      exact absurd raw (by decide)
  | moving member notPlain _ _ _ _ =>
      have keeps := every _ member
      rw [keeps.2.1] at notPlain
      exact absurd notPlain (by decide)

/-! ## The invariant -/

/-- **A former whose count every generator of a presentation's theory keeps.** -/
structure KeepsCount (base : BasePremiseEvaluator) (L : LanguageDef) (c : String) : Prop where
  equations : ∀ {fuel : ℕ} {s t : Pattern}, EquationInstanceAt base L fuel s t → countLabel c s = countLabel c t
  units : ∀ g ∈ L.terms, ∀ a : CollectionAlgebra, g.algebra? = some a → a.unit ≠ some c
  sets : ∀ g ∈ L.terms, ∀ p ∈ g.params, p.typeExpr.mentionsCollection .hashSet = false

/-- Every law a presentation derives for its collections keeps such a count. -/
theorem countLabel_derived {L : LanguageDef} {c : String}
    (units : ∀ g ∈ L.terms, ∀ a : CollectionAlgebra, g.algebra? = some a → a.unit ≠ some c)
    (sets : ∀ g ∈ L.terms, ∀ p ∈ g.params, p.typeExpr.mentionsCollection .hashSet = false)
    {s t : Pattern} (law : DerivedInstance L s t) : countLabel c s = countLabel c t := by
  cases law with
  | bagPerm _ _ perm => simp only [countLabel, countLabelList_perm c perm]
  | setPerm _ _ perm => simp only [countLabel, countLabelList_perm c perm]
  | setDedup member typed =>
      obtain ⟨p, inParams, mentions⟩ := typed.mentions
      rw [sets _ member p inParams] at mentions
      exact absurd mentions (by decide)
  | flatten _ _ _ =>
      simp only [countLabel, countLabelList_append, countLabelList]
      omega
  | singleton _ _ _ =>
      simp only [countLabel, countLabelList]
      omega
  | @unitElim rule kind algebra unit pre post declared unitIs _ =>
      have different : unit ≠ c := fun same =>
        units rule declared.authored algebra declared.declared (unitIs.trans (congrArg some same))
      simp only [countLabel, countLabelList_append, countLabelList, ite_eq_right different]
      omega
  | @emptyUnit rule kind algebra unit declared unitIs _ =>
      have different : unit ≠ c := fun same =>
        units rule declared.authored algebra declared.declared (unitIs.trans (congrArg some same))
      simp only [countLabel, countLabelList, ite_eq_right different]

/-- **The count is an invariant of the theory.** -/
theorem countLabel_equationEquiv {base : BasePremiseEvaluator} {L : LanguageDef} {c : String}
    (keeps : KeepsCount base L c) {p q : Pattern} (equal : EquationEquiv base L p q) :
    countLabel c p = countLabel c q := by
  induction equal with
  | rel _ _ step =>
      cases step with
      | inContext context generator =>
          rcases generator with ⟨_, inst⟩ | law
          · exact countLabel_fill c (keeps.equations inst) context
          · exact countLabel_fill c (countLabel_derived keeps.units keeps.sets law) context
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ one two => exact one.trans two

/-- The theory relates a pattern to the result of one equation instance. -/
theorem equationEquiv_of_instance {base : BasePremiseEvaluator} {L : LanguageDef} {fuel : ℕ} {s t : Pattern}
    (inst : EquationInstanceAt base L fuel s t) : EquationEquiv base L s t :=
  Relation.EqvGen.rel _ _ (EquationContextStep.inContext OneHoleContext.hole (Or.inl (Exists.intro fuel inst)))

/-! ## Outputs that commute -/

section Swap

/-- `@0`. -/
def nameA : Pattern := .apply "NQuote" [.apply "PZero" []]
/-- `@(@0!(0))`. -/
def nameB : Pattern := .apply "NQuote" [.apply "POutput" [nameA, .apply "PZero" []]]
/-- `@0!(@(@0!(0))!(0))`. -/
def twoOutputs : Pattern := .apply "POutput" [nameA, .apply "POutput" [nameB, .apply "PZero" []]]

/-- The output member of communication. -/
def outputMember : Pattern := .apply "POutput" [.fvar "n", .fvar "q"]

theorem outputMember_of_rho : outputMember ∈ rhoShape.reactions.flatMap (·.take) := by decide +kernel

/-- The matching on the channel `@0`, as the matcher writes it. -/
def onA : Bindings := [("q", .apply "POutput" [nameB, .apply "PZero" []]), ("n", nameA)]
/-- The matching on the channel `@(@0!(0))`. -/
def onB : Bindings := [("q", .apply "POutput" [nameA, .apply "PZero" []]), ("n", nameB)]
/-- The instance of the commuting outputs that relates the two, as the matcher writes it. -/
def swapBindings : Bindings := [("M", nameA), ("P", .apply "PZero" []), ("N", nameB)]

theorem onA_matches : matchPattern outputMember twoOutputs = [onA] := by
  simp [outputMember, twoOutputs, onA, matchPattern, matchArgs, mergeBindings]

theorem onB_instance : applyBindings onB outputMember =
    .apply "POutput" [nameB, .apply "POutput" [nameA, .apply "PZero" []]] := by
  simp [outputMember, onB, applyBindings]

theorem swap_matches :
    matchPattern swapEquation.left (.apply "POutput" [nameB, .apply "POutput" [nameA, .apply "PZero" []]]) =
      [swapBindings] := by
  simp [swapEquation, swapBindings, matchPattern, matchArgs, mergeBindings]

theorem swap_made : applyBindings swapBindings swapEquation.right = twoOutputs := by
  simp [swapEquation, swapBindings, twoOutputs, applyBindings]

theorem rhoSwap_keeps : ∀ e ∈ rhoSwap.equations, KeepsAtEveryInstance "POutput" e := by decide +kernel

theorem rhoSwap_units : ∀ g ∈ rhoSwap.terms, g.algebra?.bind CollectionAlgebra.unit ≠ some "POutput" := by
  decide +kernel

theorem rhoSwap_sets : ∀ g ∈ rhoSwap.terms, ∀ p ∈ g.params, p.typeExpr.mentionsCollection .hashSet = false := by
  decide +kernel

/-- **Every generator of the theory of `rhoSwap` keeps the number of outputs.** -/
theorem rhoSwap_keepsCount (base : BasePremiseEvaluator) : KeepsCount base rhoSwap "POutput" where
  equations := equationInstance_keeps rhoSwap_keeps
  units g member a declared := by
    have := rhoSwap_units g member
    rwa [declared] at this
  sets := rhoSwap_sets

/-- **The output member has no principal matching modulo the equations of `rhoSwap`**: it matches
`@0!(@(@0!(0))!(0))` on the channel `@0`, and modulo the commuting outputs on the channel `@(@0!(0))`; the theory
does not identify the two channels. -/
theorem swap_not_principal (base : BasePremiseEvaluator) :
    matchPattern outputMember twoOutputs = [onA] ∧ applyBindings onA outputMember = twoOutputs ∧
      EquationEquiv base rhoSwap (applyBindings onB outputMember) twoOutputs ∧
      onA.lookup "n" = some nameA ∧ onB.lookup "n" = some nameB ∧ ¬ EquationEquiv base rhoSwap nameA nameB := by
  refine ⟨onA_matches, ?_, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · have matched : onA ∈ matchPattern outputMember twoOutputs := by
      rw [onA_matches]
      exact List.mem_singleton_self _
    exact matchPattern_correct matched (by decide +kernel)
  · rw [onB_instance]
    have swap : swapEquation ∈ rhoSwap.equations := List.mem_append_right _ (List.mem_singleton_self _)
    have matched : swapBindings ∈ matchPattern swapEquation.left
        (.apply "POutput" [nameB, .apply "POutput" [nameA, .apply "PZero" []]]) := by
      rw [swap_matches]
      exact List.mem_singleton_self _
    exact equationEquiv_of_instance
      (EquationInstanceAt.forward (fuel := 0) swap (readsRaw_of_none rfl) matched
        (PremisesAt.nil swapBindings) swap_made)
  · intro equal
    have counts := countLabel_equationEquiv (rhoSwap_keepsCount base) equal
    have first : countLabel "POutput" nameA = 0 := by decide +kernel
    have second : countLabel "POutput" nameB = 1 := by decide +kernel
    omega

end Swap

/-! ## Summands -/

section Sum

/-- **CCS without restriction has no closed name**: no constructor has the sort of names. -/
theorem ccsWithoutRestriction_no_names : ∀ g ∈ ccsWithoutRestriction.terms, g.category ≠ "Name" := by
  decide +kernel

/-- The member of `Tau`: `[τ.p + ...m]`. -/
def tauMember : Pattern := .apply "CSum" [.collection .hashBag [.apply "CTau" [.fvar "p"]] (some "m")]

theorem tauMember_of_ccs :
    (ccsWithoutRestriction.rewrites.find? (·.name == "Tau")).map (·.left) = some tauMember := by
  decide +kernel

/-- `τ.0`. -/
def tauNil : Pattern := .apply "CTau" [.apply "CNil" []]
/-- `τ.[τ.0]`. -/
def tauSum : Pattern := .apply "CTau" [.apply "CSum" [.collection .hashBag [tauNil] none]]
/-- `[τ.0 + τ.[τ.0]]`. -/
def twoSummands : Pattern := .apply "CSum" [.collection .hashBag [tauNil, tauSum] none]

/-- The matching on the first summand. -/
def onFirst : Bindings :=
  [("m", .collection .hashBag [tauSum] none), ("p", .apply "CNil" [])]
/-- The matching on the second summand. -/
def onSecond : Bindings :=
  [("m", .collection .hashBag [tauNil] none), ("p", .apply "CSum" [.collection .hashBag [tauNil] none])]

theorem sum_matchings : matchPattern tauMember twoSummands = [onFirst, onSecond] := by
  simp [tauMember, twoSummands, tauNil, tauSum, onFirst, onSecond, matchPattern, matchArgs, matchBag,
    mergeBindings, List.zipIdx]

theorem ccsWithoutRestriction_units :
    ∀ g ∈ ccsWithoutRestriction.terms, g.algebra?.bind CollectionAlgebra.unit ≠ some "CTau" := by
  decide +kernel

theorem ccsWithoutRestriction_sets :
    ∀ g ∈ ccsWithoutRestriction.terms, ∀ p ∈ g.params, p.typeExpr.mentionsCollection .hashSet = false := by
  decide +kernel

/-- **Every generator of the theory of CCS without restriction keeps the number of `τ` prefixes**: it has no
equation. -/
theorem ccsWithoutRestriction_keepsCount (base : BasePremiseEvaluator) :
    KeepsCount base ccsWithoutRestriction "CTau" where
  equations inst := by
    cases inst with
    | forward member => rw [ccsWithoutRestriction_equations] at member; cases member
    | reverse member => rw [ccsWithoutRestriction_equations] at member; cases member
    | declared member => rw [ccsWithoutRestriction_equations] at member; cases member
    | moving member => rw [ccsWithoutRestriction_equations] at member; cases member
  units g member a declared := by
    have := ccsWithoutRestriction_units g member
    rwa [declared] at this
  sets := ccsWithoutRestriction_sets

/-- **The member of `Tau` has no principal matching**: the matcher matches the sum `[τ.0 + τ.[τ.0]]` once for each
summand, with the continuations `0` and `[τ.0]`, and the theory of CCS without restriction does not identify
them. -/
theorem sum_not_principal (base : BasePremiseEvaluator) :
    matchPattern tauMember twoSummands = [onFirst, onSecond] ∧
      onFirst.lookup "p" = some (.apply "CNil" []) ∧
      onSecond.lookup "p" = some (.apply "CSum" [.collection .hashBag [tauNil] none]) ∧
      ¬ EquationEquiv base ccsWithoutRestriction (.apply "CNil" []) (.apply "CSum" [.collection .hashBag [tauNil] none]) := by
  refine ⟨sum_matchings, by decide +kernel, by decide +kernel, fun equal => ?_⟩
  have counts := countLabel_equationEquiv (ccsWithoutRestriction_keepsCount base) equal
  have first : countLabel "CTau" (.apply "CNil" []) = 0 := by decide +kernel
  have second : countLabel "CTau" (.apply "CSum" [.collection .hashBag [tauNil] none]) = 1 := by decide +kernel
  omega

end Sum

#print axioms countLabel_equationEquiv
#print axioms swap_not_principal
#print axioms sum_not_principal

end Mettapedia.GSLT.Compilation.Hosting.Soup
