module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.Recognizer
public import Mettapedia.GSLT.LanguageDef.EquationInvariant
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

**The invariant.** Give the distinguished former weight one and all other
constructors weight zero. Each equation uses the same unknowns with the same
multiplicity. The presentation has no set law, and no unit or disappearing
operation head has positive weight.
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

def labelWeight (c d : String) : Nat := if d = c then 1 else 0

def countLabel (c : String) : Pattern → ℕ := Pattern.weigh (labelWeight c)

/-! ## Equation instances -/

mutual
  /-- **The count of an instance of a plain pattern**: the pattern's own, and the count of the value of each of its
  unknowns, once per occurrence. -/
  theorem countLabel_applyBindings (b : Bindings) (c : String) :
      ∀ p : Pattern, isMatchCorrectAux p = true →
        countLabel c (applyBindings b p) =
          countLabel c p + ((Pattern.freeFvarNames p).map fun x => countLabel c (applyBindings b (.fvar x))).sum
    | .fvar x, _ => by simp [countLabel, Pattern.weigh, Pattern.freeFvarNames]
    | .bvar n, _ => by
        have unfolded : applyBindings b (.bvar n) = .bvar n := by rw [applyBindings]
        simp [unfolded, countLabel, Pattern.weigh, Pattern.freeFvarNames]
    | .apply d args, correct => by
        have inner := countLabelList_applyBindings b c args (by simpa [isMatchCorrectAux] using correct)
        have unfolded : applyBindings b (.apply d args) = .apply d (args.map (applyBindings b)) := by
          rw [applyBindings]
        rw [unfolded]
        simp only [countLabel, Pattern.weigh, Pattern.freeFvarNames, inner]
        omega
    | .lambda _ _, correct => by simp [isMatchCorrectAux] at correct
    | .multiLambda _ _ _, correct => by simp [isMatchCorrectAux] at correct
    | .subst _ _, correct => by simp [isMatchCorrectAux] at correct
    | .collection _ _ _, correct => by simp [isMatchCorrectAux] at correct
  termination_by structural p _ => p

  theorem countLabelList_applyBindings (b : Bindings) (c : String) :
      ∀ ps : List Pattern, isMatchCorrectListAux ps = true →
        Pattern.weighList (labelWeight c) (ps.map (applyBindings b)) =
          Pattern.weighList (labelWeight c) ps +
            ((Pattern.freeFvarNamesList ps).map fun x => countLabel c (applyBindings b (.fvar x))).sum
    | [], _ => by simp [Pattern.weighList, Pattern.freeFvarNamesList]
    | p :: ps, correct => by
        simp only [isMatchCorrectListAux, Bool.and_eq_true] at correct
        have head := countLabel_applyBindings b c p correct.1
        have tail := countLabelList_applyBindings b c ps correct.2
        unfold countLabel at head tail ⊢
        simp only [List.map_cons, Pattern.weighList, Pattern.freeFvarNamesList, List.map_append,
          List.sum_append, head, tail]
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

/-- Specialize the additive invariant to the count of one label. -/
theorem countLabel_equationEquiv {base : BasePremiseEvaluator} {L : LanguageDef.Source} {c : String}
    (laws : ∀ e ∈ L.equations, KeepsAtEveryInstance c e)
    (sets : L.usesCollection .hashSet = false)
    (neutral : NeutralAlgebras L (labelWeight c))
    {p q : Pattern} (equal : EquationEquiv base L p q) :
    countLabel c p = countLabel c q := by
  refine equationEquiv_weigh (labelWeight c) ?_ sets neutral
    (fun e h b => countLabel_instance b (laws e h)) equal
  intro e member
  obtain ⟨premises, place, left, right, -⟩ := laws e member
  exact ⟨premises, left, right, place⟩

/-- The theory relates a pattern to the result of one equation instance. -/
theorem equationEquiv_of_instance {base : BasePremiseEvaluator} {L : LanguageDef.Source} {fuel : ℕ} {s t : Pattern}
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
    have counts := countLabel_equationEquiv rhoSwap_keeps (by decide +kernel)
      (neutralAlgebras_of_check (by decide +kernel)) equal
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

theorem ccsWithoutRestriction_keeps :
    ∀ e ∈ ccsWithoutRestriction.equations, KeepsAtEveryInstance "CTau" e := by
  rw [ccsWithoutRestriction_equations]
  simp

/-- **The member of `Tau` has no principal matching**: the matcher matches the sum `[τ.0 + τ.[τ.0]]` once for each
summand, with the continuations `0` and `[τ.0]`, and the theory of CCS without restriction does not identify
them. -/
theorem sum_not_principal (base : BasePremiseEvaluator) :
    matchPattern tauMember twoSummands = [onFirst, onSecond] ∧
      onFirst.lookup "p" = some (.apply "CNil" []) ∧
      onSecond.lookup "p" = some (.apply "CSum" [.collection .hashBag [tauNil] none]) ∧
      ¬ EquationEquiv base ccsWithoutRestriction (.apply "CNil" []) (.apply "CSum" [.collection .hashBag [tauNil] none]) := by
  refine ⟨sum_matchings, by decide +kernel, by decide +kernel, fun equal => ?_⟩
  have counts := countLabel_equationEquiv ccsWithoutRestriction_keeps (by decide +kernel)
      (neutralAlgebras_of_check (by decide +kernel)) equal
  have first : countLabel "CTau" (.apply "CNil" []) = 0 := by decide +kernel
  have second : countLabel "CTau" (.apply "CSum" [.collection .hashBag [tauNil] none]) = 1 := by decide +kernel
  omega

end Sum

#print axioms countLabel_equationEquiv
#print axioms swap_not_principal
#print axioms sum_not_principal

end Mettapedia.GSLT.Compilation.Hosting.Soup
