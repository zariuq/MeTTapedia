module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplines
public import Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker
public import Mettapedia.GSLT.LanguageDef.SortedStep

/-!
# Controls: declared equations the reference relation reads as the sorted theory does

The sorted theory reads an equation with binders declaring its binding dependencies through its declaration: its match
is the orientation's reference match (`ReferenceStep.matchRule`) and its reduct the declaration's. The reference
relation reads it with the scoped executor. Its instances are reference instances when every declared orientation has
an admitted declaration (`DeclaredEquationsRead`, `authoredEquation_of_sortedEquationInstance`), repeated
metavariables included.

* **A repeated metavariable is read through each of its occurrences.** `F(^x.^y. X, ^x.^y. X) = G(^x.^y. X)` declares
  `X` to depend on two binders, read in order at its first occurrence and exchanged at its second. Its declaration is
  admitted, so the language is read (`twice_read`).
  - Raw comparison is wrong here: the plain matcher binds `X` once to `H(#0, #1)` on
    `F(^x.^y. H(#0, #1), ^x.^y. H(#0, #1))` (`twice_plain_accepts`), which is no instance: its second occurrence reads
    `H(#1, #0)`. The reference match refuses it (`twice_reference_refuses`), so neither the sorted theory
    (`twice_not_sorted`) nor the reference relation (`twice_not_reference`) relates it to `G(^x.^y. H(#0, #1))`.
  - The instance is `F(^x.^y. H(#0, #1), ^x.^y. H(#1, #0))`, whose two occurrences read one value, which the plain
    matcher misses (`exchange_plain_misses`). The reference match binds `X` to `H(#0, #1)` there
    (`exchange_read`), and the sorted theory and the reference relation both relate it to `G(^x.^y. H(#0, #1))`
    (`exchange_sorted`, `exchange_reference`).
* **An admitted declaration is needed.** `G(^x.^y. X) = G(^x.^y. X)` declares the exchange of the two binders, with one
  more occurrence row at an address the equation does not have. The sorted theory relates `G(^x.^y. H(#0, #1))` to
  `G(^x.^y. H(#1, #0))` (`stray_sorted`); the scoped executor fires no declaration it does not admit
  (`stray_not_reference`).

A condition that the produced side's metavariables and rests be bound by the matched side, a rest to a closed
collection of its kind, is not needed: the typing against the declaration and the sorted bindings of a declared
instance already give it (`coverRight_of_declaredTyping`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.RuleBinding (admittedFor)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule applyEquationAt
  mem_applyEquationAt_iff)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.LanguageDef.WellSorted (checkOpenPatternWellSorted_sound)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (sortedBindings_of_check restsSpliced_of_check)
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedEquationInstance SortedEquationInstanceAt)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (declaredTyping_of_check)

/-- The sort of the controls. -/
def bodySort : TypeExpr := .base "T"

/-- A body under two binders of the sort. -/
def bodyType : TypeExpr := .arrow bodySort (.arrow bodySort bodySort)

/-- `F` holds two bodies, `G` one, and `H` two terms. -/
def terms : List GrammarRule :=
  [{ label := "F", category := "T", params := [.abstraction "first" bodyType, .abstraction "second" bodyType],
     syntaxPattern := [.terminal "F", .nonTerminal "first", .nonTerminal "second"] },
   { label := "G", category := "T", params := [.abstraction "body" bodyType],
     syntaxPattern := [.terminal "G", .nonTerminal "body"] },
   { label := "H", category := "T", params := [.simple "a" bodySort, .simple "b" bodySort],
     syntaxPattern := [.terminal "H", .nonTerminal "a", .nonTerminal "b"] }]

/-- `X` depends on the two binders above it. -/
def scope : BinderScope := fun name => if name = "X" then [bodySort, bodySort] else []

/-- `^x.^y. body` -/
def twoBinders (body : Pattern) : Pattern := .lambda none (.lambda none body)

/-- `H(#first, #second)` -/
def pair (first second : ℕ) : Pattern := .apply "H" [.bvar first, .bvar second]

/-- An occurrence of `X` with its arguments. -/
def row (site : RulePatternSite) (path : List Nat) (arguments : List Pattern) : MetavariableOccurrence :=
  { name := "X", site, path, arguments }

/-- The binders in order, and exchanged. -/
def inOrder : List Pattern := [.bvar 0, .bvar 1]
def exchanged : List Pattern := [.bvar 1, .bvar 0]

/-! ## A linear matched side -/

/-- `X` read in order at its first occurrence on the left and exchanged at its second, in order on the right. -/
def twiceSpec : RuleBindingSpec :=
  { dependencies := [("X", [bodySort, bodySort])]
    occurrences := [row .left [0, 0, 0] inOrder, row .left [1, 0, 0] exchanged, row .right [0, 0, 0] inOrder] }

/-- `F(^x.^y. X, ^x.^y. X) = G(^x.^y. X)` under `twiceSpec`. -/
def twiceEquation : Equation where
  name := "Twice"
  typeContext := [("X", bodySort)]
  premises := []
  left := .apply "F" [twoBinders (.fvar "X"), twoBinders (.fvar "X")]
  right := .apply "G" [twoBinders (.fvar "X")]
  bindings := some twiceSpec

def twiceLanguage : LanguageDef.Source :=
  { name := "Twice", types := [{ name := "T" }], terms, equations := [twiceEquation], rewrites := [] }

/-- `F(^x.^y. H(#0, #1), ^x.^y. H(#0, #1))` -/
def twiceSource : Pattern := .apply "F" [twoBinders (pair 0 1), twoBinders (pair 0 1)]

/-- `G(^x.^y. H(#0, #1))` -/
def twiceTarget : Pattern := .apply "G" [twoBinders (pair 0 1)]

/-- **The declaration is admitted**, and the matched side of the forward orientation is not linear. -/
theorem twice_admitted_not_linear :
    admittedFor (orientedRule twiceEquation .forward) twiceSpec = true ∧
      ¬ (orientedRule twiceEquation .forward).left.freeFvarNames.Nodup := by
  decide +kernel

theorem twice_read : DeclaredEquationsRead twiceLanguage := by decide +kernel

theorem twice_profile : ReferenceProfile twiceLanguage := by
  intro rule member
  simp [twiceLanguage] at member

theorem twice_aligned : OrientationsAligned twiceLanguage :=
  orientationsAligned_of_check (by decide +kernel)

/-- **Raw comparison accepts a non-instance**: the plain matcher binds `X` once on `twiceSource`. -/
theorem twice_plain_accepts :
    [("X", pair 0 1)] ∈ matchPattern (orientedRule twiceEquation .forward).left twiceSource := by
  simp [orientedRule, twiceEquation, twiceSource, twoBinders, pair, matchPattern, matchArgs, mergeBindings]

/-- **The reference match refuses it**: the second occurrence of `X` reads `H(#1, #0)`. -/
theorem twice_reference_refuses : matchRule (orientedRule twiceEquation .forward) twiceSource = [] := by
  decide +kernel

/-- `F(^x.^y. H(#0, #1), ^x.^y. H(#1, #0))`: the second occurrence exchanges the binders of the first. -/
def exchangedSource : Pattern := .apply "F" [twoBinders (pair 0 1), twoBinders (pair 1 0)]

/-- The plain matcher misses the instance: the two raw subterms differ. -/
theorem exchange_plain_misses : matchPattern (orientedRule twiceEquation .forward).left exchangedSource = [] := by
  simp [orientedRule, twiceEquation, exchangedSource, twoBinders, pair, matchPattern, matchArgs, mergeBindings]

/-- **The reference match reads the instance**, binding `X` to its value at its binding occurrence. -/
theorem exchange_read :
    matchRule (orientedRule twiceEquation .forward) exchangedSource = [[("X", pair 0 1)]] := by
  decide +kernel

/-- **The sorted theory relates the instance to its reduct.** -/
theorem exchange_sorted (relEnv : RelationEnv) :
    SortedEquationInstance (engineBasePremises relEnv) twiceLanguage [] bodySort exchangedSource twiceTarget :=
  ⟨0, .declared (equation := twiceEquation) (orientation := .forward) (scope := scope) (spec := twiceSpec)
    (bindings := [("X", pair 0 1)]) (List.Mem.head _) (by decide) rfl rfl
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by rw [exchange_read]; exact List.mem_singleton_self _)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **So does the reference relation**, by the containment of the sorted theory, repeated metavariables included. -/
theorem exchange_reference (relEnv : RelationEnv) :
    AuthoredEquation relEnv twiceLanguage exchangedSource twiceTarget :=
  authoredEquation_of_sortedEquationInstance twice_profile twice_aligned twice_read (exchange_sorted relEnv)

/-- **The sorted theory does not relate the non-instance**: no orientation matches it to `G(^x.^y. H(#0, #1))`. -/
theorem twice_not_sorted (relEnv : RelationEnv) :
    ¬ SortedEquationInstance (engineBasePremises relEnv) twiceLanguage [] bodySort twiceSource twiceTarget := by
  rintro ⟨_, instance'⟩
  cases instance' with
  | oriented member raw =>
      cases List.mem_singleton.mp (show _ ∈ [twiceEquation] from member)
      exact absurd raw (by decide)
  | declared member _ _ _ _ matched =>
      cases List.mem_singleton.mp (show _ ∈ [twiceEquation] from member)
      have refused : ∀ orientation, matchRule (orientedRule twiceEquation orientation) twiceSource = [] := by
        intro orientation
        cases orientation <;> decide +kernel
      rw [refused] at matched
      cases matched

/-- **The scoped matcher refuses the forward orientation in every ambient context**: it reads `H(#0, #1)` at the first
occurrence of `X` and `H(#1, #0)` at the second. -/
theorem twice_forward_refused (ambient : ℕ) :
    matchRuleAt (orientedRule twiceEquation .forward) twiceSpec ambient twiceSource = [] := by
  have first : 0 < 2 + ambient := by omega
  have second : 1 < 2 + ambient := by omega
  simp [matchRuleAt, Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.matchRuleWithAt, orientedRule, twiceEquation,
    twiceSpec, twiceSource, twoBinders, pair, row, inOrder, exchanged,
    Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.matchAtWith, Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.matchArgsAtWith,
    Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.captureWith?, Mettapedia.OSLF.MeTTaIL.RuleBinding.dependencies?,
    Mettapedia.OSLF.MeTTaIL.RuleBinding.arguments?, Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceDeclared,
    Mettapedia.OSLF.MeTTaIL.RuleBinding.sitePattern?, Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAt?,
    Mettapedia.OSLF.MeTTaIL.RuleBinding.recoverValue?, Mettapedia.OSLF.MeTTaIL.RuleBinding.variableSpine?,
    Mettapedia.OSLF.MeTTaIL.RuleBinding.instantiateValue?, Mettapedia.OSLF.MeTTaIL.RuleBinding.recoveryAssignment,
    Mettapedia.OSLF.MeTTaIL.RuleBinding.occurrenceAssignment, Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.assignWith,
    Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.lookup, Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.literalBodyComparison,
    Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    first, second]

/-- **The reference relation does not relate the two terms.** -/
theorem twice_not_reference (relEnv : RelationEnv) : ¬ AuthoredEquation relEnv twiceLanguage twiceSource twiceTarget := by
  intro authored
  generalize twiceTarget = target at authored
  cases authored with
  | forward member raw =>
      rw [show twiceLanguage.equations = [twiceEquation] from rfl, List.mem_singleton] at member
      subst member
      exact absurd raw (by decide)
  | reverse member raw =>
      rw [show twiceLanguage.equations = [twiceEquation] from rfl, List.mem_singleton] at member
      subst member
      exact absurd raw (by decide)
  | @declared equation orientation ambient _ _ member _ produced =>
      rw [show twiceLanguage.equations = [twiceEquation] from rfl, List.mem_singleton] at member
      subst member
      obtain ⟨-, -, -, spec, captured, declared, -, matched, -⟩ :=
        (mem_applyEquationAt_iff _ _ _ _ _ _).mp produced
      cases orientation with
      | forward =>
          cases (show twiceSpec = spec from Option.some.inj declared)
          rw [twice_forward_refused] at matched
          cases matched
      | reverse =>
          simp [matchRuleAt, Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.matchRuleWithAt, orientedRule, twiceEquation,
            twiceSource, Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching.matchAtWith] at matched
  | premised member _ premised =>
      rw [show twiceLanguage.equations = [twiceEquation] from rfl, List.mem_singleton] at member
      subst member
      exact premised rfl

/-! ## An admitted declaration -/

/-- The exchange of the two binders, with an occurrence row at an address the right side does not have. -/
def straySpec : RuleBindingSpec :=
  { dependencies := [("X", [bodySort, bodySort])]
    occurrences := [row .left [0, 0, 0] inOrder, row .right [0, 0, 0] exchanged, row .right [1] inOrder] }

/-- `G(^x.^y. X) = G(^x.^y. X)` under `straySpec`. -/
def strayEquation : Equation where
  name := "Stray"
  typeContext := [("X", bodySort)]
  premises := []
  left := .apply "G" [twoBinders (.fvar "X")]
  right := .apply "G" [twoBinders (.fvar "X")]
  bindings := some straySpec

def strayLanguage : LanguageDef.Source :=
  { name := "Stray", types := [{ name := "T" }], terms, equations := [strayEquation], rewrites := [] }

/-- `G(^x.^y. H(#0, #1))` -/
def straySource : Pattern := .apply "G" [twoBinders (pair 0 1)]

/-- `G(^x.^y. H(#1, #0))` -/
def strayTarget : Pattern := .apply "G" [twoBinders (pair 1 0)]

/-- **The matched sides are linear, and neither orientation's declaration is admitted.** -/
theorem stray_linear_not_admitted :
    strayEquation.left.freeFvarNames.Nodup ∧ strayEquation.right.freeFvarNames.Nodup ∧
      ∀ orientation spec, (orientedRule strayEquation orientation).bindings = some spec →
        admittedFor (orientedRule strayEquation orientation) spec = false := by
  refine ⟨by decide +kernel, by decide +kernel, fun orientation spec declared => ?_⟩
  cases orientation <;> cases Option.some.inj declared <;> decide +kernel

theorem stray_not_read : ¬ DeclaredEquationsRead strayLanguage := by decide +kernel

theorem stray_profile : ReferenceProfile strayLanguage := by
  intro rule member
  simp [strayLanguage] at member

theorem stray_aligned : OrientationsAligned strayLanguage :=
  orientationsAligned_of_check (by decide +kernel)

/-- **The sorted theory exchanges the binders**: the reduct reads the declaration, which the typing admits. -/
theorem stray_sorted (relEnv : RelationEnv) :
    SortedEquationInstance (engineBasePremises relEnv) strayLanguage [] bodySort straySource strayTarget :=
  ⟨0, .declared (equation := strayEquation) (orientation := .forward) (scope := scope) (spec := straySpec)
    (bindings := [("X", pair 0 1)]) (List.Mem.head _) (by decide) rfl rfl
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **The reference relation does not relate the two terms**: the scoped executor fires no declaration it does not
admit. -/
theorem stray_not_reference (relEnv : RelationEnv) : ¬ AuthoredEquation relEnv strayLanguage straySource strayTarget := by
  intro authored
  generalize strayTarget = target at authored
  cases authored with
  | forward member raw =>
      rw [show strayLanguage.equations = [strayEquation] from rfl, List.mem_singleton] at member
      subst member
      exact absurd raw (by decide)
  | reverse member raw =>
      rw [show strayLanguage.equations = [strayEquation] from rfl, List.mem_singleton] at member
      subst member
      exact absurd raw (by decide)
  | @declared equation orientation ambient _ _ member _ produced =>
      rw [show strayLanguage.equations = [strayEquation] from rfl, List.mem_singleton] at member
      subst member
      obtain ⟨-, -, -, spec, captured, declared, admitted, -⟩ := (mem_applyEquationAt_iff _ _ _ _ _ _).mp produced
      rw [stray_linear_not_admitted.2.2 orientation spec declared] at admitted
      cases admitted
  | premised member _ premised =>
      rw [show strayLanguage.equations = [strayEquation] from rfl, List.mem_singleton] at member
      subst member
      exact premised rfl

end Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls

#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.authoredEquation_of_sortedEquationInstance
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.generator_of_sortedEquationGenerator
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.equationStep_of_sortedEquationContextStep
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.equivalent_of_sortedEquationEquiv
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.scopedFiring_of_declaredTyping
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.twice_not_sorted
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.exchange_sorted
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.exchange_reference
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.twice_plain_accepts
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.twice_not_reference
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.twice_read
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.stray_sorted
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.stray_not_reference
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStepDisciplinesControls.stray_not_read
#print axioms Mettapedia.OSLF.MeTTaIL.Match.matchPatternReading_identity
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_eq_matchPattern
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.matchRule_liftBVars
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureReading_agree
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureReading_closed
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.declaredReading_closed
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.AcrossBinderControls.plain_accepts_capture
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.AcrossBinderControls.plain_misses_instance
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.AcrossBinderControls.plain_not_weakening
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.AcrossBinderControls.reference_refuses_capture
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.AcrossBinderControls.reference_reads_instance
#print axioms Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation.matchRuleAt_of_matchRule
#print axioms Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement.leftByCapture_of_ruleTyping
