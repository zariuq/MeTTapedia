module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStepEquations

/-!
# Unconditional equations: the engine's instances are the authored ones, aligned or not

On a presentation whose equations have no premises, the engine's equation instances (`EquationInstance`) are exactly
the authored ones (`AuthoredEquation`), with no alignment hypothesis. An equation that plain substitution reads
(`keepsPlace`) is instantiated in place by both; one that moves a value across a binder is read by both in the
orientations that keep its captures, the engine's moving instance lifting each value as the authored instance does; a
declared one is read by both through its declaration (`declaredInstanceAt_iff_applyEquationAt`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.Unconditional

open Syntax Match Engine ContextualStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics (EquationInstance EquationInstanceAt EquationGenerator
  EquationContextStep EquationEquiv keepsPlace keepsPlace_parts declaredInstanceAt_iff_applyEquationAt)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)

variable {relEnv : RelationEnv} {language : LanguageDef.Source}

/-- **On unconditional equations, the engine's instances are the authored ones.** -/
theorem authoredEquation_iff (unconditional : UnconditionalEquations language) {source target : Pattern} :
    EquationInstance (engineBasePremises relEnv) language source target ↔
      AuthoredEquation relEnv language source target := by
  constructor
  · rintro ⟨fuel, instanceEvidence⟩
    cases instanceEvidence with
    | @forward equation _ _ initial final member _ matched premises targetEq plain =>
        obtain ⟨⟨read, -⟩, forwardRight, -⟩ := keepsPlace_parts plain
        have valid : Fixed.PremisesValid relEnv language (captureSitesOf equation.left equation.premises) initial
            equation.premises [] final := by
          rw [unconditional equation member] at premises ⊢
          cases premises
          exact .nil _
        rw [← targetEq, ← applyBindingsScoped_eq_applyBindings_of_notDeeper
          (captureSitesOf equation.left equation.premises) final 0 equation.right forwardRight]
        exact .forward member read matched valid
    | @reverse equation _ _ initial final member _ matched premises targetEq plain =>
        obtain ⟨⟨-, read⟩, -, reverseLeft⟩ := keepsPlace_parts plain
        have valid : Fixed.PremisesValid relEnv language (captureSitesOf equation.right equation.premises) initial
            equation.premises [] final := by
          rw [unconditional equation member] at premises ⊢
          cases premises
          exact .nil _
        rw [← targetEq, ← applyBindingsScoped_eq_applyBindings_of_notDeeper
          (captureSitesOf equation.right equation.premises) final 0 equation.left reverseLeft]
        exact .reverse member read matched valid
    | @moving equation orientation _ _ initial final member _ read matched premises targetEq =>
        rw [unconditional equation member] at premises targetEq
        cases premises
        have valid : ∀ sites : Pattern, Fixed.PremisesValid relEnv language sites initial [] [] initial :=
          fun _ => .nil _
        subst targetEq
        cases orientation with
        | forward =>
            have premiseFree := unconditional equation member
            exact premiseFree ▸ .forward member read matched (premiseFree ▸ valid _)
        | reverse =>
            have premiseFree := unconditional equation member
            exact premiseFree ▸ .reverse member read matched (premiseFree ▸ valid _)
    | @declared equation orientation ambient _ _ member notRaw declaredAt =>
        exact .declared member notRaw
          ((declaredInstanceAt_iff_applyEquationAt (unconditional equation member)).mp declaredAt)
  · intro authored
    cases authored with
    | @forward equation _ initial final witnesses member read matched valid =>
        have premises : PremisesAt (engineBasePremises relEnv) language 0 initial equation.premises final := by
          rw [unconditional equation member] at valid ⊢
          cases valid
          exact .nil _
        cases plain : keepsPlace equation with
        | true =>
            obtain ⟨-, forwardRight, -⟩ := keepsPlace_parts plain
            rw [applyBindingsScoped_eq_applyBindings_of_notDeeper _ final 0 equation.right forwardRight]
            exact ⟨0, .forward member (readsRaw_of_readsOriented read) matched premises rfl plain⟩
        | false => exact ⟨0, .moving (orientation := .forward) member plain read matched premises rfl⟩
    | @reverse equation _ initial final witnesses member read matched valid =>
        have premises : PremisesAt (engineBasePremises relEnv) language 0 initial equation.premises final := by
          rw [unconditional equation member] at valid ⊢
          cases valid
          exact .nil _
        cases plain : keepsPlace equation with
        | true =>
            obtain ⟨-, -, reverseLeft⟩ := keepsPlace_parts plain
            rw [applyBindingsScoped_eq_applyBindings_of_notDeeper _ final 0 equation.left reverseLeft]
            exact ⟨0, .reverse member (readsRaw_of_readsOriented read) matched premises rfl plain⟩
        | false => exact ⟨0, .moving (orientation := .reverse) member plain read matched premises rfl⟩
    | @declared equation orientation ambient _ _ member notRaw applied =>
        exact ⟨0, .declared member notRaw
          ((declaredInstanceAt_iff_applyEquationAt (unconditional equation member)).mpr applied)⟩
    | @premised equation _ _ _ _ _ member _ premised _ =>
        exact absurd (unconditional equation member) premised

theorem generator_iff (unconditional : UnconditionalEquations language) {source target : Pattern} :
    EquationGenerator (engineBasePremises relEnv) language source target ↔ Generator relEnv language source target :=
  or_congr (authoredEquation_iff unconditional) Iff.rfl

theorem equationStep_iff (unconditional : UnconditionalEquations language) {source target : Pattern} :
    EquationContextStep (engineBasePremises relEnv) language source target ↔
      EquationStep relEnv language source target := by
  constructor
  · intro step
    cases step with
    | inContext context generator => exact .inContext context ((generator_iff unconditional).mp generator)
  · intro step
    cases step with
    | inContext context generator => exact .inContext context ((generator_iff unconditional).mpr generator)

/-- **On unconditional equations, the engine's equivalence modulo the equations is the authored one.** -/
theorem equivalent_iff (unconditional : UnconditionalEquations language) {source target : Pattern} :
    EquationEquiv (engineBasePremises relEnv) language source target ↔ OnePass.Equivalent relEnv language source target :=
  ⟨fun related => Relation.EqvGen.mono (fun _ _ step => (equationStep_iff unconditional).mp step) _ _ related,
    fun related => Relation.EqvGen.mono (fun _ _ step => (equationStep_iff unconditional).mpr step) _ _ related⟩

/-- With structural laws alone a single literal pass and the least
closure agree. Authored laws may compare repeated captures. -/
theorem onePass_iff (none : language.equations = []) {s t : Pattern} :
    OnePass.Equivalent relEnv language s t ↔ Equivalent relEnv language s t := by
  unfold Equivalent
  rw [equivalentSetoid_structural _ _ none]
  rfl

theorem step_of_representative (unconditional : UnconditionalEquations language)
    {s u t : Pattern} (eq : OnePass.Equivalent relEnv language s u)
    (step : Step relEnv language u t) : StepModulo relEnv language s t :=
  ⟨u, t, literal_inclusion relEnv language unconditional eq,
    stepWith_equational_of_presentation _ step, (equivalentSetoid relEnv language).iseqv.refl _⟩

#print axioms step_of_representative

/-- Internal equality has no effect on a fixed-input witness if
the generated equivalence is diagonal. -/
theorem fixed_valid_iff (free : language.isEquationFree = true) {s t : Pattern} (w : Witness) :
    Fixed.StepValid relEnv language s w t (declaredBoundaryPolicy relEnv language) ↔
      Fixed.StepValid relEnv language s w t := by
  rw [declaredBoundaryPolicy_structural relEnv language
    (Mettapedia.GSLT.LanguageDef.EquationSemantics.equations_eq_nil_of_isEquationFree free)]
  exact ⟨stepValid_presentation_of_equational
    (fun _ _ => equivalent_iff_eq_of_isEquationFree free) w,
    stepValid_equational_of_presentation _ w⟩

theorem fixed_step_iff (free : language.isEquationFree = true) {s t : Pattern} :
    Fixed.StepWith (declaredBoundaryPolicy relEnv language) relEnv language s t ↔
      Fixed.Step relEnv language s t :=
  exists_congr fun w => fixed_valid_iff free w

theorem fixed_modulo_iff (free : language.isEquationFree = true) {s t : Pattern} :
    OnePass.StepModuloWith relEnv language (declaredBoundaryPolicy relEnv language) s t ↔
      Fixed.Step relEnv language s t := by
  simp only [OnePass.StepModuloWith, equivalent_iff_eq_of_isEquationFree free,
    fixed_step_iff free]
  constructor
  · rintro ⟨_,_,rfl,h,rfl⟩
    exact h
  · intro h
    exact ⟨s,t,rfl,h,rfl⟩

#print axioms fixed_modulo_iff

namespace Controls

def ty : TypeExpr := .base "T"
def nullary (name : String) : GrammarRule :=
  { label := name, category := "T", params := [], syntaxPattern := [] }
def unary (name : String) : GrammarRule :=
  { label := name, category := "T", params := [.simple "x" ty], syntaxPattern := [] }
def pairRule : GrammarRule :=
  { label := "Pair", category := "T", params := [.simple "a" ty, .simple "b" ty], syntaxPattern := [] }
def absRule : GrammarRule :=
  { label := "Abs", category := "T", params := [.abstraction "body" (.arrow ty ty)], syntaxPattern := [] }

def nounA : Pattern := .apply "A" []
def nounB : Pattern := .apply "B" []

/-- `Pair(x, y) = Pair(y, x)`: plain substitution reads it. -/
def swap : Equation where
  name := "swap"
  typeContext := [("x", ty), ("y", ty)]
  premises := []
  left := .apply "Pair" [.fvar "x", .fvar "y"]
  right := .apply "Pair" [.fvar "y", .fvar "x"]

/-- `Wrap(x) = Abs(λ.x)`: the value moves under a binder from left to right, and would leave it from right to left. -/
def lift : Equation where
  name := "lift"
  typeContext := [("x", ty)]
  premises := []
  left := .apply "Wrap" [.fvar "x"]
  right := .apply "Abs" [.lambda none (.fvar "x")]

def equational : LanguageDef.Source :=
  { LanguageDef.Source.empty "equational" with
    types := [{ name := "T" }], terms := [pairRule, absRule, unary "Wrap", nullary "A", nullary "B"],
    equations := [swap, lift] }

private theorem unconditional : UnconditionalEquations equational := by
  intro equation member
  simp only [equational, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl <;> rfl

/-- **Positive**: `Pair(A, B)` and `Pair(B, A)` are an authored instance of the swap, so an engine instance. -/
theorem swap_instance :
    AuthoredEquation RelationEnv.empty equational (.apply "Pair" [nounA, nounB]) (.apply "Pair" [nounB, nounA]) ∧
      EquationInstance (engineBasePremises RelationEnv.empty) equational (.apply "Pair" [nounA, nounB])
        (.apply "Pair" [nounB, nounA]) := by
  have authored := AuthoredEquation.forward (relEnv := RelationEnv.empty) (language := equational) (equation := swap)
    (source := .apply "Pair" [nounA, nounB]) (initial := [("y", nounB), ("x", nounA)])
    (final := [("y", nounB), ("x", nounA)]) (witnesses := [])
    List.mem_cons_self (by decide_cbv) (by decide_cbv) (.nil _)
  have target : applyBindingsScoped (captureSitesOf swap.left swap.premises) [("y", nounB), ("x", nounA)] 0
      swap.right = .apply "Pair" [nounB, nounA] := by decide_cbv
  rw [target] at authored
  exact ⟨authored, (authoredEquation_iff unconditional).mpr authored⟩

/-- **Positive, without alignment**: `lift` is not aligned, since its reverse orientation would take the value out from
under the binder, yet `Wrap(A)` and `Abs(λ.A)` are an authored instance of it, so an engine instance: the engine's
moving instance lifts the value as the authored one does. -/
theorem lift_instance_unaligned :
    ¬ EquationsAligned equational ∧
      AuthoredEquation RelationEnv.empty equational (.apply "Wrap" [nounA]) (.apply "Abs" [.lambda none nounA]) ∧
      EquationInstance (engineBasePremises RelationEnv.empty) equational (.apply "Wrap" [nounA])
        (.apply "Abs" [.lambda none nounA]) := by
  have unaligned : ¬ EquationsAligned equational := fun aligned =>
    absurd (aligned lift (by simp [equational])) (by decide_cbv)
  have authored := AuthoredEquation.forward (relEnv := RelationEnv.empty) (language := equational) (equation := lift)
    (source := .apply "Wrap" [nounA]) (initial := [("x", nounA)]) (final := [("x", nounA)]) (witnesses := [])
    (by simp [equational]) (by decide_cbv) (by decide_cbv) (.nil _)
  have target : applyBindingsScoped (captureSitesOf lift.left lift.premises) [("x", nounA)] 0 lift.right =
      .apply "Abs" [.lambda none nounA] := by decide_cbv
  rw [target] at authored
  exact ⟨unaligned, authored, (authoredEquation_iff unconditional).mpr authored⟩

/-- **Negative**: the orientation of `lift` that would take a value out from under its binder is read by neither:
`Abs(λ.#0)`, whose value uses the binder, has no authored instance and no engine instance. -/
theorem lift_reverse_unread (target : Pattern) :
    ¬ AuthoredEquation RelationEnv.empty equational (.apply "Abs" [.lambda none (.bvar 0)]) target ∧
      ¬ EquationInstance (engineBasePremises RelationEnv.empty) equational (.apply "Abs" [.lambda none (.bvar 0)])
        target := by
  have none : ¬ AuthoredEquation RelationEnv.empty equational (.apply "Abs" [.lambda none (.bvar 0)]) target := by
    intro authored
    cases authored with
    | @forward equation _ _ _ _ member _ matched _ =>
        simp only [equational, List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl <;> exact absurd matched (by decide_cbv)
    | @reverse equation _ _ _ _ member read matched _ =>
        simp only [equational, List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl
        · exact absurd matched (by decide_cbv)
        · exact absurd read (by decide_cbv)
    | @declared equation _ _ _ _ member notRaw _ =>
        simp only [equational, List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl <;> exact absurd notRaw (by decide_cbv)
    | @premised equation _ _ _ _ _ member notRaw _ _ =>
        simp only [equational, List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl <;> exact absurd notRaw (by decide_cbv)
  exact ⟨none, fun engine => none ((authoredEquation_iff unconditional).mp engine)⟩

end Controls

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.Unconditional

#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.Unconditional.authoredEquation_iff
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.Unconditional.equivalent_iff
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.Unconditional.Controls.swap_instance
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.Unconditional.Controls.lift_instance_unaligned
#print axioms Mettapedia.OSLF.MeTTaIL.ReferenceStep.Unconditional.Controls.lift_reverse_unread
