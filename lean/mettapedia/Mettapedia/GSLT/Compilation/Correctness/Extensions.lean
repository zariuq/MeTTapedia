module

public import Mettapedia.GSLT.Compilation.Correctness.Presentation
public import Mettapedia.GSLT.Compilation.Correctness.SideConditions
public import Mettapedia.GSLT.Core.ConservativeExtension

/-!
# Specialization: an authored extension stage compiles to the transform step, correctly

A language is a five-field core together with conservative extension stages
(`ConservativeExtension.ExtendedLanguage`). A stage declares judgments and ordered rule schemas over
raw patterns: each schema declares its formals, names at exact binder depths, and its premises and
conclusion are patterns that use those formals, binders and explicit substitution nodes.

**The source relation** (`Derives`): the least set of ground patterns closed under the applications of the
stage's rules. An application of the rule at a position takes arguments valid at the formals' depths,
satisfies the rule's side conditions, and instantiates the premises and the conclusion at those
arguments, exactly as the authored rule checker reads one rule application. For a validated calculus
definition this is the checker's own derivability (`derivation_iff_derives`).

**The compilation** reads each rule schema in the binding signature of raw patterns: a formal becomes a
metavariable whose parameters are the patterns bound above its occurrences, so binders stay native and
instantiation is capture-avoiding substitution. Its side conditions, in solved form, are one assignment of
the formals to themselves (`RawPatterns.solution`): an explicit substitution's result is its body plugged by
its replacement, and an unused binder's body is its result weakened. The rule, with that assignment
substituted, becomes one ordered contextual inference (`elaborate`), and that inference one transform rule
(`Presentation.compile`), at the rule's own position. No side condition is evaluated on the transform step.

**The theorems.**
* `validated_specialization`: for every validated calculus definition whose rules' side conditions are
  solvable, the authored checker derives a pattern exactly when it reads as an object judgment that the
  transform step of the compiled rules answers.
* `language_specialization`, `extension_specialization`: the same for the conservative extension of a
  language definition's core, from `Derives` of the extension's rules; the core is not touched.
* `specialization_one_to_one`: one transform rule per authored rule, at its position, reading back to the
  rule's elaboration. `specialization_traces`: derivations on both sides have the same call traces.
* `StrategySection.kept_le`: a strategy, any choice among the calls, answers only what the compiled
  program answers. `Derives.append_left`, `Derives.append_right`: stages only add derivations.

**Exactly what the class leaves out.**
* Side conditions that are not solvable (`RawPatterns.Solvable`). Two side conditions solving one formal
  differently are an equation between metavariable instances, not a substitution, and a side condition
  reading a formal that another one solves would need the solutions composed in order. `IdentityPremises`
  compiles every side condition, solvable or not, as a premise of an identity head instead.
* Collection rests: they are metavariable positions of another kind, and the authored rule checker refuses
  them too.
* Named binders: a schema or argument whose binder carries a display name has no reading. The authored
  checker requires canonical binder metadata.
* The core's rewrite rules and its declared equations are not compiled by this theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.Extensions

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema)
open Mettapedia.OSLF.Binding (Ctx Term)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn (OrderedRuleSystem)
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.Core.ConservativeExtension (ExtendedLanguage)
open RawPatterns

/-! ## The source: authored derivations of a stage -/

/-- **What a stage's rules derive**: the least set of patterns closed under the application of a rule at
a position, with arguments valid at the formals' depths, its side conditions satisfied, and its premises
and conclusion instantiated at those arguments. -/
inductive Derives (rules : List RuleSchema) : Pattern → Prop
  | rule (index : Fin rules.length) (arguments premises : List Pattern) (conclusion : Pattern) :
      argumentsValidAt rules[index].metavariables arguments = true →
      RuleSchema.sideConditionsHold rules[index] arguments = true →
      InstantiatesList rules[index].metavariables arguments rules[index].premises premises →
      Instantiates rules[index].metavariables arguments rules[index].conclusion conclusion →
      (∀ premise ∈ premises, Derives rules premise) → Derives rules conclusion

/-! ## The class, and the compilation -/

/-- **A rule in the class**: its conclusion and premises read in the signature of raw patterns, and its side
conditions are in solved form. -/
structure Supported (rule : RuleSchema) : Prop where
  conclusion : (translate (schemaFree rule.metavariables) [] rule.conclusion).isSome
  premises : (readPremises rule.metavariables rule.premises).isSome
  sideConditions : Solved rule.metavariables rule.sideConditions

/-- **A rule schema as a contextual inference**: its formals are the metavariables, its premises and
conclusion are read as closed judgments, and the solution of its side conditions is substituted into them.
A schema with a free name not declared at its depth, a named binder or a collection rest has no reading. -/
def elaborate (rule : RuleSchema) : Option (ContextualInference judgmentArity) :=
  (translate (schemaFree rule.metavariables) [] rule.conclusion).bind fun conclusion =>
    (readPremises rule.metavariables rule.premises).map fun premises =>
      ⟨formalFrame rule.metavariables, premises.map (solveJudgment rule.metavariables rule.sideConditions),
        solveJudgment rule.metavariables rule.sideConditions (asJudgment conclusion)⟩

/-- The elaboration of a supported rule. -/
def inference (rule : RuleSchema) (supported : Supported rule) : ContextualInference judgmentArity :=
  ⟨formalFrame rule.metavariables,
    ((readPremises rule.metavariables rule.premises).get supported.premises).map
      (solveJudgment rule.metavariables rule.sideConditions),
    solveJudgment rule.metavariables rule.sideConditions
      (asJudgment ((translate (schemaFree rule.metavariables) [] rule.conclusion).get supported.conclusion))⟩

/-- A supported rule elaborates. -/
theorem elaborate_eq (rule : RuleSchema) (supported : Supported rule) :
    elaborate rule = some (inference rule supported) := by
  obtain ⟨conclusion, conclusionRead⟩ := Option.isSome_iff_exists.mp supported.conclusion
  obtain ⟨premises, premisesRead⟩ := Option.isSome_iff_exists.mp supported.premises
  have conclusionIs := Option.get_of_eq_some supported.conclusion conclusionRead
  have premisesAre := Option.get_of_eq_some supported.premises premisesRead
  unfold elaborate inference
  rw [conclusionIs, premisesAre, conclusionRead, premisesRead]
  rfl

/-- **The presentation of a stage**: one site per authored rule, at its position. -/
abbrev presentation (rules : List RuleSchema) (supported : ∀ rule ∈ rules, Supported rule) :
    Presentation judgmentArity :=
  ⟨Fin rules.length, fun index => inference rules[index] (supported _ (List.getElem_mem index.isLt))⟩

/-- Judgments are their own requests; the answer is that they hold. -/
def label (judgment : Judgment judgmentArity objectFrame) (_ : Unit) : Judgment judgmentArity objectFrame :=
  judgment

theorem label_surjective (judgment : Judgment judgmentArity objectFrame) :
    ∃ (request : Judgment judgmentArity objectFrame) (answer : Unit), label request answer = judgment :=
  ⟨judgment, (), rfl⟩

/-! ## Adequacy of the reading -/

theorem asJudgment_of_readPremises {formals : List (String × Nat)} :
    ∀ {schemas : List Pattern} {premises : List (Judgment judgmentArity (formalFrame formals))},
      readPremises formals schemas = some premises → ∀ premise ∈ premises, ∃ term, premise = asJudgment term
  | [], premises, read => by
      simp only [readPremises, Option.some.injEq] at read
      subst read
      intro _ member
      cases member
  | _ :: _, premises, read => by
      simp only [readPremises, Option.bind_eq_some_iff, Option.map_eq_some_iff] at read
      obtain ⟨term, _, rest, foundRest, rfl⟩ := read
      intro premise member
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨term, rfl⟩
      · exact asJudgment_of_readPremises foundRest premise later

/-- An object judgment of a closed term reads back from its written pattern. -/
theorem objectJudgment?_write (term : Term (Sig objects) [] .pattern) :
    objectJudgment? (writeJudgment noWritten (asJudgment (F := objectFrame) term)) =
      some (asJudgment (F := objectFrame) term) := by
  have readBack := translateAt_untranslate (Γ := []) (s := .pattern) (fun _ member => by cases member) term
  change (translate noFree [] (untranslate noWritten term)).map (asJudgment (F := objectFrame)) = _
  change translate noFree [] (untranslate noWritten term) = some term at readBack
  rw [readBack]
  rfl

variable {rules : List RuleSchema} (supported : ∀ rule ∈ rules, Supported rule)

/-- **The compiled stage derives only authored derivations**: a judgment its presentation derives is
written back to a pattern the stage's rules derive. The arguments of the authored application are the ones
the assignment writes back after the solution of the side conditions, on which the side conditions hold. -/
theorem derives_of_holds {judgment : Judgment judgmentArity objectFrame}
    (holds : (presentation rules supported).Holds judgment) : Derives rules (writeJudgment noWritten judgment) := by
  induction holds with
  | rule site τ _ ih =>
      change Assignment (formalArity rules[site].metavariables) objects at τ
      have inRule : Supported rules[site] := supported _ (List.getElem_mem site.isLt)
      obtain ⟨conclusionTerm, conclusionRead⟩ := Option.isSome_iff_exists.mp inRule.conclusion
      obtain ⟨premiseJudgments, premisesRead⟩ := Option.isSome_iff_exists.mp inRule.premises
      have conclusionIs := Option.get_of_eq_some inRule.conclusion conclusionRead
      have premisesAre := Option.get_of_eq_some inRule.premises premisesRead
      change Derives rules (writeJudgment noWritten (Judgment.instantiate (F := formalFrame rules[site].metavariables)
        (G := objectFrame) τ (solveJudgment rules[site].metavariables rules[site].sideConditions
          (asJudgment (F := formalFrame rules[site].metavariables)
            ((translate (schemaFree rules[site].metavariables) [] rules[site].conclusion).get inRule.conclusion)))))
      rw [conclusionIs, instantiate_solveJudgment]
      change Derives rules (untranslate noWritten (Mettapedia.OSLF.Binding.ContextualFamily.instantiate
        (solved rules[site].metavariables rules[site].sideConditions τ) conclusionTerm))
      have premisesHold : ∀ premise ∈ premiseJudgments,
          Derives rules (writeJudgment noWritten (Judgment.instantiate (G := objectFrame)
            (solved rules[site].metavariables rules[site].sideConditions τ) premise)) := by
        intro premise member
        have member' : solveJudgment rules[site].metavariables rules[site].sideConditions premise ∈
            ((presentation rules supported).rule site).premises := by
          change _ ∈ ((readPremises rules[site].metavariables rules[site].premises).get inRule.premises).map
            (solveJudgment rules[site].metavariables rules[site].sideConditions)
          rw [premisesAre]
          exact List.mem_map_of_mem member
        have derived : Derives rules (writeJudgment noWritten (Judgment.instantiate
            (F := formalFrame rules[site].metavariables) (G := objectFrame) τ
            (solveJudgment rules[site].metavariables rules[site].sideConditions premise))) := ih _ member'
        rw [instantiate_solveJudgment] at derived
        exact derived
      have instantiatedPremises := instantiatesList_writtenPremises rules[site].metavariables
        (solved rules[site].metavariables rules[site].sideConditions τ) premisesRead
      have instantiated := instantiatesAt_written rules[site].metavariables
        (solved rules[site].metavariables rules[site].sideConditions τ) (Γ := [])
        (fun _ member => by cases member) conclusionRead
      refine Derives.rule site _ _ _ (argumentsValidAt_argumentsOf _ _)
        (sideConditions_hold_solved inRule.sideConditions τ) instantiatedPremises instantiated ?_
      intro premise member
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
      exact premisesHold original inside

/-- **Every authored derivation is derived by the compiled stage**: a pattern the stage's rules derive
reads as an object judgment that the presentation derives, at the assignment the application's arguments
give. -/
theorem holds_of_derives {pattern : Pattern} (derived : Derives rules pattern) :
    ∃ judgment, objectJudgment? pattern = some judgment ∧ (presentation rules supported).Holds judgment := by
  induction derived with
  | rule index arguments premises conclusion valid sides instantiatedPremises instantiated _ ih =>
      have inRule : Supported rules[index] := supported _ (List.getElem_mem index.isLt)
      obtain ⟨conclusionTerm, conclusionRead⟩ := Option.isSome_iff_exists.mp inRule.conclusion
      obtain ⟨premiseJudgments, premisesRead⟩ := Option.isSome_iff_exists.mp inRule.premises
      have conclusionIs : (translate (schemaFree rules[index].metavariables) [] rules[index].conclusion).get
          inRule.conclusion = conclusionTerm := Option.get_of_eq_some _ conclusionRead
      have premisesAre : (readPremises rules[index].metavariables rules[index].premises).get inRule.premises =
          premiseJudgments := Option.get_of_eq_some _ premisesRead
      have agree := lookup_solved_assignmentOf inRule.sideConditions valid sides
      have writtenConclusion := written_eq_of_instantiates _ _ agree instantiated conclusionRead
      have writtenPremises := writtenPremises_eq_of_instantiatesList _ _ agree instantiatedPremises premisesRead
      refine ⟨asJudgment (Mettapedia.OSLF.Binding.ContextualFamily.instantiate
        (solved rules[index].metavariables rules[index].sideConditions
          (assignmentOf rules[index].metavariables arguments)) conclusionTerm), ?_, ?_⟩
      · rw [← writtenConclusion]
        exact objectJudgment?_write (Mettapedia.OSLF.Binding.ContextualFamily.instantiate
          (solved rules[index].metavariables rules[index].sideConditions
            (assignmentOf rules[index].metavariables arguments)) conclusionTerm)
      · have holds := Presentation.Holds.rule (G := presentation rules supported) (B := objectFrame)
          (index : (presentation rules supported).Site) (assignmentOf rules[index].metavariables arguments) (by
          intro premise member
          change premise ∈ ((readPremises rules[index].metavariables rules[index].premises).get
            inRule.premises).map (solveJudgment rules[index].metavariables rules[index].sideConditions) at member
          rw [premisesAre] at member
          obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
          obtain ⟨term, rfl⟩ := asJudgment_of_readPremises premisesRead original inside
          show (presentation rules supported).Holds (Judgment.instantiate
            (F := formalFrame rules[index].metavariables) (G := objectFrame)
            (assignmentOf rules[index].metavariables arguments)
            (solveJudgment rules[index].metavariables rules[index].sideConditions (asJudgment term)))
          rw [instantiate_solveJudgment]
          have cited : writeJudgment noWritten (Judgment.instantiate (G := objectFrame)
              (solved rules[index].metavariables rules[index].sideConditions
                (assignmentOf rules[index].metavariables arguments)) (asJudgment term)) ∈ premises := by
            rw [← writtenPremises]
            exact List.mem_map.mpr ⟨_, inside, rfl⟩
          obtain ⟨judgment, read, holds⟩ := ih _ cited
          have same : objectJudgment? (writeJudgment noWritten (Judgment.instantiate (G := objectFrame)
              (solved rules[index].metavariables rules[index].sideConditions
                (assignmentOf rules[index].metavariables arguments)) (asJudgment term))) =
              some (Judgment.instantiate (G := objectFrame)
                (solved rules[index].metavariables rules[index].sideConditions
                  (assignmentOf rules[index].metavariables arguments)) (asJudgment term)) :=
            objectJudgment?_write (Mettapedia.OSLF.Binding.ContextualFamily.instantiate
              (solved rules[index].metavariables rules[index].sideConditions
                (assignmentOf rules[index].metavariables arguments)) term)
          rw [same, Option.some.injEq] at read
          subst read
          exact holds)
        change (presentation rules supported).Holds (Judgment.instantiate
          (F := formalFrame rules[index].metavariables) (G := objectFrame)
          (assignmentOf rules[index].metavariables arguments)
          (solveJudgment rules[index].metavariables rules[index].sideConditions
            (asJudgment (F := formalFrame rules[index].metavariables)
              ((translate (schemaFree rules[index].metavariables) [] rules[index].conclusion).get
                inRule.conclusion)))) at holds
        rw [conclusionIs, instantiate_solveJudgment] at holds
        exact holds

/-- **Adequacy of the reading**: the stage's rules derive a pattern exactly when it reads as an object
judgment that the presentation derives. -/
theorem derives_iff_holds (pattern : Pattern) :
    Derives rules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧ (presentation rules supported).Holds judgment := by
  refine ⟨holds_of_derives supported, ?_⟩
  rintro ⟨judgment, read, holds⟩
  have derived := derives_of_holds supported holds
  obtain ⟨term, found, rfl⟩ := Option.map_eq_some_iff.mp read
  have written : writeJudgment noWritten (asJudgment (F := objectFrame) term) = pattern :=
    untranslate_translate noFree noWritten (fun _ _ _ none => by cases none) found
  rw [← written]
  exact derived

/-! ## The specialization theorem -/

/-- **Specialization**: for a stage whose rules are in the class, a pattern is derived by the stage's rules
exactly when it reads as an object judgment that the transform step of the compiled stage answers. -/
theorem specialization (pattern : Pattern) :
    Derives rules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation rules supported).firings label).calls.leastModel judgment () := by
  rw [derives_iff_holds supported]
  exact exists_congr fun judgment => and_congr_right fun _ =>
    ((presentation rules supported).transform_iff_holds label label_surjective judgment ()).symm

/-- **One authored rule gives one transform rule, at its own position**, and that rule reads back to the
authored rule's reading. -/
theorem specialization_one_to_one :
    (presentation rules supported).compile.Site = Fin rules.length ∧
      ∀ index : Fin rules.length,
        elaborate rules[index] = Presentation.readBack ((presentation rules supported).compile.rule index) :=
  ⟨rfl, fun index => elaborate_eq rules[index] (supported _ (List.getElem_mem index.isLt))⟩

/-- **Derivations correspond, call trace by call trace**, between the transform step of the compiled stage
and the reading of its rules: every node keeps the authored rule's position and the ordered premises. -/
theorem specialization_traces (judgment : Judgment judgmentArity objectFrame)
    (path : OrderedRuleSystem.Trace (Judgment judgmentArity objectFrame) Unit (Fin rules.length)) :
    (∃ proof : ((presentation rules supported).firings label).Derivation judgment (),
        OrderedRuleSystem.Derivation.trace _ proof = path) ↔
      ∃ proof : ((presentation rules supported).inferences label).Derivation judgment (),
        OrderedRuleSystem.Derivation.trace _ proof = path :=
  (presentation rules supported).derivation_trace_iff label judgment () path

/-! ## The authored checker's own derivations -/

open Mettapedia.GSLT.LanguageDef (ValidatedCalculusLanguageDef)

/-- **A rule application, as the authored checker reads it, is an application at a position**: the rule
it looks up is stored in the definition. -/
theorem derives_of_derivation (definition : ValidatedCalculusLanguageDef) {pattern : Pattern}
    (derivation : Derivation definition pattern) : Derives definition.1.rules pattern := by
  refine Derivation.sound_of_ruleApplications (Derives definition.1.rules) ?_ derivation
  intro ruleInstance premises conclusion application derived
  obtain ⟨rule, lookup, valid, sides, instantiatedPremises, instantiated⟩ := application
  have member : rule ∈ definition.1.rules := by
    unfold Mettapedia.GSLT.LanguageDef.CalculusLanguageDef.lookupRule? at lookup
    exact List.mem_of_find?_eq_some lookup
  obtain ⟨index, inside, stored⟩ := List.getElem_of_mem member
  subst stored
  exact Derives.rule ⟨index, inside⟩ ruleInstance.arguments premises conclusion valid sides instantiatedPremises
    instantiated derived

theorem derivationList_of_forall (definition : ValidatedCalculusLanguageDef) :
    ∀ {premises : List Pattern}, (∀ premise ∈ premises, Nonempty (Derivation definition premise)) →
      Nonempty (DerivationList definition premises)
  | [], _ => ⟨.nil⟩
  | premise :: premises, each => by
      obtain ⟨head⟩ := each premise (List.mem_cons_self ..)
      obtain ⟨tail⟩ := derivationList_of_forall definition fun other member =>
        each other (List.mem_cons_of_mem _ member)
      exact ⟨.cons head tail⟩

/-- **An application at a position is a rule application of the authored checker**: in a validated
definition, the stored rule is the one its identifier looks up. -/
theorem derivation_of_derives (definition : ValidatedCalculusLanguageDef) {pattern : Pattern}
    (derived : Derives definition.1.rules pattern) : Nonempty (Derivation definition pattern) := by
  induction derived with
  | rule index arguments premises conclusion valid sides instantiatedPremises instantiated _ ih =>
      have lookup := lookupRule?_eq_some_of_mem definition (List.getElem_mem index.isLt)
      obtain ⟨children⟩ := derivationList_of_forall definition ih
      exact ⟨.byRule ⟨definition.1.rules[index].id, arguments⟩
        (.intro definition.1.rules[index] lookup valid sides instantiatedPremises instantiated) children⟩

/-- The authored checker derives exactly what the rules derive at their positions. -/
theorem derivation_iff_derives (definition : ValidatedCalculusLanguageDef) (pattern : Pattern) :
    Nonempty (Derivation definition pattern) ↔ Derives definition.1.rules pattern :=
  ⟨fun ⟨derivation⟩ => derives_of_derivation definition derivation, derivation_of_derives definition⟩

/-- **Specialization from the authored checker**: for a validated calculus definition whose rules are in
the class, the authored checker derives a pattern exactly when it reads as an object judgment that the
transform step of the compiled rules answers. -/
theorem calculus_specialization (definition : ValidatedCalculusLanguageDef)
    (supported : ∀ rule ∈ definition.1.rules, Supported rule) (pattern : Pattern) :
    Nonempty (Derivation definition pattern) ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation _ supported).firings label).calls.leastModel judgment () :=
  (derivation_iff_derives definition pattern).trans (specialization supported pattern)

/-- **A rule the authored checker validates is in the class once its side conditions are solvable.** -/
theorem supported_of_isValidIn {definition : Mettapedia.GSLT.LanguageDef.CalculusLanguageDef} (rule : RuleSchema)
    (valid : RuleSchema.isValidIn definition rule = true)
    (solvable : Solvable rule.metavariables rule.sideConditions) : Supported rule := by
  have locallyValid : RuleSchema.isLocallyValid rule = true := by
    simp only [RuleSchema.isValidIn, Bool.and_eq_true] at valid
    exact valid.1
  exact ⟨(reads_of_locallyValid rule locallyValid).1, (reads_of_locallyValid rule locallyValid).2,
    solved_of_isValidIn valid solvable⟩

/-- Every rule of a validated calculus definition whose side conditions are solvable is in the class. -/
theorem supported_of_validated (definition : ValidatedCalculusLanguageDef)
    (solvable : ∀ rule ∈ definition.1.rules, Solvable rule.metavariables rule.sideConditions) :
    ∀ rule ∈ definition.1.rules, Supported rule := fun rule member =>
  supported_of_isValidIn rule (rule_isValidIn_of_mem definition member) (solvable rule member)

/-- **The specialization theorem for authored calculi.** For every validated calculus definition whose
rules' side conditions are solvable, the authored rule checker derives a pattern exactly when the pattern
reads as an object judgment that the transform step of the compiled rules answers. -/
theorem validated_specialization (definition : ValidatedCalculusLanguageDef)
    (solvable : ∀ rule ∈ definition.1.rules, Solvable rule.metavariables rule.sideConditions)
    (pattern : Pattern) :
    Nonempty (Derivation definition pattern) ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation _ (supported_of_validated definition solvable)).firings label).calls.leastModel
          judgment () :=
  calculus_specialization definition (supported_of_validated definition solvable) pattern

/-! ## Strategies are sub-relations

The compilation fixes no strategy: every rule occurrence, every instance and every choice of premise
citations is a call. A strategy keeps some of these calls; whatever it keeps, it answers only what the
compiled program answers. -/

namespace StrategySection

open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn (Program)

variable {S : Mettapedia.OSLF.Binding.Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
  (G : Presentation arity) {B : Frame S} {Request Value : Type} [DecidableEq Value]
  (label : Request → Value → Judgment arity B)

/-- **The calls a strategy keeps**: a predicate on calls, deciding some choice points. -/
def keptFirings (keep : ∀ {q : Request} {v : Value}, G.Call label q v → Prop) :
    OrderedRuleSystem Request Value G.Site where
  Rule answer := {call : G.Call label answer.1 answer.2 // keep call}
  premises call := call.1.choice.premises
  site call := call.1.site

/-- **A strategy is a sub-relation**: whatever calls it keeps, its transform step answers only what the
transform step of the compiled program answers. -/
theorem kept_le (keep : ∀ {q : Request} {v : Value}, G.Call label q v → Prop) :
    (keptFirings G label keep).calls.leastModel ≤ (G.firings label).calls.leastModel := by
  apply Program.leastModel_le
  rintro q v ⟨site, body, ⟨value, ⟨call, _⟩, rfl, rfl⟩, holds⟩
  rw [← Program.consequence_leastModel]
  exact ⟨call.site, _, ⟨value, call, rfl, rfl⟩, holds⟩

end StrategySection

/-! ## Over a core: the extension stage of an extended language -/

/-- **Specialization over a core**: for an extended language whose extension's rules are in the class, a
pattern is derived by the extension exactly when it reads as an object judgment that the transform step
of the compiled extension answers. The core is not touched by the compilation. -/
theorem extension_specialization (extended : ExtendedLanguage)
    (supported : ∀ rule ∈ extended.extension.newRules, Supported rule) (pattern : Pattern) :
    Derives extended.extension.newRules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation _ supported).firings label).calls.leastModel judgment () :=
  specialization supported pattern

/-- **Specialization over a language definition**: the same, for the conservative extension of the core
of a language definition. -/
theorem language_specialization (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef)
    (extension : Mettapedia.GSLT.Core.ConservativeExtension.Extension
      (Mettapedia.GSLT.Core.ConservativeExtension.coreOf language))
    (supported : ∀ rule ∈ extension.newRules, Supported rule) (pattern : Pattern) :
    Derives extension.newRules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation _ supported).firings label).calls.leastModel judgment () :=
  extension_specialization ⟨_, extension⟩ supported pattern

/-! ## Stages -/

/-- Derivation grows with the rules: a stage's derivations survive appending further rules. -/
theorem Derives.append_right {rules : List RuleSchema} (more : List RuleSchema) {pattern : Pattern}
    (derived : Derives rules pattern) : Derives (rules ++ more) pattern := by
  induction derived with
  | rule index arguments premises conclusion valid sides instantiatedPremises instantiated _ ih =>
      let position : Fin (rules ++ more).length :=
        ⟨index.1, by rw [List.length_append]; exact Nat.lt_of_lt_of_le index.2 (Nat.le_add_right _ _)⟩
      have same : (rules ++ more)[position] = rules[index] := by
        simp only [Fin.getElem_fin, position]
        exact List.getElem_append_left index.2
      refine Derives.rule position arguments premises conclusion ?_ ?_ ?_ ?_ ih
      · rw [same]; exact valid
      · rw [same]; exact sides
      · rw [same]; exact instantiatedPremises
      · rw [same]; exact instantiated

/-- Derivation grows with the rules on the other side. -/
theorem Derives.append_left {rules : List RuleSchema} (before : List RuleSchema) {pattern : Pattern}
    (derived : Derives rules pattern) : Derives (before ++ rules) pattern := by
  induction derived with
  | rule index arguments premises conclusion valid sides instantiatedPremises instantiated _ ih =>
      let position : Fin (before ++ rules).length :=
        ⟨before.length + index.1, by rw [List.length_append]; omega⟩
      have same : (before ++ rules)[position] = rules[index] := by
        simp only [Fin.getElem_fin, position]
        rw [List.getElem_append_right (by omega)]
        simp
      refine Derives.rule position arguments premises conclusion ?_ ?_ ?_ ?_ ih
      · rw [same]; exact valid
      · rw [same]; exact sides
      · rw [same]; exact instantiatedPremises
      · rw [same]; exact instantiated

#print axioms derives_iff_holds
#print axioms specialization
#print axioms specialization_one_to_one
#print axioms specialization_traces
#print axioms extension_specialization
#print axioms calculus_specialization
#print axioms validated_specialization
#print axioms StrategySection.kept_le
#print axioms derivation_iff_derives

end Mettapedia.GSLT.Compilation.Correctness.Extensions
