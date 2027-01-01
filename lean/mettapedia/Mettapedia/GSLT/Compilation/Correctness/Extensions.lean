module

public import Mettapedia.GSLT.Compilation.Correctness.Presentation
public import Mettapedia.GSLT.Compilation.Correctness.SideConditions
public import Mettapedia.GSLT.Core.ConservativeExtension
public import Mettapedia.GSLT.Core.InferenceColimits

/-!
# Specialization: an authored extension stage compiles to the transform step, correctly

A language is a five-field presentation together with conservative extension stages
(`ConservativeExtension.ExtendedLanguage`). A stage declares judgments and ordered rule schemas over
raw patterns: each schema declares its formals, names at exact binder depths, and its premises and
conclusion are patterns that use those formals, binders and explicit substitution nodes.

The source relation `Derives` is the closed consequence relation of the finitary inference theory
of the stage's rules. The same theory admits arbitrary external hypotheses. An application of the rule at a position takes arguments valid at the formals' depths,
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
* `CallPruning.kept_le`: pruning a set of calls can only remove derivable answers. `Derives.append_left`, `Derives.append_right`: stages only add derivations.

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

/-- An authored instance records the side conditions at the very
arguments used in all ordinary premises and in the conclusion. -/
structure Applies (rule : RuleSchema) (arguments premises : List Pattern) (conclusion : Pattern) : Prop where
  valid : argumentsValidAt rule.metavariables arguments = true
  sides : RuleSchema.sideConditionsHold rule arguments = true
  premises : InstantiatesList rule.metavariables arguments rule.premises premises
  conclusion : Instantiates rule.metavariables arguments rule.conclusion conclusion

/-- The finitary inference theory of a list of schemas. Its premises are
ordered and may repeat. The site and arguments witness the selected rule. -/
def theory (rules : List RuleSchema) : InferenceTheory where
  Judgment := Pattern
  rule x ps := ∃ i : Fin rules.length, ∃ args, Applies rules[i] args ps x

/-- Closed consequences of the stage, with no external hypotheses. -/
def Derives (rules : List RuleSchema) (x : Pattern) : Prop := (theory rules).Holds x

/-- Introduce a rule at its chosen list position. -/
theorem Derives.rule {rules : List RuleSchema} (index : Fin rules.length)
    (arguments premises : List Pattern) (conclusion : Pattern)
    (valid : argumentsValidAt rules[index].metavariables arguments = true)
    (sides : RuleSchema.sideConditionsHold rules[index] arguments = true)
    (inputs : InstantiatesList rules[index].metavariables arguments rules[index].premises premises)
    (output : Instantiates rules[index].metavariables arguments rules[index].conclusion conclusion)
    (children : ∀ premise ∈ premises, Derives rules premise) : Derives rules conclusion :=
  InferenceTheory.Derives.infer (S := theory rules) (ps := premises)
    ⟨index, arguments, valid, sides, inputs, output⟩ children

/-- Invert a closed proof at its selected rule occurrence. -/
theorem Derives.last {rules : List RuleSchema} {x : Pattern} (proof : Derives rules x) :
    ∃ i : Fin rules.length, ∃ args ps, Applies rules[i] args ps x ∧ ∀ p ∈ ps, Derives rules p := by
  refine InferenceTheory.Derives.casesOn (S := theory rules) (Γ := fun _ => False)
    (motive := fun x _ => ∃ i : Fin rules.length, ∃ args ps, Applies rules[i] args ps x ∧
      ∀ p ∈ ps, Derives rules p) proof (fun h => h.elim) ?_
  rintro _ _ ⟨i, args, yes⟩ children
  exact ⟨i, args, _, yes, children⟩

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

/-- The same open judgment and ordered premises occur in both compilation
strategies, before solving side conditions or emitting tests for them. -/
abbrev headOf (r : RuleSchema)
    (h : (translate (schemaFree r.metavariables) [] r.conclusion).isSome) :=
  asJudgment (F := formalFrame r.metavariables)
    ((translate (schemaFree r.metavariables) [] r.conclusion).get h)

abbrev bodyOf (r : RuleSchema) (h : (readPremises r.metavariables r.premises).isSome) :=
  (readPremises r.metavariables r.premises).get h

/-- The elaboration of a supported rule. -/
def inference (rule : RuleSchema) (supported : Supported rule) : ContextualInference judgmentArity :=
  ⟨formalFrame rule.metavariables,
    (bodyOf rule supported.premises).map (solveJudgment rule.metavariables rule.sideConditions),
    solveJudgment rule.metavariables rule.sideConditions (headOf rule supported.conclusion)⟩

/-- A supported rule elaborates. -/
theorem elaborate_eq (rule : RuleSchema) (supported : Supported rule) :
    elaborate rule = some (inference rule supported) := by
  unfold elaborate
  rw [← Option.some_get supported.conclusion, ← Option.some_get supported.premises]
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

/-- Reading and writing a ground object are inverse on the reader's domain. -/
theorem write_of_read {x : Pattern} {j : Judgment judgmentArity objectFrame}
    (read : objectJudgment? x = some j) : writeJudgment noWritten j = x := by
  obtain ⟨term, found, rfl⟩ := Option.map_eq_some_iff.mp read
  exact untranslate_translate noFree noWritten (fun _ _ _ none => by cases none) found

/-- Compare an entire instance before closing the rules. Even repeated
premises and unsupported hypotheses are compared in order. -/
theorem instance_iff (r : RuleSchema)
    (head : (translate (schemaFree r.metavariables) [] r.conclusion).isSome)
    (body : (readPremises r.metavariables r.premises).isSome)
    (σ : Assignment (formalArity r.metavariables) objects) {args ps : List Pattern} {x : Pattern}
    (agree : ∀ n k, lookupArgumentAt? r.metavariables (argumentsOf _ σ) n k =
      lookupArgumentAt? r.metavariables args n k) :
    InstantiatesList r.metavariables args r.premises ps ∧
        Instantiates r.metavariables args r.conclusion x ↔
      (bodyOf r body).map (fun p => writeJudgment noWritten (p.instantiate (G := objectFrame) σ)) = ps ∧
        objectJudgment? x = some ((headOf r head).instantiate (G := objectFrame) σ) := by
  have found := (Option.some_get head).symm
  have inputs := (Option.some_get body).symm
  constructor
  · rintro ⟨children, conclusion⟩
    refine ⟨writtenPremises_eq_of_instantiatesList _ σ agree children inputs, ?_⟩
    rw [← written_eq_of_instantiates _ σ agree conclusion found]
    exact objectJudgment?_write (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ
      ((translate (schemaFree r.metavariables) [] r.conclusion).get head))
  · rintro ⟨rfl, read⟩
    rw [← write_of_read read]
    exact ⟨instantiatesListAt_congr agree (instantiatesList_writtenPremises _ σ inputs),
      instantiatesAt_congr agree
        (instantiatesAt_written _ σ (Γ := []) (fun _ m => by cases m) found)⟩

variable {rules : List RuleSchema}

/-- A realization of one listed rule closes the source at the written
instance. The side-condition checks remain the caller's responsibility. -/
theorem Derives.of_assignment (i : Fin rules.length)
    (head : (translate (schemaFree rules[i].metavariables) [] rules[i].conclusion).isSome)
    (body : (readPremises rules[i].metavariables rules[i].premises).isSome)
    (σ : Assignment (formalArity rules[i].metavariables) objects)
    (sides : RuleSchema.sideConditionsHold rules[i] (argumentsOf _ σ) = true)
    (children : ∀ p : Judgment judgmentArity (formalFrame rules[i].metavariables),
      p ∈ bodyOf rules[i] body → Derives rules (writeJudgment noWritten (p.instantiate (G := objectFrame) σ))) :
    Derives rules (writeJudgment noWritten ((headOf rules[i] head).instantiate (G := objectFrame) σ)) := by
  have applied := (instance_iff rules[i] head body σ (args := argumentsOf _ σ)
    (fun _ _ => rfl)).mpr ⟨rfl, objectJudgment?_write (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ
      ((translate (schemaFree rules[i].metavariables) [] rules[i].conclusion).get head))⟩
  refine .rule i _ _ _ (argumentsValidAt_argumentsOf _ σ) sides applied.1 applied.2 ?_
  simpa only [List.forall_mem_map] using children

/-- Interpret the source in any predicate on object judgments. The local
rule chooses a contextual assignment agreeing at every declared depth.
Such a choice can incorporate a solved substitution. -/
theorem Derives.interpret (P : Judgment judgmentArity objectFrame → Prop)
    (head : ∀ i : Fin rules.length,
      (translate (schemaFree rules[i].metavariables) [] rules[i].conclusion).isSome)
    (body : ∀ i : Fin rules.length, (readPremises rules[i].metavariables rules[i].premises).isSome)
    (apply : ∀ (i : Fin rules.length) args,
      argumentsValidAt rules[i].metavariables args = true → RuleSchema.sideConditionsHold rules[i] args = true →
      ∃ σ : Assignment (formalArity rules[i].metavariables) objects,
        (∀ n k, lookupArgumentAt? rules[i].metavariables (argumentsOf _ σ) n k =
          lookupArgumentAt? rules[i].metavariables args n k) ∧
        ((∀ p : Judgment judgmentArity (formalFrame rules[i].metavariables),
            p ∈ bodyOf rules[i] (body i) → P (p.instantiate σ)) →
          P ((headOf rules[i] (head i)).instantiate σ)))
    {x : Pattern} (proof : Derives rules x) : ∃ j, objectJudgment? x = some j ∧ P j := by
  refine InferenceTheory.Derives.rec (S := theory rules) (Γ := fun _ => False)
    (motive := fun x _ => ∃ j, objectJudgment? x = some j ∧ P j) (fun h => h.elim) ?_ proof
  · intro x ps app _ ih
    obtain ⟨i, args, ok, tests, children, conclusion⟩ := app
    obtain ⟨σ, agree, close⟩ := apply i args ok tests
    obtain ⟨written, read⟩ := (instance_iff _ (head i) (body i) σ agree).mp ⟨children, conclusion⟩
    refine ⟨_, read, close ?_⟩
    intro p mem
    obtain ⟨term, rfl⟩ := asJudgment_of_readPremises (Option.some_get (body i)).symm p mem
    obtain ⟨j, same, pj⟩ := ih _ (written ▸ List.mem_map_of_mem mem)
    have eq := Option.some.inj ((objectJudgment?_write
      (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ term)).symm.trans same)
    exact (congrArg P eq).mpr pj

variable (supported : ∀ rule ∈ rules, Supported rule)

/-- Each compiled instance writes the assignment after its solution,
at which every side condition holds. -/
theorem derives_of_holds {judgment : Judgment judgmentArity objectFrame}
    (holds : (presentation rules supported).Holds judgment) : Derives rules (writeJudgment noWritten judgment) := by
  induction holds with
  | rule site τ _ ih =>
    have h := supported rules[site] (List.getElem_mem site.isLt)
    change Assignment (formalArity rules[site].metavariables) objects at τ
    change Derives rules (writeJudgment noWritten (Judgment.instantiate (G := objectFrame) τ
      (solveJudgment _ rules[site].sideConditions (headOf rules[site] h.conclusion))))
    rw [instantiate_solveJudgment]
    refine Derives.of_assignment site h.conclusion h.premises _ (sideConditions_hold_solved h.sideConditions τ) ?_
    intro p mem
    rw [← instantiate_solveJudgment]
    exact ih _ (List.mem_map_of_mem mem)

/-- A source application chooses the solution of its argument assignment. -/
theorem holds_of_derives {pattern : Pattern} (derived : Derives rules pattern) :
    ∃ judgment, objectJudgment? pattern = some judgment ∧ (presentation rules supported).Holds judgment := by
  refine derived.interpret (presentation rules supported).Holds
    (fun i => (supported _ (List.getElem_mem i.isLt)).conclusion)
    (fun i => (supported _ (List.getElem_mem i.isLt)).premises) ?_
  intro i args valid sides
  have h := supported rules[i] (List.getElem_mem i.isLt)
  let σ := assignmentOf rules[i].metavariables args
  refine ⟨_, lookup_solved_assignmentOf h.sideConditions valid sides, fun children => ?_⟩
  rw [← instantiate_solveJudgment]
  refine Presentation.Holds.rule (G := presentation rules supported) (B := objectFrame) i σ ?_
  intro p mem
  change p ∈ (bodyOf rules[i] h.premises).map (solveJudgment _ rules[i].sideConditions) at mem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
  exact (instantiate_solveJudgment (conditions := rules[i].sideConditions) σ q).symm ▸ children q hq

/-- Adequacy on object judgments at the caller's ground frame. -/
theorem derives_iff_holds (pattern : Pattern) :
    Derives rules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧ (presentation rules supported).Holds judgment := by
  refine ⟨holds_of_derives supported, ?_⟩
  rintro ⟨judgment, read, holds⟩
  rw [← write_of_read read]
  exact derives_of_holds supported holds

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

/-- Validation gives unique rule names, so looking up a name and choosing
a list position admit exactly the same ordered applications. -/
theorem checker_rule_iff (D : ValidatedCalculusLanguageDef) (x : Pattern) (ps : List Pattern) :
    (theory D.val.rules).rule x ps ↔ ∃ z, RuleApplication D z ps x := by
  constructor
  · rintro ⟨i, args, h⟩
    exact ⟨⟨D.val.rules[i].id, args⟩, .intro _ (lookupRule?_eq_some_of_mem D (List.getElem_mem i.isLt))
      h.valid h.sides h.premises h.conclusion⟩
  · rintro ⟨z, r, lookup, ok, sides, inputs, output⟩
    have mem : r ∈ D.val.rules := List.mem_of_find?_eq_some lookup
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem mem
    exact ⟨⟨i, inside⟩, z.arguments, ok, sides, inputs, output⟩

theorem derives_of_derivation (definition : ValidatedCalculusLanguageDef) {pattern : Pattern}
    (derivation : Derivation definition pattern) : Derives definition.1.rules pattern := by
  refine Derivation.sound_of_ruleApplications (theory definition.val.rules).Holds ?_ derivation
  exact fun z ps x h => .infer ((checker_rule_iff definition x ps).mpr ⟨z,h⟩)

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
  refine InferenceTheory.Derives.rec (S := theory definition.val.rules) (Γ := fun _ => False)
    (motive := fun p _ => Nonempty (Derivation definition p)) (fun h => h.elim) ?_ derived
  · intro x ps app _ ih
    obtain ⟨z, applied⟩ := (checker_rule_iff definition x ps).mp app
    obtain ⟨children⟩ := derivationList_of_forall definition ih
    exact ⟨.byRule z applied children⟩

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

/-! ## Pruning calls

Every rule occurrence, instance and choice of premise citations is
available before pruning. This section treats a fixed predicate on
these calls. A general controller can use a separate state and history.
Its soundness, termination and coverage are distinct questions. -/

namespace CallPruning

open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn (Program)

variable {S : Mettapedia.OSLF.Binding.Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
  (G : Presentation arity) {B : Frame S} {Request Value : Type} [DecidableEq Value]
  (label : Request → Value → Judgment arity B)

/-- Retain a selected set of calls with their original premises and sites. -/
def keptFirings (keep : ∀ {q : Request} {v : Value}, G.Call label q v → Prop) :
    OrderedRuleSystem Request Value G.Site where
  Rule answer := {call : G.Call label answer.1 answer.2 // keep call}
  premises call := call.1.choice.premises
  site call := call.1.site

/-- Every derivable answer after pruning has an unrestricted derivation. -/
theorem kept_le (keep : ∀ {q : Request} {v : Value}, G.Call label q v → Prop) :
    (keptFirings G label keep).calls.leastModel ≤ (G.firings label).calls.leastModel := by
  apply Program.leastModel_le
  rintro q v ⟨site, body, ⟨value, ⟨call, _⟩, rfl, rfl⟩, holds⟩
  rw [← Program.consequence_leastModel]
  exact ⟨call.site, _, ⟨value, call, rfl, rfl⟩, holds⟩

end CallPruning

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
theorem language_specialization (language : Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source)
    (extension : Mettapedia.GSLT.Core.ConservativeExtension.Extension
      (Mettapedia.GSLT.Core.ConservativeExtension.coreOf language))
    (supported : ∀ rule ∈ extension.newRules, Supported rule) (pattern : Pattern) :
    Derives extension.newRules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation _ supported).firings label).calls.leastModel judgment () :=
  extension_specialization ⟨_, extension⟩ supported pattern

/-! ## Stages -/

/-- Inclusion suffices, even if positions change or the larger stage adds
several copies. It transports open proofs as well as closed judgments. -/
def inclusion {xs ys : List RuleSchema} (sub : xs ⊆ ys) :
    InferenceTheory.Translation (theory xs) (theory ys) where
  map x := x
  realize := by
    rintro x ps ⟨i,args,applied⟩ Γ children
    obtain ⟨j, inside, eq⟩ := List.getElem_of_mem (sub (List.getElem_mem i.isLt))
    refine .infer (ps := ps) ⟨⟨j, inside⟩, args, ?_⟩ children
    rw [Fin.getElem_fin, eq]
    exact applied

theorem Derives.append_right {rules : List RuleSchema} (more : List RuleSchema) {pattern : Pattern}
    (derived : Derives rules pattern) : Derives (rules ++ more) pattern :=
  (inclusion (ys := rules ++ more) (xs := rules) fun _ h => List.mem_append_left _ h).holds derived

theorem Derives.append_left {rules : List RuleSchema} (before : List RuleSchema) {pattern : Pattern}
    (derived : Derives rules pattern) : Derives (before ++ rules) pattern :=
  (inclusion (ys := before ++ rules) (xs := rules) fun _ h => List.mem_append_right _ h).holds derived

#print axioms inclusion
#print axioms instance_iff
#print axioms checker_rule_iff
#print axioms derives_iff_holds
#print axioms specialization
#print axioms specialization_one_to_one
#print axioms specialization_traces
#print axioms extension_specialization
#print axioms calculus_specialization
#print axioms validated_specialization
#print axioms CallPruning.kept_le
#print axioms derivation_iff_derives

end Mettapedia.GSLT.Compilation.Correctness.Extensions
