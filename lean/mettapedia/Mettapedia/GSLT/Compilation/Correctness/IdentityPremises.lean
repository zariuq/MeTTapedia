module

public import Mettapedia.GSLT.Compilation.Correctness.Extensions

/-!
# Side conditions as identity premises: every validated calculus compiles

`Extensions` compiles side conditions in solved form by substitution. This module compiles every side
condition, solvable or not, as a premise of one more head, the identity of two patterns, whose only rules
are reflexivity at each depth (`reflexivity`):

* an explicit substitution asks that its result be its body plugged by its replacement,
  `result ≡ inst body replacement`;
* an unused binder's elimination asks that its body be its result weakened, `body ≡ weaken result`.

Identity holds exactly between equal terms (`identity_holds_iff`). So an identity premise holds at an
assignment exactly when its side condition holds on the arguments the assignment writes back
(`conditionPremise_holds_iff`). Two side conditions solving one formal differently, a chain of side
conditions, or a cycle, are several identity premises; nothing needs solving.

**The theorem** (`validated_specialization`): for every validated calculus definition, with no hypothesis,
the authored rule checker derives a pattern exactly when the pattern reads as an object judgment that the
transform step of the compiled rules answers. The compiled program has one transform rule per authored rule,
at its position (`specialization_one_to_one`), and the reflexivity rules of identity. Where side conditions
are solvable, `Extensions` substitutes their solution instead; both compilations answer exactly what the
authored rules derive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IdentityPremises

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RuleSchema RuleSideCondition)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars instantiateBVar dropBVar?)
open Mettapedia.OSLF.Binding (Ctx Term bind extend inst weaken)
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment Assignment generator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn (OrderedRuleSystem)
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open RawPatterns
open Extensions (Derives derivation_iff_derives asJudgment_of_readPremises objectJudgment?_write)

/-! ## Two heads -/

/-- **The heads of the compiled program**: an authored judgment, and the identity of two patterns. -/
inductive Head where
  | judgment
  | identity
  deriving DecidableEq

/-- An authored judgment is one closed pattern; an identity is two patterns in one context. -/
abbrev arity : Head → List (Ctx signature × Kind)
  | .judgment => [([], .pattern)]
  | .identity => [([], .pattern), ([], .pattern)]

/-- An authored judgment, under the two heads. -/
def lift {F : Frame signature} (judgment : Judgment judgmentArity F) : Judgment arity F :=
  ⟨.judgment, judgment.context, judgment.arguments⟩

theorem lift_instantiate {F G : Frame signature} (σ : Assignment F.arity G.arity)
    (judgment : Judgment judgmentArity F) :
    (lift judgment).instantiate σ = lift (judgment.instantiate σ) := rfl

theorem lift_injective {F : Frame signature} {first second : Judgment judgmentArity F}
    (same : lift first = lift second) : first = second := by
  obtain ⟨⟨⟩, context, arguments⟩ := first
  obtain ⟨⟨⟩, context', arguments'⟩ := second
  simp only [lift, Judgment.mk.injEq, true_and] at same
  obtain ⟨rfl, same⟩ := same
  cases same
  rfl

/-- **Identity** of two patterns in a context. -/
def identity {F : Frame signature} {Γ : Ctx signature} (left right : Term (Sig F.arity) Γ .pattern) :
    Judgment arity F :=
  ⟨.identity, Γ, .cons left (.cons right .nil)⟩

theorem identity_instantiate {F G : Frame signature} {Γ : Ctx signature} (σ : Assignment F.arity G.arity)
    (left right : Term (Sig F.arity) Γ .pattern) :
    (identity left right).instantiate σ =
      identity (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ left) (Mettapedia.OSLF.Binding.ContextualFamily.instantiate σ right) := rfl

/-! ## Side conditions as identity premises -/

/-- **The identity premise of a side condition**: an explicit substitution's result is its body plugged by
its replacement; an unused binder's body is its result weakened. Formals are read by position. -/
def conditionPremise (formals : List (String × Nat)) :
    RuleSideCondition → Option (Judgment arity (formalFrame formals))
  | .explicitSubstitution depth body replacement result =>
      match formals[body]?, formals[replacement]?, formals[result]? with
      | some (bodyName, _), some (replacementName, _), some (resultName, _) =>
          if hb : (bodyName, depth + 1) ∈ formals then
            if hr : (replacementName, depth) ∈ formals then
              if hres : (resultName, depth) ∈ formals then
                some (identity (Γ := List.replicate depth .pattern)
                  (generator (formalArity formals) ⟨(resultName, depth), hres⟩)
                  (inst (generator (formalArity formals) ⟨(bodyName, depth + 1), hb⟩)
                    (generator (formalArity formals) ⟨(replacementName, depth), hr⟩)))
              else none
            else none
          else none
      | _, _, _ => none
  | .unusedBinderElimination depth body result =>
      match formals[body]?, formals[result]? with
      | some (bodyName, _), some (resultName, _) =>
          if hb : (bodyName, depth + 1) ∈ formals then
            if hres : (resultName, depth) ∈ formals then
              some (identity (Γ := List.replicate (depth + 1) .pattern)
                (generator (formalArity formals) ⟨(bodyName, depth + 1), hb⟩)
                (weaken (generator (formalArity formals) ⟨(resultName, depth), hres⟩)))
            else none
          else none
      | _, _ => none

/-- **A rule in the class**: its conclusion, its premises and its side conditions read, over formals with
distinct names. Every rule the authored checker validates is in the class (`readable_of_isValidIn`). -/
structure Readable (rule : RuleSchema) : Prop where
  conclusion : (translate (schemaFree rule.metavariables) [] rule.conclusion).isSome
  premises : (readPremises rule.metavariables rule.premises).isSome
  conditions : ∀ condition ∈ rule.sideConditions, (conditionPremise rule.metavariables condition).isSome
  distinct : (rule.metavariables.map Prod.fst).Nodup

/-- **A rule schema as a contextual inference**: its premises, then the identity premises of its side
conditions, and its conclusion. -/
def elaborate (rule : RuleSchema) : Option (ContextualInference arity) :=
  (translate (schemaFree rule.metavariables) [] rule.conclusion).bind fun conclusion =>
    (readPremises rule.metavariables rule.premises).map fun premises =>
      ⟨formalFrame rule.metavariables,
        premises.map lift ++ rule.sideConditions.filterMap (conditionPremise rule.metavariables),
        lift (asJudgment conclusion)⟩

/-- The elaboration of a rule in the class. -/
def inference (rule : RuleSchema) (readable : Readable rule) : ContextualInference arity :=
  ⟨formalFrame rule.metavariables,
    ((readPremises rule.metavariables rule.premises).get readable.premises).map lift ++
      rule.sideConditions.filterMap (conditionPremise rule.metavariables),
    lift (asJudgment ((translate (schemaFree rule.metavariables) [] rule.conclusion).get readable.conclusion))⟩

theorem elaborate_eq (rule : RuleSchema) (readable : Readable rule) :
    elaborate rule = some (inference rule readable) := by
  obtain ⟨conclusion, conclusionRead⟩ := Option.isSome_iff_exists.mp readable.conclusion
  obtain ⟨premises, premisesRead⟩ := Option.isSome_iff_exists.mp readable.premises
  have conclusionIs := Option.get_of_eq_some readable.conclusion conclusionRead
  have premisesAre := Option.get_of_eq_some readable.premises premisesRead
  unfold elaborate inference
  rw [conclusionIs, premisesAre, conclusionRead, premisesRead]
  rfl

/-- The frame of reflexivity at a depth: one formal, ranging over the patterns in that context. -/
abbrev reflexivityFrame (depth : Nat) : Frame signature :=
  ⟨Unit, fun _ => (List.replicate depth .pattern, .pattern)⟩

/-- **Reflexivity of identity at a depth**: the rules of the identity head. -/
def reflexivity (depth : Nat) : ContextualInference arity :=
  ⟨reflexivityFrame depth, [],
    identity (generator (reflexivityFrame depth).arity ()) (generator (reflexivityFrame depth).arity ())⟩

/-- **The presentation of a stage**: one site per authored rule, at its position, and reflexivity of
identity at each depth. -/
abbrev presentation (rules : List RuleSchema) (readable : ∀ rule ∈ rules, Readable rule) :
    Presentation arity :=
  ⟨Fin rules.length ⊕ Nat, fun
    | .inl index => inference rules[index] (readable _ (List.getElem_mem index.isLt))
    | .inr depth => reflexivity depth⟩

/-- Judgments are their own requests; the answer is that they hold. -/
def label (judgment : Judgment arity objectFrame) (_ : Unit) : Judgment arity objectFrame := judgment

theorem label_surjective (judgment : Judgment arity objectFrame) :
    ∃ (request : Judgment arity objectFrame) (answer : Unit), label request answer = judgment :=
  ⟨judgment, (), rfl⟩

/-! ## Identity holds between equal terms -/

variable {rules : List RuleSchema} (readable : ∀ rule ∈ rules, Readable rule)

theorem identity_eq_of_holds {judgment : Judgment arity objectFrame}
    (holds : (presentation rules readable).Holds judgment) :
    ∀ {depth : Nat} (left right : Term (Sig objects) (List.replicate depth .pattern) .pattern),
      judgment = identity left right → left = right := by
  induction holds with
  | rule site τ _ _ =>
      intro depth left right same
      cases site with
      | inl index =>
          have heads := congrArg Judgment.head same
          change Head.judgment = Head.identity at heads
          exact absurd heads (by decide)
      | inr level =>
          change Assignment (reflexivityFrame level).arity objects at τ
          change identity (F := objectFrame)
            (Mettapedia.OSLF.Binding.ContextualFamily.instantiate τ (generator (reflexivityFrame level).arity ()))
            (Mettapedia.OSLF.Binding.ContextualFamily.instantiate τ (generator (reflexivityFrame level).arity ())) =
              identity (F := objectFrame) left right at same
          rw [Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator] at same
          have contexts := congrArg Judgment.context same
          change List.replicate level Kind.pattern = List.replicate depth Kind.pattern at contexts
          have levels : level = depth := by simpa using congrArg List.length contexts
          subst levels
          simp only [identity, Judgment.mk.injEq, heq_eq_eq, true_and] at same
          obtain ⟨rfl, rfl⟩ := same
          rfl

/-- **Identity holds exactly between equal terms.** -/
theorem identity_holds_iff {depth : Nat} (left right : Term (Sig objects) (List.replicate depth .pattern) .pattern) :
    (presentation rules readable).Holds (identity (F := objectFrame) left right) ↔ left = right := by
  constructor
  · intro holds
    exact identity_eq_of_holds readable holds left right rfl
  · rintro rfl
    let only : Assignment (reflexivityFrame depth).arity objects := fun _ => left
    have holds := Presentation.Holds.rule (G := presentation rules readable) (B := objectFrame)
      (.inr depth : (presentation rules readable).Site) only (fun _ member => by cases member)
    change (presentation rules readable).Holds (identity (F := objectFrame)
      (Mettapedia.OSLF.Binding.ContextualFamily.instantiate only (generator (reflexivityFrame depth).arity ()))
      (Mettapedia.OSLF.Binding.ContextualFamily.instantiate only (generator (reflexivityFrame depth).arity ())))
      at holds
    rw [Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator] at holds
    exact holds

/-! ## Identity premises are side conditions -/

/-- Writing back is injective on object terms in a context of patterns. -/
theorem untranslate_injective {Γ : Ctx signature} (all : Patterns Γ)
    {first second : Term (Sig objects) Γ .pattern}
    (same : untranslate noWritten first = untranslate noWritten second) : first = second := by
  have one := translateAt_untranslate (s := .pattern) all first
  have two := translateAt_untranslate (s := .pattern) all second
  rw [same] at one
  exact Option.some.inj (one.symm.trans two)

/-- Instantiating a plugged formal plugs the instances. -/
theorem instantiate_inst_generator {formals : List (String × Nat)}
    (τ : Assignment (formalArity formals) objects) {body replacement : String} {depth : Nat}
    (hb : (body, depth + 1) ∈ formals) (hr : (replacement, depth) ∈ formals) :
    Mettapedia.OSLF.Binding.ContextualFamily.instantiate τ (inst (generator (formalArity formals) ⟨(body, depth + 1), hb⟩)
      (generator (formalArity formals) ⟨(replacement, depth), hr⟩)) =
        inst (τ ⟨(body, depth + 1), hb⟩) (τ ⟨(replacement, depth), hr⟩) := by
  rw [inst, Mettapedia.OSLF.Binding.ContextualFamily.instantiate_bind, Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator]
  have plugged : (fun sort index => Mettapedia.OSLF.Binding.ContextualFamily.instantiate τ
      (extend (generator (formalArity formals) ⟨(replacement, depth), hr⟩) sort index)) =
        extend (τ ⟨(replacement, depth), hr⟩) := by
    funext sort index
    cases index with
    | zero => exact Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator τ _
    | succ index => rfl
  rw [plugged]
  rfl

/-- **An identity premise holds at an assignment exactly when its side condition holds on the arguments
the assignment writes back.** -/
theorem conditionPremise_holds_iff {formals : List (String × Nat)} (distinct : (formals.map Prod.fst).Nodup)
    {condition : RuleSideCondition} {premise : Judgment arity (formalFrame formals)}
    (found : conditionPremise formals condition = some premise) (τ : Assignment (formalArity formals) objects) :
    (presentation rules readable).Holds (Judgment.instantiate (G := objectFrame) τ premise) ↔
      RuleSideCondition.holds (argumentsOf formals τ) condition = true := by
  cases condition with
  | explicitSubstitution depth body replacement result =>
      cases hb : formals[body]? with
      | none => simp [conditionPremise, hb] at found
      | some bodyFormal =>
      cases hr : formals[replacement]? with
      | none => simp [conditionPremise, hb, hr] at found
      | some replacementFormal =>
      cases hres : formals[result]? with
      | none => simp [conditionPremise, hb, hr, hres] at found
      | some resultFormal =>
      obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
      obtain ⟨replacementName, replacementDepth⟩ := replacementFormal
      obtain ⟨resultName, resultDepth⟩ := resultFormal
      by_cases inB : (bodyName, depth + 1) ∈ formals
      swap
      · simp [conditionPremise, hb, hr, hres, inB] at found
      by_cases inR : (replacementName, depth) ∈ formals
      swap
      · simp [conditionPremise, hb, hr, hres, inB, inR] at found
      by_cases inRes : (resultName, depth) ∈ formals
      swap
      · simp [conditionPremise, hb, hr, hres, inB, inR, inRes] at found
      simp only [conditionPremise, hb, hr, hres, inB, inR, inRes, dite_true, Option.some.injEq] at found
      subst found
      obtain rfl := depth_eq_of_mem distinct inB (List.mem_of_getElem? hb)
      obtain rfl := depth_eq_of_mem distinct inR (List.mem_of_getElem? hr)
      obtain rfl := depth_eq_of_mem distinct inRes (List.mem_of_getElem? hres)
      rw [identity_instantiate, Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator, instantiate_inst_generator,
        identity_holds_iff readable]
      simp only [RuleSideCondition.holds, getElem?_argumentsOf _ hb, getElem?_argumentsOf _ hr,
        getElem?_argumentsOf _ hres, decide_eq_true_eq]
      rw [← untranslate_bind_extend]
      exact ⟨fun same => (congrArg (untranslate noWritten) same).symm,
        fun same => (untranslate_injective (Patterns.replicate depth) same).symm⟩
  | unusedBinderElimination depth body result =>
      cases hb : formals[body]? with
      | none => simp [conditionPremise, hb] at found
      | some bodyFormal =>
      cases hres : formals[result]? with
      | none => simp [conditionPremise, hb, hres] at found
      | some resultFormal =>
      obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
      obtain ⟨resultName, resultDepth⟩ := resultFormal
      by_cases inB : (bodyName, depth + 1) ∈ formals
      swap
      · simp [conditionPremise, hb, hres, inB] at found
      by_cases inRes : (resultName, depth) ∈ formals
      swap
      · simp [conditionPremise, hb, hres, inB, inRes] at found
      simp only [conditionPremise, hb, hres, inB, inRes, dite_true, Option.some.injEq] at found
      subst found
      obtain rfl := depth_eq_of_mem distinct inB (List.mem_of_getElem? hb)
      obtain rfl := depth_eq_of_mem distinct inRes (List.mem_of_getElem? hres)
      rw [identity_instantiate, Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator, weaken,
        Mettapedia.OSLF.Binding.ContextualFamily.instantiate_rename, Mettapedia.OSLF.Binding.ContextualFamily.instantiate_generator, identity_holds_iff readable]
      simp only [RuleSideCondition.holds, getElem?_argumentsOf _ hb, getElem?_argumentsOf _ hres,
        decide_eq_true_eq, dropBVar?_eq_some_iff]
      have lifted := untranslate_weaken (τ ⟨(resultName, depth), inRes⟩)
      rw [weaken] at lifted
      rw [← lifted]
      exact ⟨fun same => (congrArg (untranslate noWritten) same).symm,
        fun same => (untranslate_injective (Patterns.replicate (depth + 1)) same).symm⟩

/-! ## Adequacy -/

/-- With distinct names, valid arguments are written back by the assignment they give. -/
theorem argumentsOf_assignmentOf {formals : List (String × Nat)} (distinct : (formals.map Prod.fst).Nodup)
    {arguments : List Pattern} (valid : argumentsValidAt formals arguments = true) :
    argumentsOf formals (assignmentOf formals arguments) = arguments := by
  have lengths := argumentsValidAt_length valid
  apply List.ext_getElem?
  intro index
  cases found : formals[index]? with
  | none =>
      have outside : formals.length ≤ index := List.getElem?_eq_none_iff.mp found
      rw [List.getElem?_eq_none_iff.mpr (by simpa [argumentsOf] using outside),
        List.getElem?_eq_none_iff.mpr (by omega)]
  | some formal =>
      obtain ⟨name, depth⟩ := formal
      rw [getElem?_argumentsOf _ found, ← lookup_eq_getElem? distinct lengths found,
        ← lookup_argumentsOf_assignmentOf formals valid name depth,
        lookup_argumentsOf formals _ (List.mem_of_getElem? found)]

/-- **The compiled stage derives only authored derivations.** -/
theorem derives_of_holds {judgment : Judgment arity objectFrame}
    (holds : (presentation rules readable).Holds judgment) :
    ∀ object : Judgment judgmentArity objectFrame, judgment = lift object →
      Derives rules (writeJudgment noWritten object) := by
  induction holds with
  | rule site τ premisesHeld ih =>
      intro object same
      cases site with
      | inr level =>
          have heads := congrArg Judgment.head same
          change Head.identity = Head.judgment at heads
          exact absurd heads (by decide)
      | inl site =>
      change Assignment (formalArity rules[site].metavariables) objects at τ
      have inRule : Readable rules[site] := readable _ (List.getElem_mem site.isLt)
      obtain ⟨conclusionTerm, conclusionRead⟩ := Option.isSome_iff_exists.mp inRule.conclusion
      obtain ⟨premiseJudgments, premisesRead⟩ := Option.isSome_iff_exists.mp inRule.premises
      have conclusionIs := Option.get_of_eq_some inRule.conclusion conclusionRead
      have premisesAre := Option.get_of_eq_some inRule.premises premisesRead
      change lift (Judgment.instantiate (F := formalFrame rules[site].metavariables) (G := objectFrame) τ
        (asJudgment ((translate (schemaFree rules[site].metavariables) [] rules[site].conclusion).get
          inRule.conclusion))) = lift object at same
      rw [conclusionIs] at same
      obtain rfl := lift_injective same
      change Derives rules (untranslate noWritten (Mettapedia.OSLF.Binding.ContextualFamily.instantiate τ conclusionTerm))
      have premisesHold : ∀ premise ∈ premiseJudgments,
          Derives rules (writeJudgment noWritten (Judgment.instantiate (G := objectFrame) τ premise)) := by
        intro premise member
        have member' : lift premise ∈ ((presentation rules readable).rule (.inl site)).premises := by
          change _ ∈ ((readPremises rules[site].metavariables rules[site].premises).get inRule.premises).map
            lift ++ rules[site].sideConditions.filterMap (conditionPremise rules[site].metavariables)
          rw [premisesAre]
          exact List.mem_append_left _ (List.mem_map_of_mem member)
        exact ih _ member' _
          (lift_instantiate (F := formalFrame rules[site].metavariables) (G := objectFrame) τ premise)
      have sides : RuleSchema.sideConditionsHold rules[site] (argumentsOf rules[site].metavariables τ) = true := by
        unfold RuleSchema.sideConditionsHold
        rw [List.all_eq_true]
        intro condition member
        obtain ⟨premise, found⟩ := Option.isSome_iff_exists.mp (inRule.conditions condition member)
        have inside : premise ∈ ((presentation rules readable).rule (.inl site)).premises := by
          change _ ∈ ((readPremises rules[site].metavariables rules[site].premises).get inRule.premises).map
            lift ++ rules[site].sideConditions.filterMap (conditionPremise rules[site].metavariables)
          exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨condition, member, found⟩)
        exact (conditionPremise_holds_iff readable inRule.distinct found τ).mp (premisesHeld premise inside)
      have instantiatedPremises := instantiatesList_writtenPremises rules[site].metavariables τ premisesRead
      have instantiated := instantiatesAt_written rules[site].metavariables τ (Γ := [])
        (fun _ member => by cases member) conclusionRead
      refine Derives.rule site _ _ _ (argumentsValidAt_argumentsOf _ τ) sides instantiatedPremises instantiated ?_
      intro premise member
      obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
      exact premisesHold original inside

/-- **Every authored derivation is derived by the compiled stage**, at the assignment the application's
arguments give; its identity premises hold because its side conditions do. -/
theorem holds_of_derives {pattern : Pattern} (derived : Derives rules pattern) :
    ∃ judgment, objectJudgment? pattern = some judgment ∧ (presentation rules readable).Holds (lift judgment) := by
  induction derived with
  | rule index arguments premises conclusion valid sides instantiatedPremises instantiated _ ih =>
      have inRule : Readable rules[index] := readable _ (List.getElem_mem index.isLt)
      obtain ⟨conclusionTerm, conclusionRead⟩ := Option.isSome_iff_exists.mp inRule.conclusion
      obtain ⟨premiseJudgments, premisesRead⟩ := Option.isSome_iff_exists.mp inRule.premises
      have conclusionIs : (translate (schemaFree rules[index].metavariables) [] rules[index].conclusion).get
          inRule.conclusion = conclusionTerm := Option.get_of_eq_some _ conclusionRead
      have premisesAre : (readPremises rules[index].metavariables rules[index].premises).get inRule.premises =
          premiseJudgments := Option.get_of_eq_some _ premisesRead
      have agree := lookup_argumentsOf_assignmentOf rules[index].metavariables valid
      have writtenConclusion := written_eq_of_instantiates _ _ agree instantiated conclusionRead
      have writtenPremises := writtenPremises_eq_of_instantiatesList _ _ agree instantiatedPremises premisesRead
      have written := argumentsOf_assignmentOf inRule.distinct valid
      refine ⟨asJudgment (Mettapedia.OSLF.Binding.ContextualFamily.instantiate (assignmentOf rules[index].metavariables arguments)
        conclusionTerm), ?_, ?_⟩
      · rw [← writtenConclusion]
        exact objectJudgment?_write (Mettapedia.OSLF.Binding.ContextualFamily.instantiate
          (assignmentOf rules[index].metavariables arguments) conclusionTerm)
      · have holds := Presentation.Holds.rule (G := presentation rules readable) (B := objectFrame)
          (.inl index : (presentation rules readable).Site) (assignmentOf rules[index].metavariables arguments) (by
          intro premise member
          change premise ∈ ((readPremises rules[index].metavariables rules[index].premises).get
            inRule.premises).map lift ++
              rules[index].sideConditions.filterMap (conditionPremise rules[index].metavariables) at member
          rw [premisesAre] at member
          rcases List.mem_append.mp member with objectPremise | identityPremise
          · obtain ⟨original, inside, rfl⟩ := List.mem_map.mp objectPremise
            obtain ⟨term, rfl⟩ := asJudgment_of_readPremises premisesRead original inside
            have cited : writeJudgment noWritten (Judgment.instantiate (G := objectFrame)
                (assignmentOf rules[index].metavariables arguments) (asJudgment term)) ∈ premises := by
              rw [← writtenPremises]
              exact List.mem_map.mpr ⟨_, inside, rfl⟩
            obtain ⟨judgment, read, holds⟩ := ih _ cited
            have same : objectJudgment? (writeJudgment noWritten (Judgment.instantiate (G := objectFrame)
                (assignmentOf rules[index].metavariables arguments) (asJudgment term))) =
                some (Judgment.instantiate (G := objectFrame)
                  (assignmentOf rules[index].metavariables arguments) (asJudgment term)) :=
              objectJudgment?_write (Mettapedia.OSLF.Binding.ContextualFamily.instantiate
                (assignmentOf rules[index].metavariables arguments) term)
            rw [same, Option.some.injEq] at read
            subst read
            exact holds
          · obtain ⟨condition, member', found⟩ := List.mem_filterMap.mp identityPremise
            refine (conditionPremise_holds_iff readable inRule.distinct found _).mpr ?_
            rw [written]
            exact List.all_eq_true.mp sides condition member')
        change (presentation rules readable).Holds (lift (Judgment.instantiate
          (F := formalFrame rules[index].metavariables) (G := objectFrame)
          (assignmentOf rules[index].metavariables arguments)
          (asJudgment ((translate (schemaFree rules[index].metavariables) [] rules[index].conclusion).get
            inRule.conclusion)))) at holds
        rw [conclusionIs] at holds
        exact holds

/-- **Adequacy of the reading**: the stage's rules derive a pattern exactly when it reads as an object
judgment that the presentation derives. -/
theorem derives_iff_holds (pattern : Pattern) :
    Derives rules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧ (presentation rules readable).Holds (lift judgment) := by
  refine ⟨holds_of_derives readable, ?_⟩
  rintro ⟨judgment, read, holds⟩
  have derived := derives_of_holds readable holds judgment rfl
  obtain ⟨term, found, rfl⟩ := Option.map_eq_some_iff.mp read
  have written : writeJudgment noWritten (asJudgment (F := objectFrame) term) = pattern :=
    untranslate_translate noFree noWritten (fun _ _ _ none => by cases none) found
  rw [← written]
  exact derived

/-! ## The specialization theorem -/

/-- **Specialization, with every side condition**: a pattern is derived by the stage's rules exactly when it
reads as an object judgment that the transform step of the compiled stage answers. -/
theorem specialization (pattern : Pattern) :
    Derives rules pattern ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation rules readable).firings label).calls.leastModel (lift judgment) () := by
  rw [derives_iff_holds readable]
  exact exists_congr fun judgment => and_congr_right fun _ =>
    ((presentation rules readable).transform_iff_holds label label_surjective (lift judgment) ()).symm

/-- **One authored rule gives one transform rule, at its own position**, reading back to the rule's
elaboration; the other transform rules are the reflexivity rules of identity. -/
theorem specialization_one_to_one :
    (presentation rules readable).compile.Site = (Fin rules.length ⊕ Nat) ∧
      ∀ index : Fin rules.length,
        elaborate rules[index] = Presentation.readBack ((presentation rules readable).compile.rule (.inl index)) :=
  ⟨rfl, fun index => elaborate_eq rules[index] (readable _ (List.getElem_mem index.isLt))⟩

/-- **Derivations correspond, call trace by call trace.** -/
theorem specialization_traces (judgment : Judgment arity objectFrame)
    (path : OrderedRuleSystem.Trace (Judgment arity objectFrame) Unit (Fin rules.length ⊕ Nat)) :
    (∃ proof : ((presentation rules readable).firings label).Derivation judgment (),
        OrderedRuleSystem.Derivation.trace _ proof = path) ↔
      ∃ proof : ((presentation rules readable).inferences label).Derivation judgment (),
        OrderedRuleSystem.Derivation.trace _ proof = path :=
  (presentation rules readable).derivation_trace_iff label judgment () path

/-! ## Every validated calculus -/

open Mettapedia.GSLT.LanguageDef (ValidatedCalculusLanguageDef)

/-- A side condition the checker validates has an identity premise. -/
theorem conditionPremise_isSome {formals : List (String × Nat)} {condition : RuleSideCondition}
    (valid : RuleSideCondition.isValidFor formals condition = true) :
    (conditionPremise formals condition).isSome := by
  cases condition with
  | explicitSubstitution depth body replacement result =>
      simp only [RuleSideCondition.isValidFor] at valid
      cases hb : formals[body]? with
      | none => simp [hb] at valid
      | some bodyFormal =>
      cases hr : formals[replacement]? with
      | none => simp [hb, hr] at valid
      | some replacementFormal =>
      cases hres : formals[result]? with
      | none => simp [hb, hr, hres] at valid
      | some resultFormal =>
      obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
      obtain ⟨replacementName, replacementDepth⟩ := replacementFormal
      obtain ⟨resultName, resultDepth⟩ := resultFormal
      simp only [hb, hr, hres, Bool.and_eq_true, beq_iff_eq, and_assoc] at valid
      obtain ⟨rfl, rfl, rfl⟩ := valid
      simp [conditionPremise, hb, hr, hres, List.mem_of_getElem? hb, List.mem_of_getElem? hr,
        List.mem_of_getElem? hres]
  | unusedBinderElimination depth body result =>
      simp only [RuleSideCondition.isValidFor] at valid
      cases hb : formals[body]? with
      | none => simp [hb] at valid
      | some bodyFormal =>
      cases hres : formals[result]? with
      | none => simp [hb, hres] at valid
      | some resultFormal =>
      obtain ⟨bodyName, bodyDepth⟩ := bodyFormal
      obtain ⟨resultName, resultDepth⟩ := resultFormal
      simp only [hb, hres, Bool.and_eq_true, beq_iff_eq] at valid
      obtain ⟨rfl, rfl⟩ := valid
      simp [conditionPremise, hb, hres, List.mem_of_getElem? hb, List.mem_of_getElem? hres]

/-- **Every rule the authored checker validates is in the class.** -/
theorem readable_of_isValidIn {definition : Mettapedia.GSLT.LanguageDef.CalculusLanguageDef} (rule : RuleSchema)
    (valid : RuleSchema.isValidIn definition rule = true) : Readable rule := by
  simp only [RuleSchema.isValidIn, Bool.and_eq_true] at valid
  obtain ⟨locallyValid, _, sides⟩ := valid
  have names := locallyValid
  simp only [RuleSchema.isLocallyValid, Bool.and_eq_true, beq_iff_eq, and_assoc] at names
  exact ⟨(reads_of_locallyValid rule locallyValid).1, (reads_of_locallyValid rule locallyValid).2,
    fun condition member => conditionPremise_isSome (List.all_eq_true.mp sides condition member),
    nodup_of_eraseDups_length names.2.2.1⟩

theorem readable_of_validated (definition : ValidatedCalculusLanguageDef) :
    ∀ rule ∈ definition.1.rules, Readable rule :=
  fun rule member => readable_of_isValidIn rule (rule_isValidIn_of_mem definition member)

/-- **The specialization theorem for authored calculi, with every side condition.** For every validated
calculus definition, the authored rule checker derives a pattern exactly when the pattern reads as an object
judgment that the transform step of the compiled rules answers. -/
theorem validated_specialization (definition : ValidatedCalculusLanguageDef) (pattern : Pattern) :
    Nonempty (Derivation definition pattern) ↔
      ∃ judgment, objectJudgment? pattern = some judgment ∧
        ((presentation _ (readable_of_validated definition)).firings label).calls.leastModel
          (lift judgment) () :=
  (derivation_iff_derives definition pattern).trans
    (specialization (readable_of_validated definition) pattern)

#print axioms identity_holds_iff
#print axioms conditionPremise_holds_iff
#print axioms derives_iff_holds
#print axioms specialization
#print axioms specialization_one_to_one
#print axioms validated_specialization

end Mettapedia.GSLT.Compilation.Correctness.IdentityPremises
