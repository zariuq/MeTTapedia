module

public import Mettapedia.GSLT.Compilation.Correctness.CoreRewritesPremises

/-!
# Premises under binders on the transform step

A rule of the binder class (`binderRule`) has premises `[Ξ] ⊢ x ⟶ y` whose source `x` the left side reads under
exactly the binders `Ξ`, in order, and whose target `y` is fresh: declared with the same dependencies, not read by
the left side, the target of no other premise. Read at an ambient context `Γ`, such a premise is the claim between
the bodies of `x` and `y` in the context `Ξ ++ Γ`, so the variables it opens are fresh by construction; the
reference premise semantics steps the source in place, at the depth the left side captures it at, and binds the
target to the result.

* `holds_sound_binder`, `transform_sound_binder`: at every ambient context, a claim the presentation derives, or
  the compiled transform step answers, is a reference step between the erasures.
* `holds_adequate_binder_of_reads`, `transform_adequate_binder_of_reads`: the converse as well, at every ambient
  context, when the reader accepts every rule the reference matcher fires on a canonical object (`reads`). Every
  metavariable has a body at every context where a rule of the class fires: the class reads each declared one by the
  left side or binds it as a premise target.
* `coreRefusal?`: the core reading of a rule, decidable, with named refusals (`CoreRefusal`). The core reads a rule
  that declares an admitted binding over declared sorts, whose left side is a constructor application, and that reads
  in the binder class at each sort of its redexes. `holds_adequate_binder_of_core`,
  `transform_adequate_binder_of_core`: adequacy at every ambient context for every language whose rules the core
  reads; `reads_of_core` and `inClass_of_core` discharge the hypotheses of the forms above.
* `reading_at`: the ambient reading of the scoped matcher, on which the converse rests: a scoped match of a canonical
  object at an ambient context reads canonical bodies at that context, which the match captures and every extension
  of which instantiates the left side to the object. It rests on two walks of the source compiler at any ambient
  context: a relational match of a canonical object binds a canonical body at each input occurrence and nothing
  else (`compileSchemaWithFuel?_reads`), and canonical bodies instantiate a compiled side to a canonical object
  (`compileSchemaWithFuel?_instance_canonical`). Its closed counterpart is `left_of_raw`.
* `BinderControls`: a congruence step under a lambda, derived, answered and a reference step; capture refused; a
  non-fresh opening refused. For each refusal, a rule of a validating language that the core refuses by that name:
  undeclared, unadmitted, with an undeclared dependency sort, unheaded, untyped on either side, with an unread
  premise, outside the class, with a dead declaration. The reference steps an object by each but the unadmitted
  one, and the demand route compiles each such language and answers exactly those steps. For the ill-typed right
  side adequacy fails; for the dead declaration no derivation exists; the typing judgment refuses the dead
  declaration and the ill-typed left side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoreRewrites

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment Judgment)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (Bodies toFamily)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source TypeExpr Pattern RewriteRule RuleBindingSpec Premise
  ScopedStepPremise GrammarRule TermParam TypeDecl)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (signatureOf erase)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaArities)
open Mettapedia.GSLT.Compilation.ScopedStepInference (Authored Claims claim ruleFrame extendAmbientJudgment)
open Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule (outputTerm)

/-! ## The class of rules with premises under binders -/

section BinderClass

open Mettapedia.OSLF.MeTTaIL.Match (captureDepth)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- **The binders and endpoints of a premise under binders**: a step premise, under its local binders, from a
metavariable to a metavariable. -/
def binderEndpoints : Premise → Option (List TypeExpr × String × String)
  | .scopedStep ⟨binders, _, .fvar source, .fvar target⟩ => some (binders, source, target)
  | _ => none

/-- The metavariables a rule's premises under binders bind. -/
def binderTargets (rule : RewriteRule) : List String :=
  rule.premises.filterMap fun premise => (binderEndpoints premise).map fun endpoints => endpoints.2.2

/-- **A premise under binders of a rule that reads**: a step, under the local binders the premise opens, from a
metavariable the left side reads under exactly those binders, and at its binding occurrence by all of them in order,
to a fresh metavariable declared at the same binders; the premise reads both by its binders, in order. -/
def binderPremise (source : Authored language n ty) (k : Fin (language.rewrites.get n).premises.length) : Bool :=
  match binderEndpoints ((language.rewrites.get n).premises.get k) with
  | some (binders, x, y) =>
      leftReads source x && captureDepth x 0 (language.rewrites.get n).left == some binders.length &&
        DeclaredInstantiation.bindingArguments? (language.rewrites.get n) source.left.spec binders.length x ==
          some (captureSpine binders.length binders.length) &&
        RuleBinding.dependencies? source.left.spec x == some binders &&
        RuleBinding.dependencies? source.left.spec y == some binders &&
        RuleBinding.arguments? (language.rewrites.get n) source.left.spec x (.premise k.val 0 0) [] ==
          some (captureSpine binders.length binders.length) &&
        RuleBinding.arguments? (language.rewrites.get n) source.left.spec y (.premise k.val 0 1) [] ==
          some (captureSpine binders.length binders.length) &&
        !((language.rewrites.get n).left.freeFvarNames.contains y) && !(leftReads source y) &&
        ((language.rewrites.get n).typeContext.map Prod.fst).contains y
  | none => false

/-- **A rule of the binder class**: every premise is a premise under binders, the targets are distinct, the right
side uses only metavariables the left side reads and the targets, and carries no binder label, and every declared
metavariable is read by the left side or is the target of a premise, so a match and the premise targets determine
a body for each. Without binders this is the congruence class (`congruenceRule`) with every declaration used. -/
def binderRule (source : Authored language n ty) : Bool :=
  (List.finRange (language.rewrites.get n).premises.length).all (binderPremise source) &&
    decide (binderTargets (language.rewrites.get n)).Nodup &&
    (language.rewrites.get n).right.freeFvarNames.all (fun name =>
      leftReads source name || (binderTargets (language.rewrites.get n)).contains name) &&
    (language.rewrites.get n).right.hasCanonicalBinderMetadata &&
    (language.rewrites.get n).typeContext.all (fun entry =>
      leftReads source entry.1 || (binderTargets (language.rewrites.get n)).contains entry.1)

end BinderClass

/-! ## Rule instances at an ambient context, read by the scoped matcher -/

section OpenInstances

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct? matchAt instantiateAt?)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaIndex)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (AuthoredOutputSchema
  SchemaSignature outputInstantiation)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (AmbientBodies
  scopedInstantiation ContextualCapturesInputs emptyAmbientSub)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientMatching (elaborateAuthoredSchema?_matching
  contextualAgreesInputs_empty)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex)
open Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule (alignBodies)
open Mettapedia.GSLT.Compilation.ScopedStepInference (premiseOperand)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (toListSchema list_roundtrip)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- **The contextual instance of a rule's side at an ambient context is its scoped instantiation** there. -/
theorem instance_eq_scoped {rule : RewriteRule} {spec : RuleBindingSpec} {Γ : List TypeExpr} {sort : TypeExpr}
    (bodies : AmbientBodies language rule spec Γ) (term : Term (SchemaSignature language rule spec) [] sort) :
    ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
        (fun _ position => .var (injPrefix [] position)) term =
      scopedInstantiation (ambient := Γ) (locals := []) bodies term := by
  unfold scopedInstantiation
  congr 1
  funext _ position
  exact nomatch position

/-- **A rule's left side at an ambient context is matched by the scoped matcher** at that context's length, which
captures the bodies at every input occurrence. At the empty context this is `raw_match_of_instance`. -/
theorem raw_match_at {source : Authored language n ty} (read : Authored.read language n ty = some source)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ) :
    ∃ raw ∈ matchRuleAt (language.rewrites.get n) source.left.spec Γ.length
        (erase (ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
          (fun _ position => .var (injPrefix [] position)) source.left.compiled.term)),
      ContextualCapturesInputs source.left.compiled.inputOccurrences raw bodies := by
  rw [instance_eq_scoped]
  have observed := (elaborateAuthoredSchema?_matching (ambient := Γ) source.left (read_sides read).1).1 [] bodies
  have src := source.left.comparison_eq (authored := (language.rewrites.get n).left) rfl
  obtain ⟨raw, hit⟩ := observed.complete (contextualAgreesInputs_empty _ bodies)
  refine ⟨raw, ?_, observed.captures raw hit⟩
  let subject := erase (scopedInstantiation (ambient := Γ) (locals := []) bodies source.left.compiled.term)
  let readMatches := fun pattern =>
    matchAt (language.rewrites.get n) source.left.spec Γ.length .left [] 0 [] pattern subject
  have labels := Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching.matchAt_eraseBinderMetadata
    (language.rewrites.get n) source.left.spec Γ.length .left [] 0 [] (language.rewrites.get n).left subject
  change raw ∈ readMatches (language.rewrites.get n).left
  exact (congrArg (fun results => raw ∈ results) (labels.symm.trans (congrArg readMatches src.symm))).mpr hit

/-- **A match capturing the inputs holds what the assignment of every metavariable holds**, at each metavariable
the left side reads. -/
theorem lookup_of_captures {source : Authored language n ty} {Γ : List TypeExpr}
    {bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ}
    {raw : ScopedRuleMatching.Assignment}
    (captured : ContextualCapturesInputs source.left.compiled.inputOccurrences raw bodies) {name : String}
    (reads : leftReads source name = true) :
    ScopedRuleMatching.lookup raw name =
      ScopedRuleMatching.lookup (totalAssignment (language.rewrites.get n) source.left.spec bodies) name := by
  obtain ⟨input, member, named⟩ : ∃ input ∈ source.left.compiled.inputOccurrences, inputName input = name := by
    simpa [leftReads] using reads
  rw [← named, captured input member]
  obtain ⟨site, locals, path, inputName', sort, compiled⟩ := input
  have found := lookup_totalAssignment bodies (typeContext_nodup source) compiled.compiled.index
  rw [compiled.compiled.named] at found
  exact found.symm

/-- **An output schema moved to an equal declaration and to its context is instantiated as its output**, at
bodies of any ambient context. At closed bodies this is `erase_instantiate_of_heq`. -/
theorem erase_outputInstantiation_heq {r : RewriteRule} {s t : RuleBindingSpec} {loc Ξ Γ : List TypeExpr}
    {ρ : TypeExpr} (same : s = t) (moved : loc = Ξ) {term : Term (SchemaSignature language r s) loc ρ}
    {other : Term (SchemaSignature language r t) Ξ ρ} (heq : HEq other term)
    (bodies : AmbientBodies language r t Γ) :
    erase (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf language) Ξ position))
        (fun _ position => .var (injPrefix (S := signatureOf language) Ξ (Γ := Γ) position)) other) =
      erase (outputInstantiation (alignBodies same.symm bodies) term) := by
  subst same moved
  obtain rfl := eq_of_heq heq
  rfl

/-- **A premise endpoint at an ambient context erases to the scoped instance of the endpoint**, at the assignment
of every metavariable, under the premise's binders. -/
theorem endpoint_at {source : Authored language n ty} (k : Fin (language.rewrites.get n).premises.length)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ)
    {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType) :
    instantiateAt? (language.rewrites.get n) source.left.spec Γ.length (.premise k.val 0 endpoint) []
        (source.premises k).step.binders.length (totalAssignment (language.rewrites.get n) source.left.spec bodies)
        (if endpoint = 0 then (source.premises k).step.source
          else (source.premises k).step.target).eraseBinderMetadata =
      some (erase (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
          position))
        (toListSchema (premiseOperand source.left (source.premises k).found valid operand)))) := by
  obtain ⟨term, operandIs, heq⟩ := premiseOperand_heq source.left (source.premises k).found valid operand
  have same : operand.spec = source.left.spec := Option.some.inj (operand.attached.symm.trans source.left.attached)
  have moved : operand.locals = (source.premises k).step.binders := by
    have context := operand.atBinders
    rw [RuleBinding.siteBinders?_scopedStep _ k.val (source.premises k).step (source.premises k).found endpoint
      valid] at context
    exact (Option.some.inj context).symm
  have read := operand.premise_endpoint (source.premises k).found valid
    (totalAssignment (language.rewrites.get n) operand.spec (alignBodies same.symm bodies))
    (alignBodies same.symm bodies) (capturesOutputs_total _ (typeContext_nodup source) _)
  rw [totalAssignment_align, ← erase_outputInstantiation_heq same moved heq bodies, same] at read
  rw [operandIs, list_roundtrip]
  exact read

/-- **The scoped reduct at the assignment of every metavariable is the erasure of the right side's instance**, at
bodies of any ambient context. At closed bodies this is `reduct?_totalAssignment`. -/
theorem reduct?_totalAssignment_at {source : Authored language n ty}
    (canonical : (language.rewrites.get n).right.hasCanonicalBinderMetadata = true)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ) :
    reduct? (language.rewrites.get n) source.left.spec Γ.length
        (totalAssignment (language.rewrites.get n) source.left.spec bodies) =
      some (erase (ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
        (fun _ position => .var (injPrefix [] position)) (outputTerm source.left source.right))) := by
  have same : source.right.spec = source.left.spec :=
    Option.some.inj (source.right.attached.symm.trans source.left.attached)
  have reduced := source.right.reduct canonical
    (totalAssignment (language.rewrites.get n) source.right.spec (alignBodies same.symm bodies))
    (alignBodies same.symm bodies) (capturesOutputs_total _ (typeContext_nodup source) _)
  rw [totalAssignment_align, ← erase_outputInstantiation_heq same (Option.some.inj source.right.atBinders.symm)
    (outputTerm_heq source.left source.right) bodies, same] at reduced
  exact reduced

/-- **Inversion of a derived claim at an ambient context**: a rule that reads at the claim's sort concludes it, at
bodies of that context instantiating its two sides to the claim's endpoints, and each of its premises, instantiated
at those bodies under the premise's binders, is derived. -/
theorem holds_inversion {Γ : List TypeExpr} {sort : TypeExpr} {s t : Term (signatureOf language) Γ sort}
    (holds : (presentation language).Holds (claim (F := objectFrame (signatureOf language))
      (includeTerm (noMetas (signatureOf language)) s) (includeTerm (noMetas (signatureOf language)) t))) :
    ∃ (n : Fin language.rewrites.length) (source : Authored language n sort)
      (_ : Authored.read language n sort = some source)
      (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ),
      ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
          (fun _ position => .var (injPrefix [] position)) source.left.compiled.term = s ∧
        ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
          (fun _ position => .var (injPrefix [] position)) (outputTerm source.left source.right) = t ∧
        ∀ k : Fin (language.rewrites.get n).premises.length,
          (presentation language).Holds (claim (F := objectFrame (signatureOf language))
            (includeTerm (noMetas (signatureOf language)) (ContextualAssignment.instantiate bodies
              (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders
                position))
              (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders
                (Γ := Γ) position))
              (toListSchema (premiseOperand source.left (source.premises k).found (by decide)
                (source.premises k).source))))
            (includeTerm (noMetas (signatureOf language)) (ContextualAssignment.instantiate bodies
              (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders
                position))
              (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders
                (Γ := Γ) position))
              (toListSchema (premiseOperand source.left (source.premises k).found (by decide)
                (source.premises k).target))))) := by
  obtain ⟨⟨⟨n, sort'⟩, isSome⟩, bodies, concluded, premises⟩ := holds_cases holds
  obtain rfl : sort' = sort := congrArg Judgment.head concluded
  refine ⟨n, _, (Option.some_get isSome).symm, bodies, ?_⟩
  obtain ⟨left, right⟩ := claim_injective
    ((conclusionAt_instance (noMetas (signatureOf language)) _ Γ bodies).symm.trans concluded)
  refine ⟨includeTerm_injective left, includeTerm_injective right, fun k => ?_⟩
  have derived : (presentation language).Holds
      ((extendAmbientJudgment Γ ((((Authored.read language n sort').get isSome).premises k).toClaim
        ((Authored.read language n sort').get isSome).left)).instantiate (G := objectFrame (signatureOf language))
        (liftBodies (noMetas (signatureOf language)) bodies)) :=
    premises _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  exact (congrArg (fun judgment => (presentation language).Holds judgment)
    (premiseAt_instance (noMetas (signatureOf language)) _ Γ bodies k)).mp derived

end OpenInstances

/-! ## Soundness of the presentation for the binder class, at every ambient context -/

section BinderSoundness

open Mettapedia.OSLF.MeTTaIL.Syntax (RulePatternSite)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth captureDepthList mergeBindings)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct? instantiateAt?)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaIndex contextualValue metaArities_get)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (AuthoredOutputSchema)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (AmbientBodies
  ContextualCapturesInputs)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex)
open Mettapedia.GSLT.Compilation.ScopedStepInference (premiseOperand)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (toListSchema)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

theorem binderEndpoints_eq_some {premise : Premise} {binders : List TypeExpr} {x y : String} :
    binderEndpoints premise = some (binders, x, y) ↔ ∃ ρ, premise = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ := by
  constructor
  · intro found
    unfold binderEndpoints at found
    split at found
    · simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact ⟨_, rfl⟩
    · cases found
  · rintro ⟨ρ, rfl⟩
    rfl

/-- What a premise under binders provides. -/
theorem binderPremise_spec {source : Authored language n ty}
    {k : Fin (language.rewrites.get n).premises.length} (checked : binderPremise source k = true) :
    ∃ binders x y ρ, (language.rewrites.get n).premises.get k = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
      leftReads source x = true ∧ captureDepth x 0 (language.rewrites.get n).left = some binders.length ∧
      DeclaredInstantiation.bindingArguments? (language.rewrites.get n) source.left.spec binders.length x =
        some (captureSpine binders.length binders.length) ∧
      RuleBinding.dependencies? source.left.spec x = some binders ∧
      RuleBinding.dependencies? source.left.spec y = some binders ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec x (.premise k.val 0 0) [] =
        some (captureSpine binders.length binders.length) ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec y (.premise k.val 0 1) [] =
        some (captureSpine binders.length binders.length) ∧
      y ∉ (language.rewrites.get n).left.freeFvarNames ∧ leftReads source y = false ∧
      y ∈ (language.rewrites.get n).typeContext.map Prod.fst := by
  unfold binderPremise at checked
  cases found : binderEndpoints ((language.rewrites.get n).premises.get k) with
  | none =>
      rw [found] at checked
      cases checked
  | some triple =>
      obtain ⟨binders, x, y⟩ := triple
      rw [found] at checked
      obtain ⟨ρ, shape⟩ := binderEndpoints_eq_some.mp found
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_any_beq,
        List.any_eq_true, List.any_eq_false] at checked
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨reads, captured⟩, spine⟩, sourceFree⟩, targetFree⟩, sourceArguments⟩, targetArguments⟩,
        fresh⟩, unread⟩, declared⟩ := checked
      refine ⟨binders, x, y, ρ, shape, reads, captured, spine, sourceFree, targetFree, sourceArguments,
        targetArguments, ?_, unread, ?_⟩
      · intro inside
        exact fresh y inside (by simp)
      · obtain ⟨other, member, same⟩ := declared
        exact same ▸ member

/-- **The endpoints of a premise under binders**, with the indices of its metavariables. -/
theorem binder_endpoints {source : Authored language n ty} {k : Fin (language.rewrites.get n).premises.length}
    (checked : binderPremise source k = true) :
    ∃ (binders : List TypeExpr) (x y : String) (ρ : TypeExpr)
      (ix iy : Fin (language.rewrites.get n).typeContext.length),
      (language.rewrites.get n).premises.get k = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
      (source.premises k).step = ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
      ((language.rewrites.get n).typeContext.get ix).1 = x ∧
      ((language.rewrites.get n).typeContext.get iy).1 = y ∧
      (∃ input ∈ source.left.compiled.inputOccurrences, inputName input = x ∧
        inputIndex input = metaIndex (language.rewrites.get n) source.left.spec ix) ∧
      captureDepth x 0 (language.rewrites.get n).left = some binders.length ∧
      DeclaredInstantiation.bindingArguments? (language.rewrites.get n) source.left.spec binders.length x =
        some (captureSpine binders.length binders.length) ∧
      RuleBinding.dependencies? source.left.spec x = some binders ∧
      RuleBinding.dependencies? source.left.spec y = some binders ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec x (.premise k.val 0 0) [] =
        some (captureSpine binders.length binders.length) ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec y (.premise k.val 0 1) [] =
        some (captureSpine binders.length binders.length) ∧
      y ∉ (language.rewrites.get n).left.freeFvarNames ∧ leftReads source x = true ∧
      leftReads source y = false := by
  obtain ⟨binders, x, y, ρ, shape, reads, captured, spine, sourceFree, targetFree, sourceArguments, targetArguments,
    fresh, unread, declared⟩ := binderPremise_spec checked
  have stepIs : (source.premises k).step = ⟨binders, ρ, .fvar x, .fvar y⟩ := by
    have found := (source.premises k).found
    rw [List.getElem?_eq_getElem k.isLt, Option.some.injEq] at found
    rw [List.get_eq_getElem] at shape
    rw [shape] at found
    exact (Premise.scopedStep.inj found).symm
  obtain ⟨input, member, named⟩ : ∃ input ∈ source.left.compiled.inputOccurrences, inputName input = x := by
    simpa [leftReads] using reads
  obtain ⟨site, locals, path, name, sort, compiled⟩ := input
  obtain ⟨iy, iyNamed⟩ : ∃ iy : Fin (language.rewrites.get n).typeContext.length,
      ((language.rewrites.get n).typeContext.get iy).1 = y := by
    obtain ⟨entry, entryMember, entryNamed⟩ := List.mem_map.mp declared
    obtain ⟨iy, iyIs⟩ := List.mem_iff_get.mp entryMember
    exact ⟨iy, by rw [iyIs, entryNamed]⟩
  have xNamed : ((language.rewrites.get n).typeContext.get compiled.compiled.index).1 = x := by
    rw [← named]
    exact compiled.compiled.named
  exact ⟨binders, x, y, ρ, compiled.compiled.index, iy, shape, stepIs, xNamed, iyNamed,
    ⟨⟨site, locals, path, name, sort, compiled⟩, member, named, rfl⟩, captured, spine, sourceFree, targetFree,
    sourceArguments, targetArguments, fresh, reads, unread⟩

/-- The targets of a rule whose premises are all under binders, in their order. -/
theorem binderTargets_eq_ofFn {rule : RewriteRule} {bs : Fin rule.premises.length → List TypeExpr}
    {x y : Fin rule.premises.length → String} {ρ : Fin rule.premises.length → TypeExpr}
    (shape : ∀ k, rule.premises.get k = .scopedStep ⟨bs k, ρ k, .fvar (x k), .fvar (y k)⟩) :
    binderTargets rule = List.ofFn y := by
  have endpointsAre : ∀ k, binderEndpoints (rule.premises.get k) = some (bs k, x k, y k) :=
    fun k => binderEndpoints_eq_some.mpr ⟨ρ k, shape k⟩
  unfold binderTargets
  rw [filterMap_eq_map_of_defined (g := fun premise => ((binderEndpoints premise).getD ([], "", "")).2.2)]
  · conv_lhs => rw [← List.ofFn_getElem (xs := rule.premises)]
    rw [List.map_ofFn]
    congr 1
    funext k
    show ((binderEndpoints (rule.premises.get k)).getD ([], "", "")).2.2 = y k
    rw [endpointsAre k]
    rfl
  · intro premise member
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp member
    rw [endpointsAre k]
    rfl

/-! ### Contextual values read through all their capture binders -/

/-- A contextual value is read only from a value whose reach fits the ambient context. -/
theorem reach_le_of_contextualValue? {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {ambient : Nat} {name : String} {value : Pattern} {contextual : RuleBinding.ContextualValue}
    (read : DeclaredInstantiation.contextualValue? rule spec sites ambient name value = some contextual) :
    value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ ambient := by
  unfold DeclaredInstantiation.contextualValue? at read
  dsimp only at read
  split at read
  · omega
  · cases read

/-- **A value read through all its capture binders, in order, is the body of its contextual value.** -/
theorem contextualValue?_eq_of_spine {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {ambient : Nat} {name : String} {value : Pattern} {contextual : RuleBinding.ContextualValue}
    {binders : List TypeExpr} (declared : RuleBinding.dependencies? spec name = some binders)
    (captured : captureDepth name 0 sites = some binders.length)
    (binding : DeclaredInstantiation.bindingArguments? rule spec binders.length name =
      some (captureSpine binders.length binders.length))
    (read : DeclaredInstantiation.contextualValue? rule spec sites ambient name value = some contextual) :
    contextual = ⟨binders, ambient, value⟩ := by
  have depth : (captureDepth name 0 sites).getD 0 = binders.length := by rw [captured]; rfl
  have computed := DeclaredInstantiation.contextualValue?_captureSpine (rule := rule) (sites := sites)
    (value := value) (ambient := ambient) declared (by rw [depth]; exact binding) depth.symm
    (reach_le_of_contextualValue? read)
  exact Option.some.inj (read.symm.trans computed)

/-- **The contextual value of a body at an ambient context**: its metavariable's dependencies, the ambient context,
and its erasure, which is well scoped there. -/
theorem contextualValue_body {rule : RewriteRule} {spec : RuleBindingSpec} {Γ : List TypeExpr}
    (bodies : AmbientBodies language rule spec Γ) (index : Fin rule.typeContext.length) {name : String}
    {binders : List TypeExpr} (named : (rule.typeContext.get index).1 = name)
    (declared : RuleBinding.dependencies? spec name = some binders) :
    contextualValue (bodies (metaIndex rule spec index)) =
        ⟨binders, Γ.length, erase (bodies (metaIndex rule spec index))⟩ ∧
      (erase (bodies (metaIndex rule spec index))).isWellScopedAt (binders.length + Γ.length) = true := by
  have arity : ((metaArities (language := language) rule spec).get (metaIndex rule spec index)).1 = binders := by
    rw [metaArities_get, named, declared]
    rfl
  have lengthIs : ((metaArities (language := language) rule spec).get (metaIndex rule spec index)).1.length =
      binders.length := congrArg List.length arity
  have inScope := Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_wellScoped (bodies (metaIndex rule spec index))
  rw [List.length_append, lengthIs] at inScope
  exact ⟨congrArg (fun dependencies => (⟨dependencies, Γ.length, erase (bodies (metaIndex rule spec index))⟩ :
    RuleBinding.ContextualValue)) arity, inScope⟩

/-- A metavariable held with its dependencies, read by all of them in order, is instantiated by its body. -/
theorem instantiateAt?_fvar_spine {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : Nat}
    {site : RulePatternSite} {assignment : ScopedRuleMatching.Assignment} {name : String}
    {binders : List TypeExpr} {body : Pattern} {depth : Nat} (depthIs : depth = binders.length)
    (held : ScopedRuleMatching.lookup assignment name = some ⟨binders, ambient, body⟩)
    (spine : RuleBinding.arguments? rule spec name site [] = some (captureSpine binders.length binders.length))
    (inScope : body.isWellScopedAt (binders.length + ambient) = true) :
    instantiateAt? rule spec ambient site [] depth assignment (.fvar name) = some body := by
  subst depthIs
  simp only [ScopedRuleMatching.instantiateAt?, ScopedRuleMatching.instantiateWith?, held, spine,
    Option.bind_eq_bind, Option.bind_some]
  have forward := CaptureBindingSpec.instantiateValue?_captureSpine ⟨binders, ambient, body⟩ ambient binders.length
    rfl (Nat.le_refl _) inScope
  simpa only [Nat.sub_self, Substitution.liftBVars_zero] using forward

/-- **A bare metavariable endpoint of a premise under binders erases to its body**, at bodies of any ambient
context, when the premise reads it by all its binders in order. -/
theorem erase_endpoint_at {source : Authored language n ty} (k : Fin (language.rewrites.get n).premises.length)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ)
    {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType)
    {name : String} {binders : List TypeExpr} (index : Fin (language.rewrites.get n).typeContext.length)
    (shape : (if endpoint = 0 then (source.premises k).step.source else (source.premises k).step.target) =
      .fvar name)
    (sameBinders : (source.premises k).step.binders.length = binders.length)
    (named : ((language.rewrites.get n).typeContext.get index).1 = name)
    (declared : RuleBinding.dependencies? source.left.spec name = some binders)
    (spine : RuleBinding.arguments? (language.rewrites.get n) source.left.spec name (.premise k.val 0 endpoint) [] =
      some (captureSpine binders.length binders.length)) :
    erase (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
          position))
        (toListSchema (premiseOperand source.left (source.premises k).found valid operand))) =
      erase (bodies (metaIndex (language.rewrites.get n) source.left.spec index)) := by
  have endpointIs := endpoint_at k bodies valid operand
  rw [shape] at endpointIs
  obtain ⟨valueIs, inScope⟩ := contextualValue_body bodies index named declared
  have held := lookup_totalAssignment bodies (typeContext_nodup source) index
  rw [named, valueIs] at held
  exact Option.some.inj (endpointIs.symm.trans (instantiateAt?_fvar_spine sameBinders held spine inScope))

/-! ### The binding sites of a rule of the binder class -/

/-- The binding site of a premise under binders: its target, under the premise's binders. -/
def binderSite (premise : Premise) : Pattern :=
  match binderEndpoints premise with
  | some (binders, _, target) => .multiLambda binders.length [] (.fvar target)
  | none => .apply "" []

/-- The targets of a rule's premises under binders, each with the number of binders it is bound under. -/
def binderDepths (rule : RewriteRule) : List (String × Nat) :=
  rule.premises.filterMap fun premise => (binderEndpoints premise).map fun endpoints =>
    (endpoints.2.2, endpoints.1.length)

/-- **Premises under binders bind their targets under their binders**, when their sources are bound there. -/
theorem foldl_premiseSites_binder {matched : Pattern} :
    ∀ (premises : List Premise) (sites : List Pattern),
      (∀ premise ∈ premises, ∃ binders x y ρ, premise = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
        captureDepth x 0 matched = some binders.length) →
      premises.foldl (fun acc premise => acc ++ ReferenceStep.premiseSites acc premise) (matched :: sites) =
        matched :: (sites ++ premises.map binderSite)
  | [], sites, _ => by simp
  | premise :: premises, sites, shaped => by
      obtain ⟨binders, x, y, ρ, rfl, captured⟩ := shaped _ List.mem_cons_self
      have depth : ReferenceStep.stepDepth (.apply "" (matched :: sites))
          (.scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩) = binders.length := by
        simp [ReferenceStep.stepDepth, ReferenceStep.inPlaceDepth, ReferenceStep.captureDepth_sites, captured]
      have later := foldl_premiseSites_binder premises (sites ++ [.multiLambda binders.length [] (.fvar y)])
        (fun other member => shaped other (List.mem_cons_of_mem _ member))
      have added : ReferenceStep.premiseSites (matched :: sites) (.scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩) =
          [.multiLambda binders.length [] (.fvar y)] := by
        simp only [ReferenceStep.premiseSites, depth]
      rw [List.foldl_cons, added, List.cons_append, later]
      simp [binderSite, binderEndpoints]

/-- **The binding sites of a rule of the binder class**: its left side, then each premise's target under the
premise's binders. -/
theorem captureSites_binder {rule : RewriteRule}
    (shaped : ∀ premise ∈ rule.premises, ∃ binders x y ρ, premise = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
      captureDepth x 0 rule.left = some binders.length) :
    ReferenceStep.captureSites rule = .apply "" (rule.left :: rule.premises.map binderSite) := by
  simp only [ReferenceStep.captureSites, ReferenceStep.captureSitesOf]
  rw [foldl_premiseSites_binder rule.premises [] shaped, List.nil_append]

theorem captureDepthList_binderSites (name : String) : ∀ (premises : List Premise),
    captureDepthList name 0 (premises.map binderSite) =
      (premises.filterMap fun premise => (binderEndpoints premise).map fun endpoints =>
        (endpoints.2.2, endpoints.1.length)).lookup name
  | [] => rfl
  | premise :: premises => by
      have later := captureDepthList_binderSites name premises
      cases found : binderEndpoints premise with
      | none =>
          have site : binderSite premise = .apply "" [] := by simp only [binderSite, found]
          simp only [List.map_cons, List.filterMap_cons, found, Option.map_none, site]
          simp only [captureDepthList, captureDepth]
          exact later
      | some endpoints =>
          obtain ⟨binders, x, y⟩ := endpoints
          have site : binderSite premise = .multiLambda binders.length [] (.fvar y) := by
            simp only [binderSite, found]
          simp only [List.map_cons, List.filterMap_cons, found, Option.map_some, site]
          by_cases same : y = name
          · subst same
            simp [captureDepthList, captureDepth, List.lookup]
          · have differ : (y == name) = false := beq_eq_false_iff_ne.mpr same
            have differ' : (name == y) = false := beq_eq_false_iff_ne.mpr fun equal => same equal.symm
            simp only [captureDepthList, captureDepth, differ, List.lookup, differ']
            exact later

/-- **Where a rule of the binder class binds a metavariable**: where its left side does, or else under the binders
of the premise whose target it is. -/
theorem captureDepth_captureSites_binder {rule : RewriteRule}
    (shaped : ∀ premise ∈ rule.premises, ∃ binders x y ρ, premise = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
      captureDepth x 0 rule.left = some binders.length) (name : String) :
    captureDepth name 0 (ReferenceStep.captureSites rule) =
      (captureDepth name 0 rule.left).or ((binderDepths rule).lookup name) := by
  rw [captureSites_binder shaped, ReferenceStep.captureDepth_sites, captureDepthList_binderSites]
  rfl

theorem binderDepths_keys (rule : RewriteRule) : (binderDepths rule).map Prod.fst = binderTargets rule := by
  unfold binderDepths binderTargets
  rw [List.map_filterMap]
  congr 1
  funext premise
  cases binderEndpoints premise <;> rfl

theorem lookup_eq_none_of_not_mem {β : Type} {name : String} : ∀ {entries : List (String × β)},
    name ∉ entries.map Prod.fst → entries.lookup name = none
  | [], _ => rfl
  | (key, value) :: rest, absent => by
      simp only [List.map_cons, List.mem_cons, not_or] at absent
      have differ : (name == key) = false := beq_eq_false_iff_ne.mpr absent.1
      simp only [List.lookup, differ]
      exact lookup_eq_none_of_not_mem absent.2

theorem mem_binderDepths {rule : RewriteRule} {k : Fin rule.premises.length} {binders : List TypeExpr}
    {x y : String} {ρ : TypeExpr} (shape : rule.premises.get k = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩) :
    (y, binders.length) ∈ binderDepths rule := by
  refine List.mem_filterMap.mpr ⟨rule.premises.get k, List.mem_iff_get.mpr ⟨k, rfl⟩, ?_⟩
  rw [shape]
  rfl

/-! ### The reference step of a rule of the binder class -/

theorem support_le {sites : Pattern} {ambient : Nat} : ∀ {bindings : Bindings},
    (∀ entry ∈ bindings, entry.2.looseBVarRange - (captureDepth entry.1 0 sites).getD 0 ≤ ambient) →
    DeclaredInstantiation.support sites bindings ≤ ambient
  | [], _ => Nat.zero_le _
  | entry :: rest, fits => by
      change max _ (DeclaredInstantiation.support sites rest) ≤ ambient
      exact max_le (fits entry List.mem_cons_self)
        (support_le fun other member => fits other (List.mem_cons_of_mem _ member))

/-- **The reference reduct is the scoped reduct at an ambient context**, at any rule with an admitted declaration
whose right side carries no collection rest: bindings whose support the ambient context contains, and whose
contextual values there an assignment holds at the right side's metavariables, give the reduct the scoped reading
gives there, whenever it has one. At the empty context this is `ruleReduct?_eq_of_reduct?_at`. -/
theorem ruleReduct?_eq_of_reduct?_ambient {rule : RewriteRule} {spec : RuleBindingSpec}
    (declared : rule.bindings = some spec) (admitted : RuleBinding.admittedFor rule spec = true)
    (restFree : rule.right.restFree = true) {ambient : Nat} {bindings : Bindings}
    (fits : DeclaredInstantiation.support (ReferenceStep.captureSites rule) bindings ≤ ambient)
    {raw : ScopedRuleMatching.Assignment}
    (agree : ∀ name ∈ rule.right.freeFvarNames, ScopedRuleMatching.lookup raw name =
      (bindings.lookup name).bind
        (DeclaredInstantiation.contextualValue? rule spec (ReferenceStep.captureSites rule) ambient name))
    {result : Pattern} (reduced : reduct? rule spec ambient raw = some result) :
    ReferenceStep.ruleReduct? rule bindings = some result := by
  have atAmbient : DeclaredInstantiation.declaredReduct? rule spec (ReferenceStep.captureSites rule) ambient
      bindings = reduct? rule spec ambient raw := by
    unfold DeclaredInstantiation.declaredReduct? reduct?
    refine ScopedRuleMatching.instantiateAt?_congr rule spec ambient .right [] 0 _ _ rule.right fun name inside => ?_
    rw [DeclaredInstantiation.lookup_assignment, agree name inside]
    simp only [Bindings.lookup]
    cases bindings.find? (·.1 == name) <;> rfl
  have atSupport : DeclaredInstantiation.declaredReduct? rule spec (ReferenceStep.captureSites rule)
      (DeclaredInstantiation.support (ReferenceStep.captureSites rule) bindings) bindings = some result := by
    rw [← DeclaredInstantiation.declaredReduct?_ambient admitted fits, atAmbient, reduced]
  cases reads : ReferenceStep.readsByCapture rule with
  | false =>
      rw [ReferenceStep.ruleReduct?_of_declared declared reads]
      exact atSupport
  | true =>
      have covers : ReferenceStep.CoverRight rule bindings := by
        intro entry inside
        have named := DeclaredInstantiation.mem_freeFvarNames_of_mem_spineOccurrences _ _ [] 0 rule.right entry inside
        have looked := lookup_isSome_of_instantiateWith? (operation := Substitution.instantiateBVar) rule.right [] 0
          reduced entry.occurrence.name named
        rw [agree _ named] at looked
        cases bound : bindings.lookup entry.occurrence.name with
        | none => simp [bound] at looked
        | some value =>
            refine ⟨value, rfl, fun kind kinded => ?_⟩
            rw [restKind_eq_none_of_restFree _ _ [] 0 rule.right restFree entry inside] at kinded
            cases kinded
      rw [ReferenceStep.ruleReduct?_of_readsByCapture reads,
        ← ReferenceStep.declaredReduct?_of_readsByCapture declared reads covers]
      exact atSupport

/-- **The premises of a rule of the binder class hold** from bindings holding each source's value and no target,
when each source steps to its target's value under the premise's binders: each premise steps its source in place,
at the depth it is captured at, and binds its target to the result. -/
theorem premisesValid_binder {relEnv : Engine.RelationEnv} {language : LanguageDef.Source} {sites : Pattern} :
    ∀ (premises : List Premise) (steps : List (String × Pattern × String × Pattern)) (bindings : Bindings),
      List.Forall₂ (fun premise (step : String × Pattern × String × Pattern) =>
          (∃ binders ρ, premise = .scopedStep ⟨binders, ρ, .fvar step.1, .fvar step.2.2.1⟩ ∧
            captureDepth step.1 0 sites = some binders.length) ∧
            ReferenceStep.Fixed.Step relEnv language step.2.1 step.2.2.2) premises steps →
      (∀ step ∈ steps, bindings.lookup step.1 = some step.2.1) →
      (∀ step ∈ steps, bindings.lookup step.2.2.1 = none) →
      (steps.map fun step => step.2.2.1).Nodup →
      (∀ step ∈ steps, ∀ other ∈ steps, step.1 ≠ other.2.2.1) →
      ∃ witnesses, ReferenceStep.Fixed.PremisesValid relEnv language sites bindings premises witnesses
        ((steps.map fun step => (step.2.2.1, step.2.2.2)).reverse ++ bindings)
  | _, _, bindings, .nil, _, _, _, _ => ⟨[], by simpa using ReferenceStep.Inputs.PremisesValid.nil (input := .literal) bindings⟩
  | premise :: premises, (x, value, y, candidate) :: steps, bindings,
      .cons ⟨⟨binders, ρ, shape, captured⟩, ⟨witness, valid⟩⟩ rest, sources, targets, distinct, apart => by
      subst shape
      obtain ⟨key, keyFound⟩ := find?_of_lookup (sources _ List.mem_cons_self)
      have moved : ReferenceStep.applyBindingsMoved? sites bindings
          (ReferenceStep.stepDepth sites (.scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩)) (.fvar x) = some value := by
        simp [ReferenceStep.stepDepth, ReferenceStep.inPlaceDepth, captured, ReferenceStep.applyBindingsMoved?,
          keyFound, ReferenceStep.moveBVars, Substitution.liftBVars_zero]
      have targetAbsent : bindings.find? (·.1 == y) = none := by
        have absent := targets _ List.mem_cons_self
        simp only [Bindings.lookup, Option.map_eq_none_iff] at absent
        exact absent
      have merged : mergeBindings bindings [(y, candidate)] = some ((y, candidate) :: bindings) := by
        simp [mergeBindings, targetAbsent]
      simp only [List.map_cons, List.nodup_cons] at distinct
      obtain ⟨⟨witnesses, later⟩⟩ : Nonempty (∃ witnesses, ReferenceStep.Fixed.PremisesValid relEnv language sites
          ((y, candidate) :: bindings) premises witnesses
          ((steps.map fun step => (step.2.2.1, step.2.2.2)).reverse ++ (y, candidate) :: bindings)) :=
        ⟨premisesValid_binder premises steps ((y, candidate) :: bindings) rest
          (fun step member => by
            rw [DeclaredInstantiation.bindings_lookup_cons, ite_eq_right (fun same => apart step
              (List.mem_cons_of_mem _ member) _ List.mem_cons_self same.symm)]
            exact sources step (List.mem_cons_of_mem _ member))
          (fun step member => by
            rw [DeclaredInstantiation.bindings_lookup_cons, ite_eq_right (fun same => distinct.1 (List.mem_map.mpr
              ⟨step, member, same.symm⟩))]
            exact targets step (List.mem_cons_of_mem _ member))
          distinct.2
          (fun step member other otherMember => apart step (List.mem_cons_of_mem _ member) other
            (List.mem_cons_of_mem _ otherMember))⟩
      refine ⟨.premiseStep witness candidate [(y, candidate)] ((y, candidate) :: bindings) :: witnesses, ?_⟩
      have final : ((((x, value, y, candidate) :: steps).map fun step => (step.2.2.1, step.2.2.2)).reverse ++
          bindings) = (steps.map fun step => (step.2.2.1, step.2.2.2)).reverse ++ (y, candidate) :: bindings := by
        simp
      rw [final]
      exact .cons (.step rfl moved valid (by simp [Match.matchPattern]) merged) later

/-- **The reference reduct of a rule of the binder class, at an ambient context.** The reference match of the left
side's instance, after each premise target is bound to the erasure of its body, reduces to the erasure of the
instance of the right side, when the reference match agrees with a scoped match that captures the bodies at that
context. At the empty context and without binders this is `ruleReduct?_congruence`. -/
theorem ruleReduct?_binder {source : Authored language n ty} (inClass : binderRule source = true)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ)
    {bs : Fin (language.rewrites.get n).premises.length → List TypeExpr}
    {x y : Fin (language.rewrites.get n).premises.length → String}
    {ρ : Fin (language.rewrites.get n).premises.length → TypeExpr}
    {iy : Fin (language.rewrites.get n).premises.length → Fin (language.rewrites.get n).typeContext.length}
    (shape : ∀ k, (language.rewrites.get n).premises.get k = .scopedStep ⟨bs k, ρ k, .fvar (x k), .fvar (y k)⟩)
    (captured : ∀ k, captureDepth (x k) 0 (language.rewrites.get n).left = some (bs k).length)
    (yNamed : ∀ k, ((language.rewrites.get n).typeContext.get (iy k)).1 = y k)
    (targetDeclared : ∀ k, RuleBinding.dependencies? source.left.spec (y k) = some (bs k))
    (fresh : ∀ k, y k ∉ (language.rewrites.get n).left.freeFvarNames)
    (targetUnread : ∀ k, leftReads source (y k) = false)
    {raw : ScopedRuleMatching.Assignment} {initial : Bindings}
    (initialMatched : initial ∈ ReferenceStep.matchRule (language.rewrites.get n)
      (erase (ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
        (fun _ position => .var (injPrefix [] position)) source.left.compiled.term)))
    (agree : ∀ name, ScopedRuleMatching.lookup raw name =
      (initial.lookup name).bind (DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
        (language.rewrites.get n).left Γ.length name))
    (rawCaptures : ContextualCapturesInputs source.left.compiled.inputOccurrences raw bodies) :
    ReferenceStep.ruleReduct? (language.rewrites.get n)
        ((List.ofFn fun k => (y k, erase (bodies (metaIndex (language.rewrites.get n) source.left.spec
          (iy k))))).reverse ++ initial) =
      some (erase (ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
        (fun _ position => .var (injPrefix [] position)) (outputTerm source.left source.right))) := by
  have checked := inClass
  simp only [binderRule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨_, targetsNodup⟩, rightCovered⟩, canonical⟩, -⟩ := checked
  have targetsOfFn := binderTargets_eq_ofFn shape
  have shaped : ∀ premise ∈ (language.rewrites.get n).premises, ∃ binders x y ρ,
      premise = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
        captureDepth x 0 (language.rewrites.get n).left = some binders.length := by
    intro premise member
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp member
    exact ⟨bs k, x k, y k, ρ k, shape k, captured k⟩
  have targetCapture : ∀ k, captureDepth (y k) 0 (ReferenceStep.captureSites (language.rewrites.get n)) =
      some (bs k).length := by
    intro k
    rw [captureDepth_captureSites_binder shaped, DeclaredInstantiation.captureDepth_of_firstOccurrence?_none _ 0 _
      (firstOccurrence?_eq_none _ (fresh k)), Option.none_or]
    exact lookup_of_nodup_keys (by rw [binderDepths_keys]; exact targetsNodup) (mem_binderDepths (shape k))
  have otherCapture : ∀ name, name ∉ binderTargets (language.rewrites.get n) →
      captureDepth name 0 (ReferenceStep.captureSites (language.rewrites.get n)) =
        captureDepth name 0 (language.rewrites.get n).left := by
    intro name absent
    rw [captureDepth_captureSites_binder shaped,
      lookup_eq_none_of_not_mem (by rw [binderDepths_keys]; exact absent), Option.or_none]
  -- The final bindings: each target bound to the erasure of its body, then the reference match.
  let front : Bindings :=
    List.ofFn fun k => (y k, erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (iy k))))
  have frontKeys : front.map Prod.fst = List.ofFn y := by
    simp only [front, List.map_ofFn]
    rfl
  have initialKeys : ∀ entry ∈ initial, entry.1 ∈ (language.rewrites.get n).left.freeFvarNames :=
    fun entry member => keys_of_mem_matchPatternReading _ _ _ _ [] 0 initial initialMatched entry member
  have finalDistinct : ((front.reverse ++ initial).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_reverse, frontKeys, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (targetsOfFn ▸ targetsNodup),
      nodup_of_mem_matchPatternReading _ _ _ _ [] 0 initial initialMatched, ?_⟩
    intro a inFront b inInitial same
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp inFront)
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inInitial
    exact fresh k (same ▸ initialKeys entry member)
  have finalTarget : ∀ k, Bindings.lookup (front.reverse ++ initial) (y k) =
      some (erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) := fun k =>
    lookup_of_nodup finalDistinct (entry := (y k, erase (bodies (metaIndex (language.rewrites.get n)
      source.left.spec (iy k))))) (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)))
  have finalLeft : ∀ name value, initial.lookup name = some value →
      Bindings.lookup (front.reverse ++ initial) name = some value := by
    intro name value bound
    obtain ⟨key, keyFound⟩ := find?_of_lookup bound
    have named : key = name := by simpa using List.find?_some keyFound
    exact lookup_of_nodup finalDistinct (entry := (name, value))
      (List.mem_append_right _ (named ▸ List.mem_of_find?_eq_some keyFound))
  have targetValue : ∀ k, DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
      (ReferenceStep.captureSites (language.rewrites.get n)) Γ.length (y k)
        (erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) =
      some ⟨bs k, Γ.length, erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (iy k)))⟩ := by
    intro k
    have depth : (captureDepth (y k) 0 (ReferenceStep.captureSites (language.rewrites.get n))).getD 0 =
        (bs k).length := by
      rw [targetCapture k]
      rfl
    have bound := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp
      (contextualValue_body bodies (iy k) (yNamed k) (targetDeclared k)).2
    refine DeclaredInstantiation.contextualValue?_captureSpine (targetDeclared k) ?_ depth.symm
      (by rw [depth]; omega)
    rw [depth]
    unfold DeclaredInstantiation.bindingArguments?
    rw [firstOccurrence?_eq_none _ (fresh k)]
  show ReferenceStep.ruleReduct? (language.rewrites.get n) (front.reverse ++ initial) = _
  refine ruleReduct?_eq_of_reduct?_ambient (ambient := Γ.length)
    (raw := totalAssignment (language.rewrites.get n) source.left.spec bodies) source.left.attached
    source.left.admitted (right_restFree source) ?_ ?_ (reduct?_totalAssignment_at canonical bodies)
  · apply support_le
    intro entry member
    rcases List.mem_append.mp member with inFront | inInitial
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp inFront)
      dsimp only
      rw [targetCapture k]
      have bound := (Pattern.isWellScopedAt_iff_looseBVarRange_le _ _).mp
        (contextualValue_body bodies (iy k) (yNamed k) (targetDeclared k)).2
      simp only [Option.getD_some]
      omega
    · have absent : entry.1 ∉ binderTargets (language.rewrites.get n) := by
        intro inTargets
        rw [targetsOfFn] at inTargets
        obtain ⟨k, named⟩ := List.mem_ofFn.mp inTargets
        exact fresh k (named ▸ initialKeys entry inInitial)
      rw [otherCapture entry.1 absent]
      have leftScoped : (erase (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
          source.left.compiled.term)).isWellScopedAt Γ.length = true :=
        Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_wellScoped _
      obtain ⟨contextual, readIs⟩ := Option.isSome_iff_exists.mp
        (DeclaredInstantiation.contextualValue?_isSome_of_matchRule source.left.attached initialMatched leftScoped
          entry.1 entry.2 (lookup_of_nodup (nodup_of_mem_matchPatternReading _ _ _ _ [] 0 initial initialMatched)
            inInitial))
      exact reach_le_of_contextualValue? readIs
  · intro name inside
    have covered := rightCovered name inside
    simp only [Bool.or_eq_true] at covered
    rcases covered with reads | isTarget
    · obtain ⟨input, member, named⟩ : ∃ input ∈ source.left.compiled.inputOccurrences, inputName input = name := by
        simpa [leftReads] using reads
      have notTarget : name ∉ binderTargets (language.rewrites.get n) := by
        intro inTargets
        rw [targetsOfFn] at inTargets
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp inTargets
        rw [targetUnread k] at reads
        cases reads
      have held := rawCaptures input member
      rw [named, agree name] at held
      cases bound : initial.lookup name with
      | none => rw [bound] at held; cases held
      | some value =>
          rw [bound, Option.bind_some] at held
          rw [finalLeft name value bound, Option.bind_some]
          have sitesSame : DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
              (ReferenceStep.captureSites (language.rewrites.get n)) Γ.length name value =
              DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
                (language.rewrites.get n).left Γ.length name value := by
            simp only [DeclaredInstantiation.contextualValue?, otherCapture name notTarget]
          rw [sitesSame, held]
          obtain ⟨site, locals, path, other, sort, compiled⟩ := input
          have indexName : ((language.rewrites.get n).typeContext.get compiled.compiled.index).1 = name :=
            named ▸ compiled.compiled.named
          have found := lookup_totalAssignment bodies (typeContext_nodup source) compiled.compiled.index
          rw [indexName] at found
          exact found
    · rw [targetsOfFn] at isTarget
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.contains_iff_mem.mp isTarget)
      rw [finalTarget k, Option.bind_some, targetValue k]
      have found := lookup_totalAssignment bodies (typeContext_nodup source) (iy k)
      rw [yNamed k, (contextualValue_body bodies (iy k) (yNamed k) (targetDeclared k)).1] at found
      exact found

/-- **Soundness at a rule of the binder class, at an ambient context.** When each premise's source instance, under
the premise's binders, steps to its target instance, the instance of the left side steps to the instance of the
right side, by the reference step at that rule. -/
theorem step_of_premises_binder {relEnv : Engine.RelationEnv} {source : Authored language n ty}
    (read : Authored.read language n ty = some source) (inClass : binderRule source = true)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ)
    (premises : ∀ k : Fin (language.rewrites.get n).premises.length,
      ReferenceStep.Fixed.Step relEnv language
        (erase (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
          (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
            position))
          (toListSchema (premiseOperand source.left (source.premises k).found (by decide)
            (source.premises k).source))))
        (erase (ContextualAssignment.instantiate bodies
          (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
          (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
            position))
          (toListSchema (premiseOperand source.left (source.premises k).found (by decide)
            (source.premises k).target))))) :
    ReferenceStep.Fixed.Step relEnv language
      (erase (ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
        (fun _ position => .var (injPrefix [] position)) source.left.compiled.term))
      (erase (ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
        (fun _ position => .var (injPrefix [] position)) (outputTerm source.left source.right))) := by
  have checked := inClass
  simp only [binderRule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨allPremises, targetsNodup⟩, -⟩, -⟩, -⟩ := checked
  choose bs x y ρ ix iy shape stepIs xNamed yNamed xInput captured spine sourceDeclared targetDeclared
    sourceArguments targetArguments fresh sourceReads targetUnread using
    fun k => binder_endpoints (source := source) (allPremises k (List.mem_finRange k))
  have targetsOfFn := binderTargets_eq_ofFn shape
  obtain ⟨raw, matched, rawCaptures⟩ := raw_match_at read bodies
  obtain ⟨initial, initialMatched, agree⟩ := DeclaredInstantiation.matchRule_of_matchRuleAt source.left.attached matched
  -- The premise steps, at the bodies of their endpoints.
  have premiseSteps : ∀ k, ReferenceStep.Fixed.Step relEnv language
      (erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (ix k))))
      (erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) := by
    intro k
    have stepped := premises k
    rw [erase_endpoint_at k bodies (by decide) (source.premises k).source (ix k) (by rw [stepIs k]; rfl)
        (by rw [stepIs k]) (xNamed k) (sourceDeclared k) (sourceArguments k),
      erase_endpoint_at k bodies (by decide) (source.premises k).target (iy k) (by rw [stepIs k]; rfl)
        (by rw [stepIs k]) (yNamed k) (targetDeclared k) (targetArguments k)] at stepped
    exact stepped
  -- The reference match binds each source to the erasure of its body, as captured under the premise's binders.
  have sourceValue : ∀ k, initial.lookup (x k) =
      some (erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (ix k)))) := by
    intro k
    obtain ⟨input, member, inputNamed, indexed⟩ := xInput k
    have held := rawCaptures input member
    rw [inputNamed, indexed, agree (x k)] at held
    cases bound : initial.lookup (x k) with
    | none => rw [bound] at held; cases held
    | some value =>
        rw [bound, Option.bind_some] at held
        have recovered := contextualValue?_eq_of_spine (sourceDeclared k) (captured k) (spine k) held
        rw [(contextualValue_body bodies (ix k) (xNamed k) (sourceDeclared k)).1] at recovered
        exact congrArg some (congrArg RuleBinding.ContextualValue.body recovered).symm
  -- The reduct at the final bindings is the erasure of the instance of the right side.
  have reduced := ruleReduct?_binder inClass bodies shape captured yNamed targetDeclared fresh targetUnread
    initialMatched agree rawCaptures
  -- The premises hold, binding each target to the erasure of its body.
  let steps : List (String × Pattern × String × Pattern) := List.ofFn fun k =>
    (x k, erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (ix k))), y k,
      erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (iy k))))
  have stepsTargets : (steps.map fun step => step.2.2.1) = List.ofFn y := by
    simp only [steps, List.map_ofFn]
    rfl
  obtain ⟨witnesses, premisesHold⟩ := premisesValid_binder (relEnv := relEnv) (language := language)
    (sites := ReferenceStep.captureSites (language.rewrites.get n)) (language.rewrites.get n).premises steps initial
    (by
      conv_lhs => rw [← List.ofFn_getElem (xs := (language.rewrites.get n).premises)]
      refine forall₂_ofFn fun k => ⟨⟨bs k, ρ k, by rw [← List.get_eq_getElem]; exact shape k,
        captureDepth_captureSites_of_left (captured k)⟩, premiseSteps k⟩)
    (by
      intro step member
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      exact sourceValue k)
    (by
      intro step member
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      exact lookup_eq_none_of_mem_matchRule initialMatched (fresh k))
    (by rw [stepsTargets, ← targetsOfFn]; exact targetsNodup)
    (by
      intro step member other otherMember same
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp otherMember
      have reads := sourceReads k
      simp only at same
      rw [same, targetUnread j] at reads
      cases reads)
  have finalIs : (steps.map fun step => (step.2.2.1, step.2.2.2)) =
      List.ofFn fun k => (y k, erase (bodies (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) := by
    simp only [steps, List.map_ofFn]
    rfl
  rw [finalIs] at premisesHold
  exact ⟨.rule n initial witnesses, .rule (by simp) initialMatched premisesHold reduced⟩

/-- **Induction over derivations at every ambient context**: a property of claims that each rule, read at each
ambient context, carries from the instances of its premises to the instance of its conclusion holds of every
derived claim. -/
theorem holds_induction {motive : Claims (signatureOf language) (objectFrame (signatureOf language)) → Prop}
    (rule : ∀ (site : ReadRule language) (Γ : List TypeExpr)
      (bodies : ContextualAssignment (signatureOf language) (metaArities (language := language)
        (language.rewrites.get site.1.1) ((Authored.read language site.1.1 site.1.2).get site.2).left.spec) Γ),
      (∀ premise ∈ ((Authored.read language site.1.1 site.1.2).get site.2).inference.premises,
        motive ((extendAmbientJudgment Γ premise).instantiate (G := objectFrame (signatureOf language))
          (liftBodies (noMetas (signatureOf language)) bodies))) →
      motive ((extendAmbientJudgment Γ ((Authored.read language site.1.1 site.1.2).get site.2).conclusion
        ).instantiate (G := objectFrame (signatureOf language)) (liftBodies (noMetas (signatureOf language)) bodies)))
    {judgment : Claims (signatureOf language) (objectFrame (signatureOf language))}
    (holds : (presentation language).Holds judgment) : motive judgment := by
  induction holds with
  | rule site assignment _ ih =>
      obtain ⟨read, Γ⟩ := site
      obtain ⟨bodies, rfl⟩ := liftBodies_surjective_at assignment
      exact rule read Γ bodies fun premise inside => ih _ (List.mem_map.mpr ⟨premise, inside, rfl⟩)

/-- **Soundness of the presentation for the binder class, at every ambient context.** When every rule that reads,
at every result type, is in the binder class, a claim that holds between object terms of any ambient context is a
reference step between their erasures, premises and all: each derivation tree of the presentation, with its
premises under binders opened at fresh variables, is a reference derivation. At the empty context and without
binders this is `holds_sound_congruence`. -/
theorem holds_sound_binder {relEnv : Engine.RelationEnv}
    (inClass : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      binderRule ((Authored.read language n ty).get read) = true)
    {Γ : List TypeExpr} {s t : Term (signatureOf language) Γ ty}
    (holds : (presentation language).Holds (claim (F := objectFrame (signatureOf language))
      (includeTerm (noMetas (signatureOf language)) s) (includeTerm (noMetas (signatureOf language)) t))) :
    ReferenceStep.Fixed.Step relEnv language (erase s) (erase t) := by
  suffices key : ∀ (judgment : Claims (signatureOf language) (objectFrame (signatureOf language))),
      (presentation language).Holds judgment →
        ∀ (Δ : List TypeExpr) (ρ : TypeExpr) (a b : Term (signatureOf language) Δ ρ),
          judgment = claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) a)
            (includeTerm (noMetas (signatureOf language)) b) →
          ReferenceStep.Fixed.Step relEnv language (erase a) (erase b) from
    key _ holds Γ ty s t rfl
  intro judgment holds
  refine holds_induction (motive := fun judgment => ∀ (Δ : List TypeExpr) (ρ : TypeExpr)
      (a b : Term (signatureOf language) Δ ρ),
      judgment = claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) a)
        (includeTerm (noMetas (signatureOf language)) b) →
      ReferenceStep.Fixed.Step relEnv language (erase a) (erase b)) ?_ holds
  intro site Δ bodies ih Δ' ρ a b concluded
  obtain ⟨⟨k, sort⟩, read⟩ := site
  have instanced := (conclusionAt_instance (noMetas (signatureOf language)) _ Δ bodies).symm.trans concluded
  obtain rfl : Δ = Δ' := congrArg Judgment.context instanced
  obtain rfl : sort = ρ := congrArg Judgment.head instanced
  obtain ⟨left, right⟩ := claim_injective instanced
  rw [← includeTerm_injective left, ← includeTerm_injective right]
  refine step_of_premises_binder (Option.some_get read).symm (inClass k sort read) bodies fun j => ?_
  exact ih _ (List.mem_ofFn.mpr ⟨j, rfl⟩) _ _ _ _ (premiseAt_instance (noMetas (signatureOf language)) _ Δ bodies j)

/-- **The transform step is sound for the binder class, at every ambient context**: what the compiled transform
step answers between object terms of any ambient context is a reference step between their erasures. -/
theorem transform_sound_binder {relEnv : Engine.RelationEnv}
    (inClass : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      binderRule ((Authored.read language n ty).get read) = true)
    {Γ : List TypeExpr} {s t : Term (signatureOf language) Γ ty}
    (answered : ((presentation language).firings (label language)).calls.leastModel
      (claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) ()) :
    ReferenceStep.Fixed.Step relEnv language (erase s) (erase t) :=
  holds_sound_binder inClass ((transform_iff_holds language _).mp answered)

end BinderSoundness

/-! ## The endpoints of a premise under binders are the bodies -/

section BinderEndpoints

open Mettapedia.OSLF.MeTTaIL.Syntax (RulePatternSite)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureSpine)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (eraseArguments variableIndex)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaIndex CompiledOccurrence)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (OutputSchema outputAssembly
  sourceHeight AuthoredOutputSchema SchemaSignature)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (AmbientBodies)
open Mettapedia.GSLT.Compilation.ScopedStepInference (premiseOperand)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (toListSchema list_roundtrip)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- A term erasing to a bound variable is that variable. -/
theorem var_of_erase_bvar {bound : List TypeExpr} {sort : TypeExpr} :
    ∀ (t : Term (signatureOf language) bound sort) {j : Nat}, erase t = .bvar j →
      ∃ position : Var bound sort, t = .var position ∧ variableIndex position = j
  | .var position, _, erased => ⟨position, rfl, by simpa [erase] using erased⟩
  | .op operator arguments, _, erased => by
      exfalso
      cases operator with
      | constructor => simp [erase] at erased
      | collectionConstructor => simp [erase] at erased
      | collection => simp [erase] at erased
      | lambda => unfold erase at erased; split at erased <;> (try split at erased) <;> simp at erased
      | multiLambda => unfold erase at erased; split at erased <;> (try split at erased) <;> simp at erased
      | subst => unfold erase at erased; split at erased <;> (try split at erased) <;> simp at erased

/-- Two variables of one context and sort at the same index are the same variable. -/
theorem var_eq_of_index : ∀ {bound : List TypeExpr} {sort : TypeExpr} (first second : Var bound sort),
    variableIndex first = variableIndex second → first = second
  | _, _, .zero, .zero, _ => rfl
  | _, _, .zero, .succ _, same => by simp [variableIndex] at same
  | _, _, .succ _, .zero, same => by simp [variableIndex] at same
  | _, _, .succ first, .succ second, same =>
      congrArg Var.succ (var_eq_of_index first second (by simpa [variableIndex] using same))

/-- **A spine of arguments erasing to consecutive bound variables reads each dependency as a variable**, at the
index of its position past the spine's start. -/
theorem argsToSub_spine : ∀ {dependencies bound : List TypeExpr} (start : Nat)
    (arguments : Args (signatureOf language) (dependencies.map fun sort => ([], sort)) bound),
    eraseArguments arguments = (List.range dependencies.length).map (fun i => Pattern.bvar (start + i)) →
    ∀ sort (position : Var dependencies sort), ∃ image : Var bound sort,
      argsToSub arguments sort position = .var image ∧ variableIndex image = start + variableIndex position
  | [], _, _, .nil, _, _, position => nomatch position
  | _ :: dependencies, _, start, .cons head tail, erased, sort, position => by
      simp only [eraseArguments, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
        List.cons.injEq] at erased
      obtain ⟨headErased, tailErased⟩ := erased
      cases position with
      | zero =>
          obtain ⟨image, rfl, index⟩ := var_of_erase_bvar head headErased
          exact ⟨image, rfl, by simp [variableIndex, index]⟩
      | succ position =>
          have shifted : eraseArguments tail =
              (List.range dependencies.length).map (fun i => Pattern.bvar (start + 1 + i)) := by
            rw [tailErased]
            refine List.map_congr_left fun i _ => ?_
            simp only [Function.comp_apply, Pattern.bvar.injEq]
            omega
          obtain ⟨image, isVar, index⟩ := argsToSub_spine (start + 1) tail shifted sort position
          exact ⟨image, isVar, by simp only [variableIndex]; omega⟩

/-- Joining the injections of a prefix and of an ambient context, after any renaming, reads every variable as its
renaming. -/
theorem joinSub_split {Γ Δ : List TypeExpr} : ∀ (binders : List TypeExpr)
    (rename : ∀ sort, Var (binders ++ Γ) sort → Var Δ sort) (sort : TypeExpr) (position : Var (binders ++ Γ) sort),
    ContextualAssignment.joinSub (S := signatureOf language)
        (fun other inner => Term.var (rename other (injPrefix (S := signatureOf language) binders (Γ := Γ) inner)))
        (fun other outer => Term.var (rename other (weakenVar (S := signatureOf language) binders outer)))
        sort position =
      .var (rename sort position)
  | [], _, _, _ => rfl
  | _ :: _, _, _, .zero => rfl
  | _ :: binders, rename, sort, .succ position =>
      joinSub_split binders (fun other inner => rename other (.succ inner)) sort position

/-- **A metavariable read by all its local binders, in order, is its body**: applied to the binders' variables,
innermost first, under those binders at an ambient context, a body is itself. -/
theorem bind_spine_heq {dependencies Ξ Γ : List TypeExpr} (same : dependencies = Ξ) {sort : TypeExpr}
    (arguments : Args (signatureOf language) (dependencies.map fun d => ([], d)) Ξ)
    (spine : eraseArguments arguments = captureSpine Ξ.length Ξ.length)
    (body : Term (signatureOf language) (dependencies ++ Γ) sort) :
    HEq (Mettapedia.OSLF.Binding.bind (ContextualAssignment.joinSub
        (fun other inner => Mettapedia.OSLF.Binding.bind (fun _ position => Term.var
          (injPrefix (S := signatureOf language) Ξ (Γ := Γ) position)) (argsToSub arguments other inner))
        (fun _ position => Term.var (weakenVar (S := signatureOf language) Ξ position))) body) body := by
  subst same
  have reads : ∀ other (inner : Var dependencies other), argsToSub arguments other inner = .var inner := by
    intro other inner
    obtain ⟨image, isVar, index⟩ := argsToSub_spine 0 arguments
      (by rw [spine]; simp [captureSpine]) other inner
    rw [isVar, var_eq_of_index image inner (by omega)]
  have identity : ContextualAssignment.joinSub (S := signatureOf language)
      (fun other inner => Mettapedia.OSLF.Binding.bind (fun _ position => Term.var
        (injPrefix (S := signatureOf language) dependencies (Γ := Γ) position)) (argsToSub arguments other inner))
      (fun _ position => Term.var (weakenVar (S := signatureOf language) dependencies position)) =
        fun _ position => Term.var position := by
    funext other position
    simp only [reads, Mettapedia.OSLF.Binding.bind]
    exact joinSub_split dependencies (fun _ position => position) other position
  rw [identity, Mettapedia.OSLF.Binding.bind_id]

/-- Contextual instantiation respects heterogeneous equality of schema terms of equal sorts. -/
theorem contextual_instantiate_heq {rule : RewriteRule} {spec : RuleBindingSpec} {Γ Ξ Δ : List TypeExpr}
    (bodies : ContextualAssignment (signatureOf language) (metaArities (language := language) rule spec) Γ)
    (ambient : Sub (signatureOf language) Γ Δ) (valuation : Sub (signatureOf language) Ξ Δ) {s s' : TypeExpr}
    (same : s = s') {t : Term (SchemaSignature language rule spec) Ξ s}
    {t' : Term (SchemaSignature language rule spec) Ξ s'} (related : HEq t t') :
    HEq (ContextualAssignment.instantiate bodies ambient valuation t)
      (ContextualAssignment.instantiate bodies ambient valuation t') := by
  subst same
  rw [eq_of_heq related]

/-- **A bare metavariable output read by all its local binders is its body**, instantiated at an ambient context
under those binders, through an equal declaration and an equal context. Without binders and at the empty context
this is `instantiate_output_fvar_heq`. -/
theorem instantiate_output_spine_heq {rule : RewriteRule} {spec other : RuleBindingSpec} (same : other = spec)
    {site : RulePatternSite} {locals Ξ : List TypeExpr} {sort : TypeExpr} {source : Pattern}
    {compiled : OutputSchema language rule other locals source sort}
    (found : (outputAssembly language rule other site).walk (sourceHeight source) locals [] source sort =
      some compiled)
    {name : String} (named : source = .fvar name)
    {term : Term (SchemaSignature language rule spec) Ξ sort} (related : HEq term compiled.term)
    (moved : locals = Ξ) {Γ : List TypeExpr}
    (bodies : ContextualAssignment (signatureOf language) (metaArities (language := language) rule spec) Γ)
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    {index : Fin rule.typeContext.length} (indexed : (rule.typeContext.get index).1 = name)
    (declared : RuleBinding.dependencies? spec name = some Ξ)
    (spine : RuleBinding.arguments? rule spec name site [] = some (captureSpine Ξ.length Ξ.length)) :
    HEq (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf language) Ξ position))
        (fun _ position => .var (injPrefix (S := signatureOf language) Ξ (Γ := Γ) position)) term)
      (bodies (metaIndex rule spec index)) := by
  subst same
  subst moved
  obtain ⟨occurrence, termIs⟩ := output_term_of_fvar named found
  rw [eq_of_heq related, termIs]
  have indexIs : occurrence.index = index := index_eq_of_name distinct (occurrence.named.trans indexed.symm)
  subst indexIs
  have arity : ((metaArities (language := language) rule other).get (metaIndex rule other occurrence.index)).1 =
      locals := Option.some.inj (occurrence.declared.symm.trans declared)
  have argumentsErased : eraseArguments occurrence.arguments = captureSpine locals.length locals.length :=
    Option.some.inj (occurrence.source.symm.trans spine)
  refine (contextual_instantiate_heq bodies _ _ occurrence.result_sort.symm (heq_of_cast_index
    (fun z => Term (Mettapedia.OSLF.Binding.withMetas (signatureOf language)
      (metaArities (language := language) rule other)) locals z)
    occurrence.result_sort occurrence.schemaTerm)).trans ?_
  simp only [CompiledOccurrence.schemaTerm, ContextualAssignment.instantiate,
    ContextualAssignment.instantiateArgs_embedArgs, ContextualAssignment.apply]
  have readArguments : argsToSub (bindArgs (fun _ position => Term.var (injPrefix (S := signatureOf language) locals
      (Γ := Γ) position)) occurrence.arguments) = fun other inner =>
        Mettapedia.OSLF.Binding.bind (fun _ position => Term.var (injPrefix (S := signatureOf language) locals
          (Γ := Γ) position)) (argsToSub occurrence.arguments other inner) :=
    funext fun other => funext fun inner => argsToSub_bindArgs _ _ occurrence.arguments other inner
  rw [readArguments]
  exact bind_spine_heq arity occurrence.arguments argumentsErased _

/-- The instance of an endpoint of a rule's premise at bodies of an ambient context: a term in the context of the
premise's binders followed by the ambient context. -/
def endpointAt (source : Authored language n ty) (k : Fin (language.rewrites.get n).premises.length)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ)
    {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType) :
    Term (signatureOf language) ((source.premises k).step.binders ++ Γ) (source.premises k).step.resultType :=
  ContextualAssignment.instantiate bodies
    (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
    (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
      position))
    (toListSchema (premiseOperand source.left (source.premises k).found valid operand))

/-- **The instance of a premise endpoint under binders is the body of its metavariable**, at bodies of any ambient
context, when the premise reads it by all its binders in order: the premise is a claim between bodies, in the
context of the premise's binders followed by the ambient context. Its erasure is `erase_endpoint_at`. -/
theorem endpoint_heq_at {source : Authored language n ty} (k : Fin (language.rewrites.get n).premises.length)
    {Γ : List TypeExpr} (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ)
    {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType)
    {name : String} (index : Fin (language.rewrites.get n).typeContext.length)
    (shape : (if endpoint = 0 then (source.premises k).step.source else (source.premises k).step.target) =
      .fvar name)
    (named : ((language.rewrites.get n).typeContext.get index).1 = name)
    (declared : RuleBinding.dependencies? source.left.spec name = some (source.premises k).step.binders)
    (spine : RuleBinding.arguments? (language.rewrites.get n) source.left.spec name (.premise k.val 0 endpoint) [] =
      some (captureSpine (source.premises k).step.binders.length (source.premises k).step.binders.length)) :
    HEq (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf language) (source.premises k).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf language) (source.premises k).step.binders (Γ := Γ)
          position))
        (toListSchema (premiseOperand source.left (source.premises k).found valid operand)))
      (bodies (metaIndex (language.rewrites.get n) source.left.spec index)) := by
  obtain ⟨term, operandIs, related⟩ := premiseOperand_heq source.left (source.premises k).found valid operand
  rw [operandIs, list_roundtrip]
  have localsIs : operand.locals = (source.premises k).step.binders := by
    have context := operand.atBinders
    rw [RuleBinding.siteBinders?_scopedStep _ k.val (source.premises k).step (source.premises k).found endpoint
      valid] at context
    exact (Option.some.inj context).symm
  exact instantiate_output_spine_heq (Option.some.inj (operand.attached.symm.trans source.left.attached))
    operand.compiled_from (operand_source valid operand shape) related localsIs bodies (typeContext_nodup source)
    named declared spine

end BinderEndpoints

/-! ## Completeness: the premises under binders, read back -/

section BinderCompleteness

open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth mergeBindings)

/-- **The premises of a rule of the binder class, read back from their witnesses.** Valid witnesses for premises
under binders, from bindings holding each source and no target, step each source's value, read in place under the
premise's binders, to a candidate by a smaller witness, and bind each target to its candidate, in order. -/
theorem premisesValid_binder_inv {relEnv : Engine.RelationEnv} {language : LanguageDef.Source} {sites : Pattern} :
    ∀ (premises : List Premise) (witnesses : List ReferenceStep.Witness) (bindings final : Bindings),
      ReferenceStep.Fixed.PremisesValid relEnv language sites bindings premises witnesses final →
      (∀ premise ∈ premises, ∃ binders x y ρ, premise = .scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩ ∧
        captureDepth x 0 sites = some binders.length ∧ (bindings.lookup x).isSome = true ∧
        bindings.lookup y = none) →
      (premises.filterMap fun premise => (binderEndpoints premise).map fun endpoints => endpoints.2.2).Nodup →
      ∃ steps : List (String × Pattern × String × Pattern),
        List.Forall₂ (fun premise (step : String × Pattern × String × Pattern) =>
          (∃ binders ρ, premise = .scopedStep ⟨binders, ρ, .fvar step.1, .fvar step.2.2.1⟩) ∧
            bindings.lookup step.1 = some step.2.1 ∧
            ∃ witness, sizeOf witness < sizeOf witnesses ∧
              ReferenceStep.Fixed.StepValid relEnv language step.2.1 witness step.2.2.2) premises steps ∧
        final = (steps.map fun step => (step.2.2.1, step.2.2.2)).reverse ++ bindings
  | [], _, bindings, _, valid, _, _ => by
      cases valid
      exact ⟨[], .nil, by simp⟩
  | premise :: premises, _, bindings, final, valid, shaped, distinct => by
      cases valid with
      | @cons _ _ middle _ _ _ headWitness tailWitnesses head rest =>
          obtain ⟨binders, x, y, ρ, rfl, captured, bound, unbound⟩ := shaped _ List.mem_cons_self
          cases head with
          | base isBase _ => simp [ReferenceStep.isBase] at isBase
          | @step _ _ matchedBindings result _ src tgt instantiated candidate subWitness endpoints moved stepped
              matched merged =>
              simp only [ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
              obtain ⟨rfl, rfl⟩ := endpoints
              obtain ⟨value, valueFound⟩ := Option.isSome_iff_exists.mp bound
              obtain ⟨key, keyFound⟩ := find?_of_lookup valueFound
              have computed : ReferenceStep.applyBindingsMoved? sites bindings
                  (ReferenceStep.stepDepth sites (.scopedStep ⟨binders, ρ, .fvar x, .fvar y⟩)) (.fvar x) =
                    some value := by
                simp [ReferenceStep.stepDepth, ReferenceStep.inPlaceDepth, captured, ReferenceStep.applyBindingsMoved?,
                  keyFound, ReferenceStep.moveBVars, Substitution.liftBVars_zero]
              obtain rfl : value = instantiated := Option.some.inj (computed.symm.trans moved)
              simp only [Match.matchPattern, List.mem_singleton] at matched
              subst matched
              have targetAbsent : bindings.find? (·.1 == y) = none := by
                simp only [Bindings.lookup, Option.map_eq_none_iff] at unbound
                exact unbound
              have mergedIs : mergeBindings bindings [(y, candidate)] = some ((y, candidate) :: bindings) := by
                simp [mergeBindings, targetAbsent]
              obtain rfl : (y, candidate) :: bindings = _ := Option.some.inj (mergedIs.symm.trans merged)
              simp only [binderEndpoints, Option.map_some, List.filterMap_cons, List.nodup_cons] at distinct
              obtain ⟨steps, related, finalIs⟩ := premisesValid_binder_inv premises tailWitnesses
                ((y, candidate) :: bindings) final rest
                (fun premise' member => by
                  obtain ⟨binders', x', y', ρ', shape', captured', bound', unbound'⟩ :=
                    shaped premise' (List.mem_cons_of_mem _ member)
                  refine ⟨binders', x', y', ρ', shape', captured', ?_, ?_⟩
                  · rw [DeclaredInstantiation.bindings_lookup_cons]
                    split
                    · rfl
                    · exact bound'
                  · rw [DeclaredInstantiation.bindings_lookup_cons, ite_eq_right_iff.mpr (fun same => absurd
                      (List.mem_filterMap.mpr ⟨premise', member, by subst shape'; rw [same]; rfl⟩) distinct.1)]
                    exact unbound')
                distinct.2
              refine ⟨(x, value, y, candidate) :: steps,
                .cons ⟨⟨binders, ρ, rfl⟩, valueFound, subWitness, ?_, stepped⟩ ?_, ?_⟩
              · simp only [List.cons.sizeOf_spec, ReferenceStep.Witness.premiseStep.sizeOf_spec]
                omega
              · refine forall₂_imp_mem (fun premise' member step related' => ?_) related
                obtain ⟨⟨binders', ρ', shape'⟩, found', witness', small', valid'⟩ := related'
                obtain ⟨_, x', y', ρ'', shape'', -, bound', -⟩ := shaped premise' (List.mem_cons_of_mem _ member)
                have sourceIs : step.1 = x' := by
                  rw [shape''] at shape'
                  simp only [Premise.scopedStep.injEq, ScopedStepPremise.mk.injEq, Pattern.fvar.injEq] at shape'
                  exact shape'.2.2.1.symm
                have differ : y ≠ step.1 := fun same => by
                  rw [sourceIs] at same
                  rw [← same, unbound] at bound'
                  simp at bound'
                refine ⟨⟨binders', ρ', shape'⟩, ?_, witness', ?_, valid'⟩
                · rw [DeclaredInstantiation.bindings_lookup_cons, ite_eq_right differ] at found'
                  exact found'
                · simp only [List.cons.sizeOf_spec]
                  omega
              · rw [finalIs]
                simp

end BinderCompleteness

/-! ## The ambient reading of the scoped matcher

A relational scoped match at an ambient context against a canonical object reads a canonical body at that context
for each input occurrence of the compiled side, and nothing else; the instance of a compiled side at canonical
bodies is canonical. Both are walks of the source compiler. -/

section AmbientReading

open Mettapedia.OSLF.MeTTaIL.Syntax (RulePatternSite)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (lookup assign)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch (Matches Arguments)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (ParameterScope ParameterScopes Operator eraseArguments
  eraseConstructorArguments)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaIndex contextualValue CompiledInputOccurrence
  CompiledOccurrence occurrenceSubstitution)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.InputRecovery (appendAmbientArguments
  occurrenceSubstitution_is_renaming)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (CompiledSchema
  CompiledConstructorArguments CompiledVectorElements InputEvidence InputCompiler SelectedConstructor
  SelectedVectorConstructor InputAssemblyInvariant compileConstructorArguments? compileConstructorArguments?_observes
  compileVectorElements? compileVectorElements?_observes compileSchemaWithFuel? SchemaSignature selectConstructor?
  selectConstructor?_complete selectVectorConstructor?)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject canonicalObject?
  canonicalObjectArguments? canonicalObject?_cast_context canonicalObject?_rename canonicalConstructor?
  canonicalVectorConstructor? SelectedVectorConstructor.selected)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.ObjectRoundtrip
  (parameterBody?_wrapped parameterChildSuffix)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching (selected_constructor_declaration
  selected_vector_constructor_declaration)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (AmbientBodies
  scopedInstantiation scopedArguments emptyAmbientSub input_capture_canonical_iff input_action_canonical_iff)

variable {language : LanguageDef.Source} {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : List TypeExpr}

theorem erase_cast_ctx {first second : List TypeExpr} {sort : TypeExpr} (same : first = second)
    (term : Term (signatureOf language) first sort) : erase (castTermCtx same term) = erase term := by
  cases same
  rfl

/-- An input occurrence whose metavariable an assignment binds to the contextual value of a canonical body at the
ambient context. -/
def ReadsCanonically (final : ScopedRuleMatching.Assignment) (input : InputEvidence language rule spec) : Prop :=
  ∃ body : Term (signatureOf language)
      (((metaArities (language := language) rule spec).get (inputIndex input)).1 ++ ambient)
      ((metaArities (language := language) rule spec).get (inputIndex input)).2,
    CanonicalObject body ∧ lookup final (inputName input) = some (contextualValue body)

theorem ReadsCanonically.extend {mid final : ScopedRuleMatching.Assignment} {input : InputEvidence language rule spec}
    (reads : ReadsCanonically (ambient := ambient) mid input) (extension : GeneralScopedMatch.Extends mid final) :
    ReadsCanonically (ambient := ambient) final input := by
  obtain ⟨body, canonical, found⟩ := reads
  exact ⟨body, canonical, extension _ _ found⟩

/-- What a scoped match reads from `initial` to `final`: a canonical body at each input occurrence, and no name
beyond those of `initial` and of the input occurrences. -/
def ReadsInputs (inputs : List (InputEvidence language rule spec)) (initial final : ScopedRuleMatching.Assignment) :
    Prop :=
  (∀ input ∈ inputs, ReadsCanonically (ambient := ambient) final input) ∧
    ∀ name value, lookup final name = some value →
      lookup initial name = some value ∨ ∃ input ∈ inputs, inputName input = name

theorem ReadsInputs.nil (assignment : ScopedRuleMatching.Assignment) :
    ReadsInputs (ambient := ambient) ([] : List (InputEvidence language rule spec)) assignment assignment :=
  ⟨fun _ member => absurd member List.not_mem_nil, fun _ _ found => Or.inl found⟩

theorem ReadsInputs.append {first second : List (InputEvidence language rule spec)}
    {initial mid final : ScopedRuleMatching.Assignment}
    (head : ReadsInputs (ambient := ambient) first initial mid)
    (tail : ReadsInputs (ambient := ambient) second mid final)
    (extension : GeneralScopedMatch.Extends mid final) :
    ReadsInputs (ambient := ambient) (first ++ second) initial final := by
  refine ⟨fun input member => ?_, fun name value found => ?_⟩
  · rcases List.mem_append.mp member with inFirst | inSecond
    · exact (head.1 input inFirst).extend extension
    · exact tail.1 input inSecond
  · rcases tail.2 name value found with earlier | ⟨input, member, named⟩
    · rcases head.2 name value earlier with initially | ⟨input, member, named⟩
      · exact Or.inl initially
      · exact Or.inr ⟨input, List.mem_append_left _ member, named⟩
    · exact Or.inr ⟨input, List.mem_append_right _ member, named⟩

/-- **The reading of a compiled side**: every relational scoped match at the ambient context against a canonical
object reads the side's input occurrences. -/
def ReadsAt {locals : List TypeExpr} {source : Pattern} {sort : TypeExpr}
    (compiled : CompiledSchema language rule spec locals source sort) (site : RulePatternSite) (path : List Nat) :
    Prop :=
  ∀ (initial final : ScopedRuleMatching.Assignment) (target : Term (signatureOf language) (locals ++ ambient) sort),
    CanonicalObject target →
    Matches rule spec ambient.length site path locals.length initial source (erase target) final →
      ReadsInputs (ambient := ambient) compiled.inputOccurrences initial final

theorem lookup_of_assign {initial final : ScopedRuleMatching.Assignment} {name : String}
    {value : RuleBinding.ContextualValue} (assigned : assign initial name value = some final) (other : String)
    {found : RuleBinding.ContextualValue} (stored : lookup final other = some found) :
    lookup initial other = some found ∨ name = other := by
  unfold assign at assigned
  split at assigned
  · cases Option.some.inj assigned
    by_cases same : name = other
    · exact Or.inr same
    · left
      simpa [lookup, List.find?_cons, same] using stored
  · split at assigned
    · cases Option.some.inj assigned
      exact Or.inl stored
    · cases assigned

private theorem canonical_recast {dependencies : List TypeExpr} {first second : TypeExpr} (same : first = second)
    (body : Term (signatureOf language) (dependencies ++ ambient) second) (canonical : CanonicalObject body) :
    ∃ recast : Term (signatureOf language) (dependencies ++ ambient) first,
      CanonicalObject recast ∧ contextualValue recast = contextualValue body := by
  subst same
  exact ⟨body, canonical, rfl⟩

theorem input_reads {locals : List TypeExpr} {site : RulePatternSite} {path : List Nat} {name : String}
    {sort : TypeExpr} (input : CompiledInputOccurrence language rule spec locals site path name sort) :
    ReadsAt (ambient := ambient) (CompiledSchema.ofInput input) site path := by
  intro initial final target canonical matched
  generalize erased : erase target = pattern at matched
  cases matched with
  | capture captured =>
      subst erased
      obtain ⟨body, bodyCanonical, _, assigned⟩ :=
        (input_capture_canonical_iff input initial final target canonical).mp captured
      obtain ⟨recast, recastCanonical, sameValue⟩ :=
        canonical_recast input.compiled.result_sort body bodyCanonical
      refine ⟨fun queried member => ?_, fun other value found => ?_⟩
      · obtain rfl := List.mem_singleton.mp member
        exact ⟨recast, recastCanonical,
          (GeneralScopedMatch.assign_lookup assigned).trans (congrArg some sameValue.symm)⟩
      · rcases lookup_of_assign assigned other found with initially | named
        · exact Or.inl initially
        · exact Or.inr ⟨⟨site, locals, path, name, sort, input⟩, List.mem_singleton_self _, named⟩

theorem lambda_reads {locals : List TypeExpr} {source : Pattern} {domain codomain : TypeExpr}
    {site : RulePatternSite} {path : List Nat}
    (body : CompiledSchema language rule spec (domain :: locals) source codomain)
    (reads : ReadsAt (ambient := ambient) body site (path ++ [0])) :
    ReadsAt (ambient := ambient) (CompiledSchema.lambda body) site path := by
  intro initial final target canonical matched
  match target with
  | .var position =>
      simp only [erase] at matched
      cases matched
  | .op operator arguments =>
      cases operator with
      | lambda domain codomain =>
          match arguments with
          | .cons targetBody .nil =>
              have bodyCanonical : CanonicalObject targetBody := by
                simpa only [CanonicalObject, canonicalObject?, canonicalObjectArguments?, Bool.and_true]
                  using canonical
              simp only [erase] at matched
              cases matched with
              | binder inner => exact reads initial final targetBody bodyCanonical inner
      | multiLambda domain codomain count =>
          match arguments with
          | .cons _ .nil =>
              simp only [erase] at matched
              cases matched
      | subst domain codomain =>
          simp only [CanonicalObject, canonicalObject?, Bool.false_eq_true] at canonical

theorem multiLambda_reads {locals : List TypeExpr} {source : Pattern} {domain codomain : TypeExpr}
    {site : RulePatternSite} {path : List Nat} (count : Nat)
    (body : CompiledSchema language rule spec (List.replicate count domain ++ locals) source codomain)
    (reads : ReadsAt (ambient := ambient) body site (path ++ [0])) :
    ReadsAt (ambient := ambient) (CompiledSchema.multiLambda count body) site path := by
  intro initial final target canonical matched
  match target with
  | .var position =>
      simp only [erase] at matched
      cases matched
  | .op operator arguments =>
      cases operator with
      | lambda domain codomain =>
          match arguments with
          | .cons _ .nil =>
              simp only [erase] at matched
              cases matched
      | multiLambda domain codomain actualCount =>
          match arguments with
          | .cons targetBody .nil =>
              have bodyCanonical : CanonicalObject targetBody := by
                simpa only [CanonicalObject, canonicalObject?, canonicalObjectArguments?, Bool.and_true]
                  using canonical
              simp only [erase] at matched
              cases matched with
              | binders inner =>
                  have depth : (List.replicate count domain ++ locals).length = locals.length + count := by
                    simp only [List.length_append, List.length_replicate, Nat.add_comm]
                  exact reads initial final
                    (castTermCtx (List.append_assoc (List.replicate count domain) locals ambient).symm targetBody)
                    (by unfold CanonicalObject; rw [canonicalObject?_cast_context]; exact bodyCanonical)
                    (by rw [depth, erase_cast_ctx]; exact inner)
      | subst domain codomain =>
          simp only [CanonicalObject, canonicalObject?, Bool.false_eq_true] at canonical

/-- A scope and the target's scope of one parameter agree under a relational match of their wrappers, which then
matches the bodies at the scope's child address and binders. -/
theorem scope_unwrap {parameter : TermParam} {binders targetBinders : List TypeExpr} {sort targetSort : TypeExpr}
    (scope : ParameterScope parameter binders sort) (targetScope : ParameterScope parameter targetBinders targetSort)
    {amb : Nat} {site : RulePatternSite} {path : List Nat} {depth : Nat}
    {initial final : ScopedRuleMatching.Assignment} {body target : Pattern}
    (matched : Matches rule spec amb site path depth initial (scope.wrap body) (targetScope.wrap target) final) :
    ∃ _ : binders = targetBinders, ∃ _ : sort = targetSort, HEq scope targetScope ∧
      Matches rule spec amb site (path ++ parameterChildSuffix scope) (depth + binders.length)
        initial body target final := by
  cases scope with
  | simple name type =>
      cases targetScope
      exact ⟨rfl, rfl, HEq.rfl, by simpa [ParameterScope.wrap, parameterChildSuffix] using matched⟩
  | abstraction binder name domain codomain =>
      cases targetScope
      simp only [ParameterScope.wrap] at matched
      cases matched with
      | binder inner => exact ⟨rfl, rfl, HEq.rfl, by simpa [parameterChildSuffix] using inner⟩
  | abstractionBase binder name sort =>
      cases targetScope
      simp only [ParameterScope.wrap] at matched
      cases matched with
      | binder inner => exact ⟨rfl, rfl, HEq.rfl, by simpa [parameterChildSuffix] using inner⟩
  | multiAbstraction binders name domain codomain count =>
      cases targetScope
      simp only [ParameterScope.wrap] at matched
      cases matched with
      | binders inner => exact ⟨rfl, rfl, HEq.rfl, by simpa [parameterChildSuffix] using inner⟩
  | multiAbstractionBase binders name sort count =>
      cases targetScope
      simp only [ParameterScope.wrap] at matched
      cases matched with
      | binders inner => exact ⟨rfl, rfl, HEq.rfl, by simpa [parameterChildSuffix] using inner⟩

/-- The reading of compiled constructor arguments, against any scopes of the same parameters. -/
def ArgumentsReadAt {locals : List TypeExpr} {parameters : List TermParam} {sources : List Pattern}
    (arguments : CompiledConstructorArguments language rule spec locals parameters sources)
    (site : RulePatternSite) (path : List Nat) (offset : Nat) : Prop :=
  ∀ (initial final : ScopedRuleMatching.Assignment) {arity : List (List TypeExpr × TypeExpr)}
    (scopes : ParameterScopes parameters arity) (targets : Args (signatureOf language) arity (locals ++ ambient)),
    canonicalObjectArguments? targets = true →
    Arguments rule spec ambient.length site path locals.length initial offset sources
      (eraseConstructorArguments scopes targets) final →
    ReadsInputs (ambient := ambient) arguments.inputOccurrences initial final

theorem compile_arguments_read (compile : InputCompiler language rule spec) (site : RulePatternSite)
    (children : ∀ locals path source sort compiled, compile locals path source sort = some compiled →
      ReadsAt (ambient := ambient) compiled site path)
    (locals : List TypeExpr) (path : List Nat) :
    ∀ sources offset parameters (arguments : CompiledConstructorArguments language rule spec locals parameters sources),
      compileConstructorArguments? compile locals path offset parameters sources = some arguments →
        ArgumentsReadAt (ambient := ambient) arguments site path offset := by
  refine compileConstructorArguments?_observes compile locals path
    (fun offset _ _ arguments => ArgumentsReadAt (ambient := ambient) arguments site path offset) ?_ ?_
  · intro offset initial final arity scopes targets _ matched
    cases scopes
    match targets with
    | .nil =>
        simp only [eraseConstructorArguments] at matched
        cases matched
        exact ReadsInputs.nil initial
  · intro offset parameter parameters source sources body head tail bodyFound headFound tailRead
      initial final arity scopes targets canonical matched
    have headReads := children _ _ _ _ head headFound
    rcases body with ⟨binders, sort, scope, body, suffix, readback⟩
    cases readback
    rw [parameterBody?_wrapped] at bodyFound
    cases Option.some.inj bodyFound
    cases scopes with
    | cons targetScope targetScopes =>
        match targets with
        | .cons target targetTail =>
            have supported : CanonicalObject target ∧ canonicalObjectArguments? targetTail = true := by
              simpa only [CanonicalObject, canonicalObjectArguments?, Bool.and_eq_true] using canonical
            simp only [eraseConstructorArguments] at matched
            cases matched with
            | cons headMatched tailMatched =>
                obtain ⟨rfl, rfl, sameScope, inner⟩ := scope_unwrap scope targetScope headMatched
                obtain rfl := eq_of_heq sameScope
                have depth : (binders ++ locals).length = locals.length + binders.length := by
                  simp only [List.length_append, Nat.add_comm]
                have headRead := headReads _ _
                  (castTermCtx (List.append_assoc binders locals ambient).symm target)
                  (by unfold CanonicalObject; rw [canonicalObject?_cast_context]; exact supported.1)
                  (by rw [depth, erase_cast_ctx]; exact inner)
                exact headRead.append (tailRead _ _ targetScopes targetTail supported.2 tailMatched)
                  (GeneralScopedMatch.Arguments.extends tailMatched)

theorem constructor_operator_reads {locals : List TypeExpr} {label : String} {sources : List Pattern}
    {site : RulePatternSite} {path : List Nat} (selected : SelectedConstructor language label)
    {arguments : CompiledConstructorArguments language rule spec locals
      (language.terms.get selected.index).params sources}
    (argumentsRead : ArgumentsReadAt (ambient := ambient) arguments site path 0)
    {result : TypeExpr} (operator : Operator language result)
    (targets : Args (signatureOf language) ((signatureOf language).arity operator) (locals ++ ambient))
    (canonical : CanonicalObject (Term.op operator targets)) {initial final : ScopedRuleMatching.Assignment}
    (matched : Matches rule spec ambient.length site path locals.length initial (.apply label sources)
      (erase (Term.op operator targets)) final) :
    ReadsInputs (ambient := ambient) arguments.inputOccurrences initial final := by
  cases operator with
  | constructor declaration member targetOrdinary targetScopes =>
      have supported : canonicalConstructor? language declaration = true ∧
          canonicalObjectArguments? targets = true := by
        simpa only [CanonicalObject, canonicalObject?, Bool.and_eq_true] using canonical
      simp only [erase] at matched
      generalize named : declaration.label = targetLabel at matched
      cases matched with
      | constructor argumentsMatched =>
          have sameDeclaration := selected_constructor_declaration selected declaration supported.1 named
          subst sameDeclaration
          exact argumentsRead initial final targetScopes targets supported.2 argumentsMatched
  | collectionConstructor declaration member parameterName kind elementSort shape count =>
      simp only [erase] at matched
      cases matched
  | lambda domain codomain =>
      match targets with
      | .cons _ .nil =>
          simp only [erase] at matched
          cases matched
  | multiLambda domain codomain count =>
      match targets with
      | .cons _ .nil =>
          simp only [erase] at matched
          cases matched
  | subst domain codomain =>
      simp only [CanonicalObject, canonicalObject?, Bool.false_eq_true] at canonical
  | collection kind elementSort count =>
      simp only [erase] at matched
      cases matched

theorem constructor_reads {locals : List TypeExpr} {label : String} {sources : List Pattern}
    {site : RulePatternSite} (path : List Nat) (selected : SelectedConstructor language label)
    (ordinary : ¬ Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection (language.terms.get selected.index))
    (arguments : CompiledConstructorArguments language rule spec locals
      (language.terms.get selected.index).params sources)
    (argumentsRead : ArgumentsReadAt (ambient := ambient) arguments site path 0) :
    ReadsAt (ambient := ambient) (CompiledSchema.constructor path selected ordinary arguments) site path := by
  intro initial final target canonical matched
  match target with
  | .var position =>
      simp only [erase] at matched
      cases matched
  | .op operator targets =>
      exact constructor_operator_reads selected argumentsRead operator targets canonical matched

/-- The reading of compiled vector elements, against any number of targets. -/
def ElementsReadAt {locals : List TypeExpr} {sources : List Pattern} {elementSort : TypeExpr}
    (elements : CompiledVectorElements language rule spec locals sources elementSort)
    (site : RulePatternSite) (path : List Nat) (offset : Nat) : Prop :=
  ∀ (initial final : ScopedRuleMatching.Assignment) (count : Nat)
    (targets : Args (signatureOf language) (List.replicate count ([], elementSort)) (locals ++ ambient)),
    canonicalObjectArguments? targets = true →
    Arguments rule spec ambient.length site path locals.length initial offset sources (eraseArguments targets) final →
    ReadsInputs (ambient := ambient) elements.inputOccurrences initial final

theorem compile_elements_read (compile : InputCompiler language rule spec) (site : RulePatternSite)
    (children : ∀ locals path source sort compiled, compile locals path source sort = some compiled →
      ReadsAt (ambient := ambient) compiled site path)
    (locals : List TypeExpr) (path : List Nat) (elementSort : TypeExpr) :
    ∀ sources offset (elements : CompiledVectorElements language rule spec locals sources elementSort),
      compileVectorElements? compile locals path offset elementSort sources = some elements →
        ElementsReadAt (ambient := ambient) elements site path offset := by
  refine compileVectorElements?_observes compile locals path elementSort
    (fun offset _ elements => ElementsReadAt (ambient := ambient) elements site path offset) ?_ ?_
  · intro offset initial final count targets _ matched
    generalize eraseArguments targets = patterns at matched
    cases matched
    exact ReadsInputs.nil initial
  · intro offset source sources head tail headFound tailRead initial final count targets canonical matched
    cases count with
    | zero =>
        match targets with
        | .nil =>
            simp only [eraseArguments] at matched
            cases matched
    | succ count =>
        match targets with
        | .cons target targetTail =>
            have supported : CanonicalObject target ∧ canonicalObjectArguments? targetTail = true := by
              simpa only [CanonicalObject, canonicalObjectArguments?, Bool.and_eq_true] using canonical
            simp only [eraseArguments] at matched
            cases matched with
            | cons headMatched tailMatched =>
                exact (children _ _ _ _ head headFound _ _ target supported.1 headMatched).append
                  (tailRead _ _ count targetTail supported.2 tailMatched)
                  (GeneralScopedMatch.Arguments.extends tailMatched)

theorem vector_reads {locals : List TypeExpr} {sources : List Pattern} {elementSort : TypeExpr}
    {site : RulePatternSite} {path : List Nat}
    (elements : CompiledVectorElements language rule spec locals sources elementSort)
    (elementsRead : ElementsReadAt (ambient := ambient) elements site path 0) :
    ReadsAt (ambient := ambient) (CompiledSchema.vector elements) site path := by
  intro initial final target canonical matched
  match target with
  | .var position =>
      simp only [erase] at matched
      cases matched
  | .op operator targets =>
      cases operator with
      | collection kind elementType count =>
          have supported : canonicalObjectArguments? targets = true := by
            simpa [CanonicalObject, canonicalObject?] using canonical
          simp only [erase] at matched
          cases matched with
          | bag notVector _ => exact absurd rfl notVector
          | vector argumentsMatched => exact elementsRead initial final count targets supported argumentsMatched
      | subst domain codomain =>
          simp only [CanonicalObject, canonicalObject?, Bool.false_eq_true] at canonical

theorem vectorConstructor_operator_reads {locals : List TypeExpr} {sources : List Pattern} {category : String}
    {site : RulePatternSite} {path : List Nat} (selected : SelectedVectorConstructor language category)
    {elements : CompiledVectorElements language rule spec locals sources selected.elementSort}
    (elementsRead : ElementsReadAt (ambient := ambient) elements site path 0)
    {result : TypeExpr} (operator : Operator language result)
    (targets : Args (signatureOf language) ((signatureOf language).arity operator) (locals ++ ambient))
    (sorted : result = .base category) (canonical : CanonicalObject (Term.op operator targets))
    {initial final : ScopedRuleMatching.Assignment}
    (matched : Matches rule spec ambient.length site path locals.length initial (.collection .vec sources none)
      (erase (Term.op operator targets)) final) :
    ReadsInputs (ambient := ambient) elements.inputOccurrences initial final := by
  cases operator with
  | constructor declaration member ordinary scopes =>
      simp only [erase] at matched
      cases matched
  | collectionConstructor declaration member parameterName kind elementSort shape count =>
      have supported : ((kind = .vec) ∧
          canonicalVectorConstructor? language declaration parameterName elementSort = true) ∧
          canonicalObjectArguments? targets = true := by
        simpa only [CanonicalObject, canonicalObject?, Bool.and_eq_true, decide_eq_true_eq] using canonical
      rcases supported with ⟨⟨rfl, constructorCanonical⟩, argumentsCanonical⟩
      obtain ⟨_, _, sameSort⟩ := selected_vector_constructor_declaration selected declaration parameterName
        elementSort constructorCanonical (TypeExpr.base.inj sorted)
      subst sameSort
      simp only [erase] at matched
      cases matched with
      | bag notVector _ => exact absurd rfl notVector
      | vector argumentsMatched =>
          exact elementsRead initial final count targets argumentsCanonical argumentsMatched
  | lambda domain codomain => cases sorted
  | multiLambda domain codomain count => cases sorted
  | subst domain codomain =>
      simp only [CanonicalObject, canonicalObject?, Bool.false_eq_true] at canonical
  | collection kind elementSort count => cases sorted

theorem castSort_reads {locals : List TypeExpr} {source : Pattern} {first second : TypeExpr}
    {site : RulePatternSite} {path : List Nat} (compiled : CompiledSchema language rule spec locals source first)
    (same : first = second) (reads : ReadsAt (ambient := ambient) compiled site path) :
    ReadsAt (ambient := ambient) (compiled.castSort same) site path := by
  subst same
  exact reads

theorem vectorConstructor_reads {locals : List TypeExpr} {sources : List Pattern} {category : String}
    {site : RulePatternSite} (path : List Nat) (selected : SelectedVectorConstructor language category)
    (elements : CompiledVectorElements language rule spec locals sources selected.elementSort)
    (elementsRead : ElementsReadAt (ambient := ambient) elements site path 0) :
    ReadsAt (ambient := ambient) (CompiledSchema.vectorConstructor path selected elements) site path := by
  unfold CompiledSchema.vectorConstructor
  apply castSort_reads
  intro initial final target canonical matched
  match target with
  | .var position =>
      simp only [erase] at matched
      cases matched
  | .op operator targets =>
      exact vectorConstructor_operator_reads selected elementsRead operator targets
        (congrArg TypeExpr.base selected.categorized) canonical matched

/-- **The source compiler reads at every ambient context**: a relational scoped match of a compiled side against a
canonical object reads a canonical body at each of its input occurrences, and nothing else. -/
theorem compileSchemaWithFuel?_reads (site : RulePatternSite) (fuel : Nat) :
    ∀ locals path source sort (compiled : CompiledSchema language rule spec locals source sort),
      compileSchemaWithFuel? language rule spec site fuel locals path source sort = some compiled →
        ReadsAt (ambient := ambient) compiled site path := by
  refine InputAssemblyInvariant.walk
    (observe := fun _ path _ _ compiled => ReadsAt (ambient := ambient) compiled site path) ?_ fuel
  refine {
    bound := ?_
    free := fun _ _ _ _ input => input_reads input
    constructor := fun compile children locals path _ sources selected ordinary arguments found =>
      constructor_reads path selected ordinary arguments
        (compile_arguments_read compile site children locals path sources 0 _ arguments found)
    abstraction := fun _ _ _ _ _ body reads => lambda_reads body reads
    multiAbstraction := fun _ _ _ _ _ count body reads => multiLambda_reads count body reads
    vector := fun compile children locals path sources elementSort elements found =>
      vector_reads elements
        (compile_elements_read compile site children locals path elementSort sources 0 elements found)
    namedVector := fun compile children locals path sources _ selected elements found =>
      vectorConstructor_reads path selected elements
        (compile_elements_read compile site children locals path selected.elementSort sources 0 elements found) }
  intro locals path index sort position found initial final target _ matched
  generalize erase target = pattern at matched
  cases matched
  exact ReadsInputs.nil initial

private theorem injPrefix_shared {S : Signature} {M : List (MetaArity S)} :
    ∀ (bound : Ctx S) {Γ : Ctx S} {sort : S.Srt} (position : Var bound sort),
      injPrefix (S := withMetas S M) (Γ := Γ) bound position = injPrefix (S := S) (Γ := Γ) bound position
  | _, _, _, .zero => rfl
  | _ :: rest, _, _, .succ position => congrArg Var.succ (injPrefix_shared rest position)

private theorem cast_ctx_inverse {S : Signature} {first second : Ctx S} (same : first = second) {sort : S.Srt}
    (term : Term S first sort) : castTermCtx same.symm (castTermCtx same term) = term := by
  cases same
  rfl

/-- Instantiating under binders pushed onto the local context is instantiating at the longer local context. -/
private theorem canonical_scoped_append {binders locals : List TypeExpr} {sort : TypeExpr}
    (bodies : AmbientBodies language rule spec ambient)
    (term : Term (SchemaSignature language rule spec) ((binders ++ locals) ++ []) sort) :
    canonicalObject? (ContextualAssignment.instantiate bodies
      (ContextualAssignment.weakenSub binders
        (ContextualAssignment.weakenSub (S := signatureOf language) locals
          (fun _ (position : Var ambient _) => Term.var position)))
      (liftSub (liftSub (emptyAmbientSub ambient) locals) binders)
      (castTermCtx (T := SchemaSignature language rule spec)
        (List.append_assoc binders locals []) term)) =
    canonicalObject? (scopedInstantiation bodies term) := by
  have action := ContextualAssignment.instantiate_append bodies
    (fun _ (position : Var ambient _) => Term.var position) (emptyAmbientSub ambient) binders locals
    (castTermCtx (T := SchemaSignature language rule spec) (List.append_assoc binders locals []) term)
  simp only [cast_ctx_inverse] at action
  simpa only [canonicalObject?_cast_context] using (congrArg (fun result => canonicalObject? result) action).symm

private theorem instantiate_cast_heq {Ξ Δ : List TypeExpr} {first second : TypeExpr} (same : first = second)
    (bodies : AmbientBodies language rule spec ambient) (σ : Sub (signatureOf language) ambient Δ)
    (ρ : Sub (signatureOf language) Ξ Δ)
    (term : Term (withMetas (signatureOf language) (metaArities (language := language) rule spec)) Ξ first) :
    HEq (ContextualAssignment.instantiate bodies σ ρ (same ▸ term))
      (ContextualAssignment.instantiate bodies σ ρ term) := by
  subst same
  rfl

/-- **The instance of a compiled side is canonical** at bodies canonical at its input occurrences. -/
def CanonicalInstanceAt {locals : List TypeExpr} {source : Pattern} {sort : TypeExpr}
    (compiled : CompiledSchema language rule spec locals source sort) : Prop :=
  ∀ bodies : AmbientBodies language rule spec ambient,
    (∀ input ∈ compiled.inputOccurrences, CanonicalObject (bodies (inputIndex input))) →
      CanonicalObject (scopedInstantiation bodies compiled.term)

theorem input_instance_canonical {locals : List TypeExpr} {site : RulePatternSite} {path : List Nat} {name : String}
    {sort : TypeExpr} (input : CompiledInputOccurrence language rule spec locals site path name sort) :
    CanonicalInstanceAt (ambient := ambient) (CompiledSchema.ofInput input) := by
  intro bodies canonicalBodies
  have bodyCanonical : CanonicalObject (bodies (metaIndex rule spec input.compiled.index)) :=
    canonicalBodies ⟨site, locals, path, name, sort, input⟩ (List.mem_singleton_self _)
  obtain ⟨selected, _⟩ := input.recognizes_arguments
  have renamed : CanonicalObject (bind (occurrenceSubstitution
      (appendAmbientArguments input.compiled.arguments ambient))
      (bodies (metaIndex rule spec input.compiled.index))) := by
    unfold CanonicalObject
    rw [occurrenceSubstitution_is_renaming input.compiled.arguments selected, bind_var_eq_rename,
      canonicalObject?_rename]
    exact bodyCanonical
  refine canonical_of_heq rfl input.compiled.result_sort.symm ?_ renamed
  simp only [scopedInstantiation, CompiledSchema.ofInput, ContextualAssignment.instantiate_rename,
    CompiledOccurrence.term]
  refine (instantiate_cast_heq _ _ _ _ _).trans (heq_of_eq ?_)
  simp only [CompiledOccurrence.schemaTerm, ContextualAssignment.instantiate,
    ContextualAssignment.instantiateArgs_embedArgs]
  have valuation :
      (fun result position => liftSub (emptyAmbientSub (language := language) ambient) locals result
        (injPrefix (S := SchemaSignature language rule spec) (Γ := []) locals position)) =
      (fun result (position : Var locals result) => Term.var
        (injPrefix (S := signatureOf language) (Γ := ambient) locals position)) := by
    funext result position
    have shared : injPrefix (S := SchemaSignature language rule spec) (Γ := []) locals position =
        injPrefix (S := signatureOf language) (Γ := []) locals position :=
      injPrefix_shared (S := signatureOf language) (M := metaArities rule spec) locals position
    rw [shared]
    exact liftSub_injPrefix (emptyAmbientSub ambient) locals position
  rw [valuation, bindArgs_var_eq_renameArgs]
  rfl

theorem lambda_instance_canonical {locals : List TypeExpr} {source : Pattern} {domain codomain : TypeExpr}
    (body : CompiledSchema language rule spec (domain :: locals) source codomain)
    (canonical : CanonicalInstanceAt (ambient := ambient) body) :
    CanonicalInstanceAt (ambient := ambient) (CompiledSchema.lambda body) := by
  intro bodies canonicalBodies
  have child := canonical bodies canonicalBodies
  unfold CanonicalObject at child ⊢
  simp only [CompiledSchema.lambda, scopedInstantiation, ContextualAssignment.instantiate,
    ContextualAssignment.instantiateArgs, canonicalObject?, canonicalObjectArguments?, Bool.and_true]
  exact (canonical_scoped_append (binders := [domain]) (locals := locals) bodies body.term).trans child

theorem multiLambda_instance_canonical {locals : List TypeExpr} {source : Pattern} {domain codomain : TypeExpr}
    (count : Nat) (body : CompiledSchema language rule spec (List.replicate count domain ++ locals) source codomain)
    (canonical : CanonicalInstanceAt (ambient := ambient) body) :
    CanonicalInstanceAt (ambient := ambient) (CompiledSchema.multiLambda count body) := by
  intro bodies canonicalBodies
  have child := canonical bodies canonicalBodies
  unfold CanonicalObject at child ⊢
  simp only [CompiledSchema.multiLambda, scopedInstantiation, ContextualAssignment.instantiate,
    ContextualAssignment.instantiateArgs, canonicalObject?, canonicalObjectArguments?, Bool.and_true]
  exact (canonical_scoped_append bodies body.term).trans child

/-- Compiled constructor arguments instantiate to canonical arguments. -/
def ArgumentsCanonicalAt {locals : List TypeExpr} {parameters : List TermParam} {sources : List Pattern}
    (arguments : CompiledConstructorArguments language rule spec locals parameters sources) : Prop :=
  ∀ bodies : AmbientBodies language rule spec ambient,
    (∀ input ∈ arguments.inputOccurrences, CanonicalObject (bodies (inputIndex input))) →
      canonicalObjectArguments? (scopedArguments bodies arguments.arguments) = true

theorem compile_arguments_canonical (compile : InputCompiler language rule spec)
    (children : ∀ locals path source sort compiled, compile locals path source sort = some compiled →
      CanonicalInstanceAt (ambient := ambient) compiled)
    (locals : List TypeExpr) (path : List Nat) :
    ∀ sources offset parameters (arguments : CompiledConstructorArguments language rule spec locals parameters sources),
      compileConstructorArguments? compile locals path offset parameters sources = some arguments →
        ArgumentsCanonicalAt (ambient := ambient) arguments := by
  refine compileConstructorArguments?_observes compile locals path
    (fun _ _ _ arguments => ArgumentsCanonicalAt (ambient := ambient) arguments) ?_ ?_
  · intro offset bodies _
    simp only [scopedArguments, ContextualAssignment.instantiateArgs, canonicalObjectArguments?]
  · intro offset parameter parameters source sources body head tail bodyFound headFound tailCanonical
      bodies canonicalBodies
    have headCanonical := children _ _ _ _ head headFound bodies
      (fun input member => canonicalBodies input (List.mem_append_left _ member))
    have tailArguments := tailCanonical bodies
      (fun input member => canonicalBodies input (List.mem_append_right _ member))
    unfold CanonicalObject at headCanonical
    simp only [scopedArguments, ContextualAssignment.instantiateArgs, canonicalObjectArguments?,
      Bool.and_eq_true] at tailArguments ⊢
    exact ⟨(canonical_scoped_append bodies head.term).trans headCanonical, tailArguments⟩

theorem constructor_instance_canonical {locals : List TypeExpr} {label : String} {sources : List Pattern}
    (path : List Nat) (selected : SelectedConstructor language label)
    (ordinary : ¬ Mettapedia.GSLT.LanguageDef.WellSorted.UsesBareCollection (language.terms.get selected.index))
    (arguments : CompiledConstructorArguments language rule spec locals
      (language.terms.get selected.index).params sources)
    (argumentsCanonical : ArgumentsCanonicalAt (ambient := ambient) arguments) :
    CanonicalInstanceAt (ambient := ambient) (CompiledSchema.constructor path selected ordinary arguments) := by
  intro bodies canonicalBodies
  have declared : canonicalConstructor? language (language.terms.get selected.index) = true := by
    have key : ∀ (other : String), (language.terms.get selected.index).label = other →
        ∀ chosen : SelectedConstructor language other, selectConstructor? language other = some chosen →
          language.terms.get chosen.index = language.terms.get selected.index →
            canonicalConstructor? language (language.terms.get selected.index) = true := by
      intro other named chosen found same
      subst named
      unfold canonicalConstructor?
      rw [found]
      exact decide_eq_true same
    exact key label selected.named selected (selectConstructor?_complete selected) rfl
  have rest := argumentsCanonical bodies canonicalBodies
  unfold CanonicalObject
  simp only [CompiledSchema.constructor, scopedInstantiation, scopedArguments, ContextualAssignment.instantiate,
    canonicalObject?, Bool.and_eq_true] at rest ⊢
  exact ⟨declared, rest⟩

/-- Compiled vector elements instantiate to canonical arguments. -/
def ElementsCanonicalAt {locals : List TypeExpr} {sources : List Pattern} {elementSort : TypeExpr}
    (elements : CompiledVectorElements language rule spec locals sources elementSort) : Prop :=
  ∀ bodies : AmbientBodies language rule spec ambient,
    (∀ input ∈ elements.inputOccurrences, CanonicalObject (bodies (inputIndex input))) →
      canonicalObjectArguments? (scopedArguments bodies elements.arguments) = true

theorem compile_elements_canonical (compile : InputCompiler language rule spec)
    (children : ∀ locals path source sort compiled, compile locals path source sort = some compiled →
      CanonicalInstanceAt (ambient := ambient) compiled)
    (locals : List TypeExpr) (path : List Nat) (elementSort : TypeExpr) :
    ∀ sources offset (elements : CompiledVectorElements language rule spec locals sources elementSort),
      compileVectorElements? compile locals path offset elementSort sources = some elements →
        ElementsCanonicalAt (ambient := ambient) elements := by
  refine compileVectorElements?_observes compile locals path elementSort
    (fun _ _ elements => ElementsCanonicalAt (ambient := ambient) elements) ?_ ?_
  · intro offset bodies _
    simp only [scopedArguments, ContextualAssignment.instantiateArgs, canonicalObjectArguments?]
  · intro offset source sources head tail headFound tailCanonical bodies canonicalBodies
    have headCanonical := children _ _ _ _ head headFound bodies
      (fun input member => canonicalBodies input (List.mem_append_left _ member))
    have tailArguments := tailCanonical bodies
      (fun input member => canonicalBodies input (List.mem_append_right _ member))
    unfold CanonicalObject at headCanonical
    simp only [scopedArguments, ContextualAssignment.instantiateArgs, canonicalObjectArguments?,
      Bool.and_eq_true] at tailArguments ⊢
    exact ⟨(canonical_scoped_append (binders := []) (locals := locals) bodies head.term).trans headCanonical,
      tailArguments⟩

theorem vector_instance_canonical {locals : List TypeExpr} {sources : List Pattern} {elementSort : TypeExpr}
    (elements : CompiledVectorElements language rule spec locals sources elementSort)
    (elementsCanonical : ElementsCanonicalAt (ambient := ambient) elements) :
    CanonicalInstanceAt (ambient := ambient) (CompiledSchema.vector elements) := by
  intro bodies canonicalBodies
  have rest := elementsCanonical bodies canonicalBodies
  unfold CanonicalObject
  simp only [scopedArguments] at rest
  simp only [CompiledSchema.vector, scopedInstantiation, ContextualAssignment.instantiate, canonicalObject?,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨trivial, rest⟩

theorem castSort_instance_canonical {locals : List TypeExpr} {source : Pattern} {first second : TypeExpr}
    (compiled : CompiledSchema language rule spec locals source first) (same : first = second)
    (canonical : CanonicalInstanceAt (ambient := ambient) compiled) :
    CanonicalInstanceAt (ambient := ambient) (compiled.castSort same) := by
  subst same
  exact canonical

theorem vectorConstructor_instance_canonical {locals : List TypeExpr} {sources : List Pattern} {category : String}
    (path : List Nat) (selected : SelectedVectorConstructor language category)
    (elements : CompiledVectorElements language rule spec locals sources selected.elementSort)
    (elementsCanonical : ElementsCanonicalAt (ambient := ambient) elements) :
    CanonicalInstanceAt (ambient := ambient) (CompiledSchema.vectorConstructor path selected elements) := by
  unfold CompiledSchema.vectorConstructor
  apply castSort_instance_canonical
  intro bodies canonicalBodies
  have declared : canonicalVectorConstructor? language (language.terms.get selected.index) selected.parameterName
      selected.elementSort = true := by
    have key : ∀ (other : String), (language.terms.get selected.index).category = other →
        ∀ chosen : SelectedVectorConstructor language other, selectVectorConstructor? language other = some chosen →
          language.terms.get chosen.index = language.terms.get selected.index →
          chosen.parameterName = selected.parameterName → chosen.elementSort = selected.elementSort →
            canonicalVectorConstructor? language (language.terms.get selected.index) selected.parameterName
              selected.elementSort = true := by
      intro other categorized chosen found same sameName sameSort
      subst categorized
      unfold canonicalVectorConstructor?
      rw [found]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨same, sameName⟩, sameSort⟩
    exact key category selected.categorized selected (SelectedVectorConstructor.selected selected) rfl rfl rfl
  have rest := elementsCanonical bodies canonicalBodies
  unfold CanonicalObject
  simp only [scopedArguments] at rest
  simp only [scopedInstantiation, ContextualAssignment.instantiate, canonicalObject?, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨trivial, declared⟩, rest⟩

/-- **The source compiler instantiates canonically at every ambient context.** -/
theorem compileSchemaWithFuel?_instance_canonical (site : RulePatternSite) (fuel : Nat) :
    ∀ locals path source sort (compiled : CompiledSchema language rule spec locals source sort),
      compileSchemaWithFuel? language rule spec site fuel locals path source sort = some compiled →
        CanonicalInstanceAt (ambient := ambient) compiled := by
  refine InputAssemblyInvariant.walk
    (observe := fun _ _ _ _ compiled => CanonicalInstanceAt (ambient := ambient) compiled) ?_ fuel
  refine {
    bound := ?_
    free := fun _ _ _ _ input => input_instance_canonical input
    constructor := fun compile children locals path _ sources selected ordinary arguments found =>
      constructor_instance_canonical path selected ordinary arguments
        (compile_arguments_canonical compile children locals path sources 0 _ arguments found)
    abstraction := fun _ _ _ _ _ body canonical => lambda_instance_canonical body canonical
    multiAbstraction := fun _ _ _ _ _ count body canonical => multiLambda_instance_canonical count body canonical
    vector := fun compile children locals path sources elementSort elements found =>
      vector_instance_canonical elements
        (compile_elements_canonical compile children locals path elementSort sources 0 elements found)
    namedVector := fun compile children locals path sources _ selected elements found =>
      vectorConstructor_instance_canonical path selected elements
        (compile_elements_canonical compile children locals path selected.elementSort sources 0 elements found) }
  intro locals path index sort position found bodies _
  show canonicalObject? (liftSub (emptyAmbientSub (language := language) ambient) locals sort
    (injPrefix (S := SchemaSignature language rule spec) (Γ := []) locals position)) = true
  have shared : injPrefix (S := SchemaSignature language rule spec) (Γ := []) locals position =
      injPrefix (S := signatureOf language) (Γ := []) locals position :=
    injPrefix_shared (S := signatureOf language) (M := metaArities rule spec) locals position
  rw [shared, liftSub_injPrefix]
  simp only [canonicalObject?]

end AmbientReading

/-! ## Completeness and adequacy at every ambient context, from the ambient reading of the matcher -/

section BinderAdequacy

open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaIndex contextualValue metaArities_get
  metaArities_length)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch (Matches matchAt_sound)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (metaName
  elaborateAuthoredSchema?_compilation)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching (metaName_injective)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex
  input_named_index)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (AmbientBodies
  ContextualCapturesInputs)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientMatching (authored_left_match_canonical_iff)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)

variable {language : LanguageDef.Source} {ty : TypeExpr}

/-- **The scoped matcher reads at every ambient context**: a scoped match of a canonical object of any ambient
context reads canonical bodies at that context, which the match captures and every extension of which instantiates
the left side to the object. The match binds a canonical body at each input occurrence of the compiled left side
and nothing else (`compileSchemaWithFuel?_reads`); bodies extending those read instantiate the compiled left side to
a canonical object (`compileSchemaWithFuel?_instance_canonical`), which is then the object itself. Its closed
counterpart is `left_of_raw`. -/
theorem reading_at {n : Fin language.rewrites.length} {source : Authored language n ty}
    (read : Authored.read language n ty = some source) {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty}
    (canonical : CanonicalObject s) {raw : ScopedRuleMatching.Assignment}
    (matched : raw ∈ matchRuleAt (language.rewrites.get n) source.left.spec Γ.length (erase s)) :
    ∃ known : ∀ i, Option (Term (signatureOf language)
        (((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).1 ++ Γ)
        ((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).2),
      (∀ i, ScopedRuleMatching.lookup raw (metaName (language.rewrites.get n) source.left.spec i) =
        (known i).map contextualValue) ∧
      (∀ i body, known i = some body → CanonicalObject body) ∧
      (∀ input ∈ source.left.compiled.inputOccurrences, (known (inputIndex input)).isSome) ∧
      ∀ bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ,
        (∀ i body, known i = some body → bodies i = body) →
          ContextualAssignment.instantiate bodies
              (fun _ position => .var (weakenVar (S := signatureOf language) [] position))
              (fun _ position => .var (injPrefix (S := signatureOf language) [] (Γ := Γ) position))
              source.left.compiled.term = s ∧
            ContextualCapturesInputs source.left.compiled.inputOccurrences raw bodies := by
  have found := (read_sides read).1
  have compilation := elaborateAuthoredSchema?_compilation source.left found
  -- The match, as a relational match of the compiled left side's source at the ambient context.
  have rootMatch : Matches (language.rewrites.get n) source.left.spec Γ.length .left [] 0 [] source.left.source.eraseBinderMetadata
      (erase s) raw := by
    apply matchAt_sound
    rw [source.left.comparison_eq (authored := (language.rewrites.get n).left) rfl,
      Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching.matchAt_eraseBinderMetadata]
    exact matched
  obtain ⟨readsCanonically, domain⟩ :=
    compileSchemaWithFuel?_reads (ambient := Γ) _ _ _ _ _ _ _ compilation [] raw s canonical rootMatch
  have instanceCanonical := compileSchemaWithFuel?_instance_canonical (ambient := Γ) _ _ _ _ _ _ _ compilation
  -- The body read at a metavariable: the canonical body whose contextual value the match binds, if it binds one.
  have choice : ∀ i, ∃ entry : Option (Term (signatureOf language)
      (((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).1 ++ Γ)
      ((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).2),
      (∀ body, entry = some body → CanonicalObject body ∧
        ScopedRuleMatching.lookup raw (metaName (language.rewrites.get n) source.left.spec i) =
          some (contextualValue body)) ∧
      (entry = none → ∀ body : Term (signatureOf language)
          (((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).1 ++ Γ)
          ((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).2,
        CanonicalObject body →
          ScopedRuleMatching.lookup raw (metaName (language.rewrites.get n) source.left.spec i) ≠
            some (contextualValue body)) := by
    intro i
    by_cases readable : ∃ body : Term (signatureOf language)
        (((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).1 ++ Γ)
        ((metaArities (language := language) (language.rewrites.get n) source.left.spec).get i).2,
        CanonicalObject body ∧ ScopedRuleMatching.lookup raw (metaName (language.rewrites.get n) source.left.spec i) =
          some (contextualValue body)
    · obtain ⟨body, facts⟩ := readable
      refine ⟨some body, fun other same => ?_, fun impossible => nomatch impossible⟩
      cases same
      exact facts
    · exact ⟨none, fun _ impossible => (nomatch impossible),
        fun _ body bodyCanonical bodyLookup => readable ⟨body, bodyCanonical, bodyLookup⟩⟩
  choose known knownSpec using choice
  refine ⟨known, fun i => ?_, fun i body isKnown => ((knownSpec i).1 body isKnown).1, fun input member => ?_,
    fun bodies extended => ?_⟩
  · -- A metavariable the match binds is the name of an input occurrence, whose body is read canonically.
    cases knownAt : known i with
    | some body => exact ((knownSpec i).1 body knownAt).2
    | none =>
        cases looked : ScopedRuleMatching.lookup raw (metaName (language.rewrites.get n) source.left.spec i) with
        | none => rfl
        | some value =>
            exfalso
            obtain ⟨input, member, named⟩ :=
              (domain _ _ looked).resolve_left (by simp [ScopedRuleMatching.lookup])
            obtain ⟨body, bodyCanonical, bodyLookup⟩ := readsCanonically input member
            have sameIndex : inputIndex input = i :=
              metaName_injective source.left.admitted ((input_named_index input).trans named)
            subst sameIndex
            rw [← input_named_index input] at bodyLookup
            exact (knownSpec _).2 knownAt body bodyCanonical bodyLookup
  · -- Each input occurrence is read.
    obtain ⟨body, bodyCanonical, bodyLookup⟩ := readsCanonically input member
    rw [← input_named_index input] at bodyLookup
    cases knownAt : known (inputIndex input) with
    | none => exact absurd bodyLookup ((knownSpec _).2 knownAt body bodyCanonical)
    | some _ => rfl
  · have bodyAt : ∀ input ∈ source.left.compiled.inputOccurrences, CanonicalObject (bodies (inputIndex input)) ∧
        ScopedRuleMatching.lookup raw (inputName input) = some (contextualValue (bodies (inputIndex input))) := by
      intro input member
      obtain ⟨body, bodyCanonical, bodyLookup⟩ := readsCanonically input member
      rw [← input_named_index input] at bodyLookup ⊢
      cases knownAt : known (inputIndex input) with
      | none => exact absurd bodyLookup ((knownSpec _).2 knownAt body bodyCanonical)
      | some chosen =>
          rw [extended _ chosen knownAt]
          exact (knownSpec _).1 chosen knownAt
    have captures : ContextualCapturesInputs source.left.compiled.inputOccurrences raw bodies :=
      fun input member => (bodyAt input member).2
    have instanceIs := (authored_left_match_canonical_iff source.left found bodies s
      (instanceCanonical bodies fun input member => (bodyAt input member).1) canonical).mp ⟨raw, matched, captures⟩
    exact ⟨(instance_eq_scoped bodies _).trans instanceIs, captures⟩

/-- **Completeness for the binder class at every ambient context, by the size of the reference witness.** From a
canonical object of any ambient context whose matching rules read at its sort, a reference step by a witness is the
erasure of the target of a claim the presentation derives at that context, when every rule that reads is in the
binder class. The scoped match of the left side reads canonical
bodies at the object's context (`reading_at`), which the match captures and every extension of which instantiates
the left side to the object. Each premise is derived at its binders followed by the ambient context, from the
source body read under those binders; its target body is the derived target. At the empty context and without
binders this is `holds_of_stepValid`. -/
theorem holds_of_stepValid_binder {relEnv : Engine.RelationEnv}
    (inClass : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      binderRule ((Authored.read language n ty).get read) = true)
    (reads : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (Γ : List TypeExpr)
      (s : Term (signatureOf language) Γ ty), CanonicalObject s →
        ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] →
          (Authored.read language n ty).isSome = true) :
    ∀ (size : Nat) (witness : ReferenceStep.Witness), sizeOf witness < size →
      ∀ (Γ : List TypeExpr) (ρ : TypeExpr) (s : Term (signatureOf language) Γ ρ), CanonicalObject s →
        ∀ p, ReferenceStep.Fixed.StepValid relEnv language (erase s) witness p →
          ∃ t : Term (signatureOf language) Γ ρ,
            (presentation language).Holds (claim (F := objectFrame (signatureOf language))
              (includeTerm (noMetas (signatureOf language)) s) (includeTerm (noMetas (signatureOf language)) t)) ∧
            erase t = p
  | 0, _, small, _, _, _, _, _, _ => absurd small (Nat.not_lt_zero _)
  | size + 1, _, small, Γ, ρ, s, canonical, p, valid => by
      cases valid with
      | @rule _ _ index rule initial final witnesses found matched premisesValid reduced =>
          obtain ⟨inside, ruleIs⟩ := List.getElem?_eq_some_iff.mp found
          obtain ⟨k, rfl⟩ : ∃ k : Fin language.rewrites.length, k.val = index := ⟨⟨index, inside⟩, rfl⟩
          have ruleEq : language.rewrites.get k = rule := by rw [List.get_eq_getElem]; exact ruleIs
          subst ruleEq
          have readable := reads k ρ Γ s canonical (List.ne_nil_of_mem matched)
          let source := (Authored.read language k ρ).get readable
          have read : Authored.read language k ρ = some source := (Option.some_get readable).symm
          have checked := inClass k ρ readable
          have facts := checked
          simp only [binderRule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at facts
          obtain ⟨⟨⟨⟨allPremises, targetsNodup⟩, -⟩, -⟩, declaredUsed⟩ := facts
          choose bs x y ρs ix iy shape stepIs xNamed yNamed xInput captured spine sourceDeclared targetDeclared
            sourceArguments targetArguments fresh _ targetUnread using
            fun j => binder_endpoints (source := source) (allPremises j (List.mem_finRange j))
          have targetsOfFn : (List.ofFn y).Nodup := binderTargets_eq_ofFn shape ▸ targetsNodup
          -- The scoped match of the left side at the ambient context, and its typed reading.
          obtain ⟨raw, rawMatched, agree⟩ := DeclaredInstantiation.matchRuleAt_of_matchRule source.left.attached
            matched (erase_restFree s) (Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_wellScoped s)
          -- A premise's source and target share their arity.
          have sourceArity : ∀ j, (metaArities (language := language) (language.rewrites.get k) source.left.spec).get
              (metaIndex (language.rewrites.get k) source.left.spec (ix j)) =
                (bs j, (source.premises j).step.resultType) := by
            intro j
            rw [metaArities_get, xNamed j, sourceDeclared j, endpoint_sort (by decide) (source.premises j).source
              (by rw [stepIs j]; rfl) (xNamed j)]
            rfl
          have targetArity : ∀ j, (metaArities (language := language) (language.rewrites.get k) source.left.spec).get
              (metaIndex (language.rewrites.get k) source.left.spec (iy j)) =
                (bs j, (source.premises j).step.resultType) := by
            intro j
            rw [metaArities_get, yNamed j, targetDeclared j, endpoint_sort (by decide) (source.premises j).target
              (by rw [stepIs j]; rfl) (yNamed j)]
            rfl
          obtain ⟨known, lookups, knownCanonical, inputsKnown, extending⟩ := reading_at read canonical rawMatched
          -- Each source is read.
          have sourceKnown : ∀ j, ∃ body, known (metaIndex (language.rewrites.get k) source.left.spec (ix j)) =
              some body := by
            intro j
            obtain ⟨input, member, -, indexed⟩ := xInput j
            have isKnown := inputsKnown input member
            rw [indexed] at isKnown
            exact Option.isSome_iff_exists.mp isKnown
          -- A metavariable the match does not read is the target of a premise, as the class declares no other.
          have targetOf : ∀ i, known i = none →
              ∃ j, metaIndex (language.rewrites.get k) source.left.spec (iy j) = i := by
            intro i unknown
            have covered := declaredUsed _ (List.get_mem (language.rewrites.get k).typeContext
              ⟨i.val, by simpa only [metaArities_length] using i.isLt⟩)
            rw [Bool.or_eq_true] at covered
            rcases covered with readByLeft | targeted
            · obtain ⟨input, member, named⟩ : ∃ input ∈ source.left.compiled.inputOccurrences,
                  inputName input = ((language.rewrites.get k).typeContext.get
                    ⟨i.val, by simpa only [metaArities_length] using i.isLt⟩).1 := by
                simpa [leftReads] using readByLeft
              have sameIndex : inputIndex input = i := metaName_injective source.left.admitted
                (show metaName (language.rewrites.get k) source.left.spec (inputIndex input) =
                  metaName (language.rewrites.get k) source.left.spec i from (input_named_index input).trans named)
              have isKnown := inputsKnown input member
              rw [sameIndex, unknown] at isKnown
              simp at isKnown
            · have member := List.mem_of_elem_eq_true targeted
              rw [binderTargets_eq_ofFn shape] at member
              obtain ⟨j, named⟩ := List.mem_ofFn.mp member
              exact ⟨j, metaName_injective source.left.admitted
                (show metaName (language.rewrites.get k) source.left.spec
                    (metaIndex (language.rewrites.get k) source.left.spec (iy j)) =
                  metaName (language.rewrites.get k) source.left.spec i from (yNamed j).trans named)⟩
          -- So every metavariable has a body at the ambient context: the one read, or the premise source's.
          have bodyExists : ∀ i, Nonempty (Term (signatureOf language)
              (((metaArities (language := language) (language.rewrites.get k) source.left.spec).get i).1 ++ Γ)
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get i).2) := by
            intro i
            cases knownAt : known i with
            | some body => exact ⟨body⟩
            | none =>
                obtain ⟨j, rfl⟩ := targetOf i knownAt
                obtain ⟨body, -⟩ := sourceKnown j
                rw [← (sourceArity j).trans (targetArity j).symm]
                exact ⟨body⟩
          have defaults : AmbientBodies language (language.rewrites.get k) source.left.spec Γ :=
            fun i => Classical.choice (bodyExists i)
          let bodies0 : AmbientBodies language (language.rewrites.get k) source.left.spec Γ := fun i =>
            (known i).getD (defaults i)
          obtain ⟨-, captures0⟩ := extending bodies0 fun i body isKnown => by simp [bodies0, isKnown]
          -- The reference match binds each source to the erasure of its body, at any bodies the match captures.
          have sourceValue : ∀ bodies : AmbientBodies language (language.rewrites.get k) source.left.spec Γ,
              ContextualCapturesInputs source.left.compiled.inputOccurrences raw bodies → ∀ j,
                initial.lookup (x j) =
                  some (erase (bodies (metaIndex (language.rewrites.get k) source.left.spec (ix j)))) := by
            intro bodies rawCaptures j
            obtain ⟨input, member, inputNamed, indexed⟩ := xInput j
            have held := rawCaptures input member
            rw [inputNamed, indexed, agree (x j)] at held
            cases bound : initial.lookup (x j) with
            | none => rw [bound] at held; cases held
            | some value =>
                rw [bound, Option.bind_some] at held
                have recovered := contextualValue?_eq_of_spine (sourceDeclared j) (captured j) (spine j) held
                rw [(contextualValue_body bodies (ix j) (xNamed j) (sourceDeclared j)).1] at recovered
                exact congrArg some (congrArg RuleBinding.ContextualValue.body recovered).symm
          -- The endpoints are the bodies, under the premise's binders.
          have bindersIs : ∀ j, (source.premises j).step.binders = bs j := fun j => by rw [stepIs j]
          have sourceContext : ∀ j, (source.premises j).step.binders ++ Γ =
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                (metaIndex (language.rewrites.get k) source.left.spec (ix j))).1 ++ Γ := fun j => by
            rw [sourceArity j, bindersIs j]
          have sourceSort : ∀ j, (source.premises j).step.resultType =
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                (metaIndex (language.rewrites.get k) source.left.spec (ix j))).2 := fun j => by
            rw [sourceArity j]
          have targetContext : ∀ j, (source.premises j).step.binders ++ Γ =
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                (metaIndex (language.rewrites.get k) source.left.spec (iy j))).1 ++ Γ := fun j => by
            rw [targetArity j, bindersIs j]
          have targetSort : ∀ j, (source.premises j).step.resultType =
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                (metaIndex (language.rewrites.get k) source.left.spec (iy j))).2 := fun j => by
            rw [targetArity j]
          have sourceRelated : ∀ (bodies : AmbientBodies language (language.rewrites.get k) source.left.spec Γ) j,
              HEq (endpointAt source j bodies (by decide) (source.premises j).source)
                (bodies (metaIndex (language.rewrites.get k) source.left.spec (ix j))) := fun bodies j =>
            endpoint_heq_at j bodies (by decide) (source.premises j).source (ix j) (by rw [stepIs j]; rfl)
              (xNamed j) (by rw [stepIs j]; exact sourceDeclared j) (by rw [stepIs j]; exact sourceArguments j)
          have targetRelated : ∀ (bodies : AmbientBodies language (language.rewrites.get k) source.left.spec Γ) j,
              HEq (endpointAt source j bodies (by decide) (source.premises j).target)
                (bodies (metaIndex (language.rewrites.get k) source.left.spec (iy j))) := fun bodies j =>
            endpoint_heq_at j bodies (by decide) (source.premises j).target (iy j) (by rw [stepIs j]; rfl)
              (yNamed j) (by rw [stepIs j]; exact targetDeclared j) (by rw [stepIs j]; exact targetArguments j)
          have sourceCanonical : ∀ j,
              CanonicalObject (endpointAt source j bodies0 (by decide) (source.premises j).source) := by
            intro j
            obtain ⟨body, isKnown⟩ := sourceKnown j
            have bodyIs : bodies0 (metaIndex (language.rewrites.get k) source.left.spec (ix j)) = body := by
              show (known _).getD _ = body
              rw [isKnown]
              rfl
            refine canonical_of_heq (sourceContext j) (sourceSort j) (sourceRelated bodies0 j) ?_
            rw [bodyIs]
            exact knownCanonical _ body isKnown
          -- The premise witnesses, read back.
          obtain ⟨steps, stepsRelated, finalIs⟩ := premisesValid_binder_inv (relEnv := relEnv)
            (language := language) (language.rewrites.get k).premises witnesses initial final premisesValid
            (fun premise member => by
              obtain ⟨j, rfl⟩ := List.mem_iff_get.mp member
              exact ⟨bs j, x j, y j, ρs j, shape j, captureDepth_captureSites_of_left (captured j),
                by rw [sourceValue bodies0 captures0 j]; rfl, lookup_eq_none_of_mem_matchRule matched (fresh j)⟩)
            targetsNodup
          obtain ⟨lengthEq, pointwise⟩ := List.forall₂_iff_get.mp stepsRelated
          have stepFacts : ∀ j : Fin (language.rewrites.get k).premises.length,
              (steps.get ⟨j, lengthEq ▸ j.isLt⟩).1 = x j ∧ (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.2.1 = y j ∧
              initial.lookup (x j) = some (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.1 ∧
              ∃ witness, sizeOf witness < sizeOf witnesses ∧ ReferenceStep.Fixed.StepValid relEnv language
                (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.1 witness (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.2.2 := by
            intro j
            obtain ⟨⟨_, _, shape'⟩, found', rest'⟩ := pointwise j.val j.isLt (lengthEq ▸ j.isLt)
            have both := (shape j).symm.trans shape'
            simp only [Premise.scopedStep.injEq, ScopedStepPremise.mk.injEq, Pattern.fvar.injEq] at both
            obtain ⟨-, -, sourceEq, targetEq⟩ := both
            exact ⟨sourceEq.symm, targetEq.symm, by rw [sourceEq]; exact found', rest'⟩
          -- The premises, by induction, at their binders followed by the ambient context.
          have premiseClaims : ∀ j : Fin (language.rewrites.get k).premises.length,
              ∃ target : Term (signatureOf language) ((source.premises j).step.binders ++ Γ)
                  (source.premises j).step.resultType,
                (presentation language).Holds (claim (F := objectFrame (signatureOf language))
                  (includeTerm (noMetas (signatureOf language))
                    (endpointAt source j bodies0 (by decide) (source.premises j).source))
                  (includeTerm (noMetas (signatureOf language)) target)) ∧
                erase target = (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.2.2 := by
            intro j
            obtain ⟨-, -, found', witness', small', valid'⟩ := stepFacts j
            have valueIs : (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.1 =
                erase (endpointAt source j bodies0 (by decide) (source.premises j).source) := by
              rw [sourceValue bodies0 captures0 j] at found'
              rw [← Option.some.inj found']
              exact (erase_eq_of_heq (sourceContext j) (sourceSort j) (sourceRelated bodies0 j)).symm
            rw [valueIs] at valid'
            have bound : sizeOf witnesses < sizeOf (ReferenceStep.Witness.rule k.val initial witnesses) := by
              simp only [ReferenceStep.Witness.rule.sizeOf_spec]
              omega
            exact holds_of_stepValid_binder inClass reads size witness' (by omega) _ _ _
              (sourceCanonical j) _ valid'
          choose targets targetHolds targetErased using premiseClaims
          -- The bodies: the typed reading, and each premise target's derived target.
          let values : ∀ j : Fin (language.rewrites.get k).premises.length,
              Term (signatureOf language)
                (((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                  (metaIndex (language.rewrites.get k) source.left.spec (iy j))).1 ++ Γ)
                ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                  (metaIndex (language.rewrites.get k) source.left.spec (iy j))).2 := fun j =>
            cast (congrArg₂ (Term (signatureOf language)) (targetContext j) (targetSort j)) (targets j)
          let defaults' : AmbientBodies language (language.rewrites.get k) source.left.spec Γ := fun i =>
            if h : ∃ j, metaIndex (language.rewrites.get k) source.left.spec (iy j) = i then
              h.choose_spec ▸ values h.choose
            else defaults i
          let bodies : AmbientBodies language (language.rewrites.get k) source.left.spec Γ := fun i =>
            (known i).getD (defaults' i)
          obtain ⟨leftIs, captures⟩ := extending bodies fun i body isKnown => by simp [bodies, isKnown]
          have targetUnknown : ∀ j, known (metaIndex (language.rewrites.get k) source.left.spec (iy j)) = none := by
            intro j
            have looked := lookups (metaIndex (language.rewrites.get k) source.left.spec (iy j))
            have nameIs : metaName (language := language) (language.rewrites.get k) source.left.spec
                (metaIndex (language.rewrites.get k) source.left.spec (iy j)) = y j := yNamed j
            rw [nameIs, agree, lookup_eq_none_of_mem_matchRule matched (fresh j), Option.bind_none] at looked
            exact Option.map_eq_none_iff.mp looked.symm
          have targetBody : ∀ j,
              HEq (bodies (metaIndex (language.rewrites.get k) source.left.spec (iy j))) (targets j) := by
            intro j
            have notRead : bodies (metaIndex (language.rewrites.get k) source.left.spec (iy j)) =
                defaults' (metaIndex (language.rewrites.get k) source.left.spec (iy j)) := by
              show (known _).getD _ = _
              rw [targetUnknown j]
              rfl
            rw [notRead]
            have present : ∃ j', metaIndex (language := language) (language.rewrites.get k) source.left.spec (iy j') =
                metaIndex (language := language) (language.rewrites.get k) source.left.spec (iy j) := ⟨j, rfl⟩
            have unfolded : defaults' (metaIndex (language.rewrites.get k) source.left.spec (iy j)) =
                present.choose_spec ▸ values present.choose := by
              simp only [defaults', dite_eq_left present]
            rw [unfolded]
            have chosen : present.choose = j := by
              have indexEq : iy present.choose = iy j := Fin.ext (by
                have values := congrArg Fin.val present.choose_spec
                exact values)
              have nameEq : y present.choose = y j :=
                (yNamed present.choose).symm.trans (by rw [indexEq]; exact yNamed j)
              exact List.nodup_ofFn.mp targetsOfFn nameEq
            refine (heq_of_cast_index (fun z => Term (signatureOf language)
              (((metaArities (language := language) (language.rewrites.get k) source.left.spec).get z).1 ++ Γ)
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get z).2)
              present.choose_spec (values present.choose)).trans ?_
            rw [chosen]
            exact cast_heq _ _
          have sourceInstance : ∀ j, endpointAt source j bodies (by decide) (source.premises j).source =
              endpointAt source j bodies0 (by decide) (source.premises j).source := by
            intro j
            apply eq_of_heq
            refine (sourceRelated bodies j).trans ?_
            obtain ⟨body, isKnown⟩ := sourceKnown j
            have same : bodies (metaIndex (language.rewrites.get k) source.left.spec (ix j)) =
                bodies0 (metaIndex (language.rewrites.get k) source.left.spec (ix j)) := by
              show (known _).getD _ = (known _).getD _
              rw [isKnown]
              rfl
            rw [same]
            exact (sourceRelated bodies0 j).symm
          have targetInstance : ∀ j, endpointAt source j bodies (by decide) (source.premises j).target =
              targets j := fun j => eq_of_heq ((targetRelated bodies j).trans (targetBody j))
          -- The rule's inference at these bodies, read at the ambient context.
          have holds : (presentation language).Holds ((source.inferenceAt Γ).conclusion.instantiate
              (G := objectFrame (signatureOf language)) (liftBodies (noMetas (signatureOf language)) bodies)) :=
            Presentation.Holds.rule (G := presentation language) (B := objectFrame (signatureOf language))
              (⟨(k, ρ), readable⟩, Γ) (liftBodies (noMetas (signatureOf language)) bodies)
              (fun premise member => by
                have inside : premise ∈ (source.inferenceAt Γ).premises := member
                rw [premisesAt_eq] at inside
                obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
                refine (congrArg (fun judgment => (presentation language).Holds judgment)
                  (premiseAt_instance (noMetas (signatureOf language)) source Γ bodies j)).mpr ?_
                show (presentation language).Holds (claim (F := objectFrame (signatureOf language))
                  (includeTerm (noMetas (signatureOf language))
                    (endpointAt source j bodies (by decide) (source.premises j).source))
                  (includeTerm (noMetas (signatureOf language))
                    (endpointAt source j bodies (by decide) (source.premises j).target)))
                rw [sourceInstance j, targetInstance j]
                exact targetHolds j)
          have concluded := (conclusionAt_instance (noMetas (signatureOf language)) source Γ bodies).trans
            (congrArg (fun first => claim (F := objectFrame (signatureOf language))
              (includeTerm (noMetas (signatureOf language)) first)
              (includeTerm (noMetas (signatureOf language)) (ContextualAssignment.instantiate bodies
                (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
                (outputTerm source.left source.right)))) leftIs)
          refine ⟨_, (congrArg (fun judgment => (presentation language).Holds judgment) concluded).mp holds, ?_⟩
          -- Its target is the reference reduct.
          have candidatesAre : (steps.map fun step => (step.2.2.1, step.2.2.2)) =
              List.ofFn fun j => (y j, erase (bodies (metaIndex (language.rewrites.get k) source.left.spec
                (iy j)))) := by
            refine List.ext_get (by rw [List.length_map, List.length_ofFn]; exact lengthEq.symm)
              fun i first second => ?_
            have bound : i < (language.rewrites.get k).premises.length := by simpa using second
            obtain ⟨-, targetEq, -, -⟩ := stepFacts ⟨i, bound⟩
            have erased := targetErased ⟨i, bound⟩
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
            simp only [List.get_eq_getElem] at targetEq erased
            rw [targetEq, ← erased]
            congr 1
            exact erase_eq_of_heq (targetContext _) (targetSort _) (targetBody ⟨i, bound⟩).symm
          rw [candidatesAre] at finalIs
          subst finalIs
          have computed := ruleReduct?_binder checked bodies shape captured yNamed targetDeclared fresh targetUnread
            (by rw [leftIs]; exact matched) agree captures
          exact Option.some.inj (computed.symm.trans reduced)

/-- **Completeness of the presentation for the binder class, at every ambient context, given that the reader accepts
every matching rule.** Under `reads` (every rule the reference matcher fires on a canonical object of a sort is read
at that sort), when every rule read is in the binder class, each reference step from a canonical object of any
ambient context is the erasure of a claim the presentation derives at that context. -/
theorem holds_complete_binder_of_reads {relEnv : Engine.RelationEnv}
    (inClass : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      binderRule ((Authored.read language n ty).get read) = true)
    (reads : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (Γ : List TypeExpr)
      (s : Term (signatureOf language) Γ ty), CanonicalObject s →
        ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] → (Authored.read language n ty).isSome = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) {p : Pattern}
    (step : ReferenceStep.Fixed.Step relEnv language (erase s) p) :
    ∃ t : Term (signatureOf language) Γ ty, (presentation language).Holds (claim (F := objectFrame
      (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) ∧ erase t = p := by
  obtain ⟨witness, valid⟩ := step
  exact holds_of_stepValid_binder inClass reads _ witness (Nat.lt_succ_self _) Γ ty s canonical p
    valid

/-- **Adequacy of the presentation for the binder class, at every ambient context, given that the reader accepts
every matching rule.** Under `reads` (every rule the reference matcher fires on a canonical object of a sort is read
at that sort), when every rule read is in the binder class, then from a canonical object `s` of any ambient context
a pattern is the erasure of a `t` with `s ⟶ t` derived at that context, premises under binders and all, exactly
when it is a reference step from the erasure of `s`. -/
theorem holds_adequate_binder_of_reads {relEnv : Engine.RelationEnv}
    (inClass : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      binderRule ((Authored.read language n ty).get read) = true)
    (reads : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (Γ : List TypeExpr)
      (s : Term (signatureOf language) Γ ty), CanonicalObject s →
        ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] → (Authored.read language n ty).isSome = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t : Term (signatureOf language) Γ ty, (presentation language).Holds (claim (F := objectFrame
      (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) ∧ erase t = p) ↔
      ReferenceStep.Fixed.Step relEnv language (erase s) p :=
  ⟨fun ⟨_, holds, erased⟩ => erased ▸ holds_sound_binder inClass holds,
    holds_complete_binder_of_reads inClass reads canonical⟩

/-- **The transform step answers exactly the reference steps for the binder class, at every ambient context, given
that the reader accepts every matching rule**, under the hypotheses of `holds_adequate_binder_of_reads`: from a
canonical object `s` of any ambient context, the compiled transform step answers `s ⟶ t` for a `t` erasing to a
pattern exactly when that pattern is a reference step from the erasure of `s`. -/
theorem transform_adequate_binder_of_reads {relEnv : Engine.RelationEnv}
    (inClass : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      binderRule ((Authored.read language n ty).get read) = true)
    (reads : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (Γ : List TypeExpr)
      (s : Term (signatureOf language) Γ ty), CanonicalObject s →
        ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] → (Authored.read language n ty).isSome = true)
    {Γ : List TypeExpr} {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t : Term (signatureOf language) Γ ty, ((presentation language).firings (label language)).calls.leastModel
      (claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) () ∧ erase t = p) ↔
      ReferenceStep.Fixed.Step relEnv language (erase s) p :=
  (exists_congr fun _ => and_congr (transform_iff_holds language _) Iff.rfl).trans
    (holds_adequate_binder_of_reads inClass reads canonical p)

end BinderAdequacy

/-! ## The core reading, with named refusals

A left side `C(…)` matches only objects of the categories of the constructors labelled `C`, so those are the sorts at
which the core must read the rule. The core reads a rule when it is read at each of those sorts and lies in the
binder class there; otherwise it is refused, and the refusal names the check that fails. Adequacy holds for every
language whose rules the core reads (`holds_adequate_binder_of_core`, `transform_adequate_binder_of_core`). -/

section CoreReading

open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (elaborateAuthoredSchema?
  elaborateAuthoredOutput?)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.ScopedPermissions (canonical_erase_open_sorted)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext checkHasType isObjectPattern
  checkHasType_complete_of_object)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (RuleTypesRedexesOn instanceContext_sound captureContext_sound
  ruleUseContext_sound)
open Mettapedia.OSLF.MeTTaIL.GeneralPremise.SchemaTyping (checkSchemaType declaredDomains
  checkSchemaType_complete_of_object)

variable {language : LanguageDef.Source}

/-- **Why the core does not read a rule.** -/
inductive CoreRefusal where
  /-- The rule declares no binding of its metavariables. -/
  | undeclared
  /-- Its binding declaration is not admitted for it. -/
  | unadmitted
  /-- Its binding declaration names dependency sorts the language does not declare. -/
  | undeclaredSorts
  /-- Its left side is not a constructor application, so it does not determine the sorts of its redexes. -/
  | unheaded
  /-- At a sort of its redexes, its left side is not of the sort. -/
  | leftUntyped (sort : TypeExpr)
  /-- At a sort of its redexes, its left side is of the sort, but does not compile. -/
  | leftUncompiled (sort : TypeExpr)
  /-- At a sort of its redexes, its right side is not of the sort. -/
  | rightUntyped (sort : TypeExpr)
  /-- At a sort of its redexes, its right side is of the sort, but does not compile. -/
  | rightUncompiled (sort : TypeExpr)
  /-- At a sort of its redexes, a premise is not a step whose endpoints elaborate. -/
  | premiseUnread (sort : TypeExpr)
  /-- At a sort of its redexes, it reads outside the binder class. -/
  | outsideClass (sort : TypeExpr)
  deriving DecidableEq, Repr

/-- The constructor label heading a pattern, if it is a constructor application. -/
def headLabel? : Pattern → Option String
  | .apply label _ => some label
  | _ => none

theorem headLabel?_eq_some {pattern : Pattern} {label : String} (headed : headLabel? pattern = some label) :
    ∃ arguments, pattern = .apply label arguments := by
  cases pattern <;> simp only [headLabel?, reduceCtorEq, Option.some.injEq] at headed
  exact ⟨_, by rw [headed]⟩

/-- The sorts of the objects a left side headed by `label` matches: the categories of the constructors so labelled. -/
def redexSorts (language : LanguageDef.Source) (label : String) : List TypeExpr :=
  (language.terms.filter fun rule => rule.label == label).map fun rule => .base rule.category

/-- The core's refusal of a rule at one sort, if any. A side that does not elaborate is refused as untyped when the
sort check of its source fails there, and as uncompiled otherwise. -/
def refusalAt? (language : LanguageDef.Source) (n : Fin language.rewrites.length) (sort : TypeExpr) :
    Option CoreRefusal :=
  match Authored.read language n sort with
  | some source => if binderRule source then none else some (.outsideClass sort)
  | none =>
      if (elaborateAuthoredSchema? language n .left sort).isNone then
        if checkHasType language (FreeTypeContext.ofList (language.rewrites.get n).typeContext) []
            (language.rewrites.get n).left.eraseBinderMetadata sort then some (.leftUncompiled sort)
        else some (.leftUntyped sort)
      else if (elaborateAuthoredOutput? language n .right sort).isNone then
        if checkSchemaType (declaredDomains language (language.rewrites.get n) []) language
            (FreeTypeContext.ofList (language.rewrites.get n).typeContext) []
            (language.rewrites.get n).right.eraseBinderMetadata sort then some (.rightUncompiled sort)
        else some (.rightUntyped sort)
      else some (.premiseUnread sort)

/-- **The core reading of a rule**: its refusal, if any, checked at every sort of its redexes. -/
def coreRefusal? (language : LanguageDef.Source) (n : Fin language.rewrites.length) : Option CoreRefusal :=
  match (language.rewrites.get n).bindings with
  | none => some .undeclared
  | some spec =>
      if !RuleBinding.admittedFor (language.rewrites.get n) spec then some .unadmitted
      else if !RuleBinding.dependencySortsDeclared language spec then some .undeclaredSorts
      else match headLabel? (language.rewrites.get n).left with
        | some label => (redexSorts language label).findSome? (refusalAt? language n)
        | none => some .unheaded

theorem refusalAt?_eq_none {n : Fin language.rewrites.length} {sort : TypeExpr}
    (accepted : refusalAt? language n sort = none) :
    ∃ source, Authored.read language n sort = some source ∧ binderRule source = true := by
  cases found : Authored.read language n sort with
  | some source =>
      refine ⟨source, rfl, ?_⟩
      simp only [refusalAt?, found] at accepted
      by_contra outside
      simp [outside] at accepted
  | none =>
      simp only [refusalAt?, found] at accepted
      split_ifs at accepted

/-- **Typing rules out the typing refusals.** At the sort of a canonical object that its left side matches, a rule
whose redexes are typed (`RuleTypesRedexesOn`) and whose sides are object patterns is refused as untyped on
neither side: its sides are of that sort, so the sort checks accept them. What the core may still refuse there is
the compiler's (`leftUncompiled`, `rightUncompiled`, `premiseUnread`) and the class's (`outsideClass`). -/
theorem not_untyped_of_typing {signatures : List Syntax.LogicRelationDecl} {free : FreeTypeContext}
    {contexts : Set (List TypeExpr)} {sorts : Set TypeExpr} {n : Fin language.rewrites.length}
    (typed : RuleTypesRedexesOn signatures language free contexts sorts (language.rewrites.get n))
    (leftObject : isObjectPattern (language.rewrites.get n).left.eraseBinderMetadata = true)
    (rightObject : isObjectPattern (language.rewrites.get n).right.eraseBinderMetadata = true)
    {Γ : List TypeExpr} (inContexts : Γ ∈ contexts) {ty : TypeExpr} (atSort : ty ∈ sorts)
    {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) {bindings : Match.Bindings}
    (fires : MatchSpec.MatchRel (language.rewrites.get n).left (erase s) bindings) :
    refusalAt? language n ty ≠ some (.leftUntyped ty) ∧ refusalAt? language n ty ≠ some (.rightUntyped ty) := by
  obtain ⟨scope, sorted, -⟩ := typed inContexts atSort (canonical_erase_open_sorted s canonical free) fires
  have leftChecked : checkHasType language (FreeTypeContext.ofList (language.rewrites.get n).typeContext) []
      (language.rewrites.get n).left.eraseBinderMetadata ty = true :=
    checkHasType_complete_of_object ((sorted.typed.left.forget fun bound name type lookup =>
      instanceContext_sound (captureContext_sound bound name type lookup)).forget.eraseBinderMetadata) leftObject
  have rightChecked : checkSchemaType (declaredDomains language (language.rewrites.get n) []) language
      (FreeTypeContext.ofList (language.rewrites.get n).typeContext) []
      (language.rewrites.get n).right.eraseBinderMetadata ty = true :=
    checkSchemaType_complete_of_object ((sorted.typed.right.forget fun bound name type lookup =>
      instanceContext_sound (ruleUseContext_sound bound name type lookup)).forget.eraseBinderMetadata) rightObject
  clear typed sorted fires
  constructor <;> intro refused <;> simp only [refusalAt?] at refused <;> split at refused <;>
    split_ifs at refused <;> simp_all

theorem coreRefusal?_eq_none {n : Fin language.rewrites.length} (accepted : coreRefusal? language n = none) :
    ∃ label arguments, (language.rewrites.get n).left = .apply label arguments ∧
      ∀ sort ∈ redexSorts language label, refusalAt? language n sort = none := by
  unfold coreRefusal? at accepted
  split at accepted
  · cases accepted
  · split_ifs at accepted
    cases headed : headLabel? (language.rewrites.get n).left with
    | none => rw [headed] at accepted; cases accepted
    | some label =>
        rw [headed] at accepted
        obtain ⟨arguments, leftIs⟩ := headLabel?_eq_some headed
        exact ⟨label, arguments, leftIs, List.findSome?_eq_none_iff.mp accepted⟩

/-- A left side headed by a constructor fires only on objects headed by it. -/
theorem apply_of_matchRule {rule : RewriteRule} {label : String} {arguments : List Pattern}
    (leftIs : rule.left = .apply label arguments) {target : Pattern}
    (fires : ReferenceStep.matchRule rule target ≠ []) : ∃ targetArguments, target = .apply label targetArguments := by
  unfold ReferenceStep.matchRule at fires
  rw [leftIs] at fires
  cases target with
  | apply targetLabel targetArguments =>
      refine ⟨targetArguments, ?_⟩
      by_contra different
      apply fires
      have unequal : (label == targetLabel) = false := by
        simpa only [beq_eq_false_iff_ne, ne_eq] using fun same => different (by rw [same])
      simp only [Match.matchPatternReading, unequal, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | _ => exact absurd (by simp only [Match.matchPatternReading]) fires

/-- **An object headed by a constructor lies at the constructor's category.** -/
theorem erase_apply : ∀ {Γ : List TypeExpr} {sort : TypeExpr} (s : Term (signatureOf language) Γ sort)
    {label : String} {arguments : List Pattern}, erase s = .apply label arguments →
      ∃ rule ∈ language.terms, rule.label = label ∧ sort = .base rule.category
  | _, _, .var _, _, _, erased => by simp [erase] at erased
  | _, _, .op (.constructor rule member _ _) _, _, _, erased => by
      change Pattern.apply rule.label _ = _ at erased
      exact ⟨rule, member, (Pattern.apply.inj erased).1, rfl⟩
  | _, _, .op (.collectionConstructor ..) _, _, _, erased => by simp [erase] at erased
  | _, _, .op (.lambda _ _) children, _, _, erased =>
      match children, erased with
      | .cons _ .nil, erased => by simp [erase] at erased
  | _, _, .op (.multiLambda _ _ _) children, _, _, erased =>
      match children, erased with
      | .cons _ .nil, erased => by simp [erase] at erased
  | _, _, .op (.subst _ _) children, _, _, erased =>
      match children, erased with
      | .cons _ (.cons _ .nil), erased => by simp [erase] at erased
  | _, _, .op (.collection ..) _, _, _, erased => by simp [erase] at erased

/-- **A pattern typed as a constructor application lies at the constructor's category.** -/
theorem apply_sort {free : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext} {bound : List TypeExpr}
    {label : String} {arguments : List Pattern} {sort : TypeExpr}
    (typed : Mettapedia.GSLT.LanguageDef.WellSorted.HasType language free bound (.apply label arguments) sort) :
    ∃ rule ∈ language.terms, rule.label = label ∧ sort = .base rule.category := by
  generalize same : Pattern.apply label arguments = pattern at typed
  cases typed
  all_goals first
    | (cases same; done)
    | (obtain ⟨rfl, -⟩ := Pattern.apply.inj same; exact ⟨_, ‹_›, rfl, rfl⟩)

theorem mem_redexSorts {label : String} {sort : TypeExpr}
    (sorted : ∃ rule ∈ language.terms, rule.label = label ∧ sort = .base rule.category) :
    sort ∈ redexSorts language label := by
  obtain ⟨rule, member, labelled, rfl⟩ := sorted
  exact List.mem_map.mpr ⟨rule, List.mem_filter.mpr ⟨member, by simp [labelled]⟩, rfl⟩

/-- **A rule headed by a constructor reads only at the sorts of its redexes.** -/
theorem read_redexSort {n : Fin language.rewrites.length} {sort : TypeExpr} (source : Authored language n sort)
    {label : String} {arguments : List Pattern} (leftIs : (language.rewrites.get n).left = .apply label arguments) :
    sort ∈ redexSorts language label := by
  have typed := source.left.source_typed
  rw [source.left.source_eq (authored := (language.rewrites.get n).left) rfl, leftIs] at typed
  exact mem_redexSorts (apply_sort typed)

/-- **Every rule read lies in the binder class**, when the core reads every rule. -/
theorem inClass_of_core (core : ∀ n, coreRefusal? language n = none) :
    ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (read : (Authored.read language n ty).isSome = true),
      binderRule ((Authored.read language n ty).get read) = true := by
  intro n ty read
  obtain ⟨label, arguments, leftIs, sortsRead⟩ := coreRefusal?_eq_none (core n)
  obtain ⟨source, found, inClass⟩ :=
    refusalAt?_eq_none (sortsRead ty (read_redexSort ((Authored.read language n ty).get read) leftIs))
  rw [Option.some.inj ((Option.some_get read).trans found)]
  exact inClass

/-- **Every rule the reference fires on a canonical object is read at its sort**, when the core reads every rule. -/
theorem reads_of_core (core : ∀ n, coreRefusal? language n = none) :
    ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (Γ : List TypeExpr) (s : Term (signatureOf language) Γ ty),
      CanonicalObject s → ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] →
        (Authored.read language n ty).isSome = true := by
  intro n ty Γ s _ fires
  obtain ⟨label, arguments, leftIs, sortsRead⟩ := coreRefusal?_eq_none (core n)
  obtain ⟨targetArguments, erased⟩ := apply_of_matchRule leftIs fires
  obtain ⟨source, found, -⟩ := refusalAt?_eq_none (sortsRead ty (mem_redexSorts (erase_apply s erased)))
  rw [found]
  rfl

/-- **Adequacy of the presentation for every language the core reads, at every ambient context.** When the core
reads every rule of the language (`coreRefusal?` refuses none), then from a canonical object `s` of any ambient
context, a pattern is the erasure of a `t` with `s ⟶ t` derived at that context, premises under binders and all,
exactly when it is a reference step from the erasure of `s`. -/
theorem holds_adequate_binder_of_core {relEnv : Engine.RelationEnv}
    (core : ∀ n : Fin language.rewrites.length, coreRefusal? language n = none) {ty : TypeExpr} {Γ : List TypeExpr}
    {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t : Term (signatureOf language) Γ ty, (presentation language).Holds (claim (F := objectFrame
      (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) ∧ erase t = p) ↔
      ReferenceStep.Fixed.Step relEnv language (erase s) p :=
  holds_adequate_binder_of_reads (inClass_of_core core) (reads_of_core core) canonical p

/-- **The transform step answers exactly the reference steps for every language the core reads, at every ambient
context**: from a canonical object `s` of any ambient context, the compiled transform step answers `s ⟶ t` for a
`t` erasing to a pattern exactly when that pattern is a reference step from the erasure of `s`. -/
theorem transform_adequate_binder_of_core {relEnv : Engine.RelationEnv}
    (core : ∀ n : Fin language.rewrites.length, coreRefusal? language n = none) {ty : TypeExpr} {Γ : List TypeExpr}
    {s : Term (signatureOf language) Γ ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t : Term (signatureOf language) Γ ty, ((presentation language).firings (label language)).calls.leastModel
      (claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
        (includeTerm (noMetas (signatureOf language)) t)) () ∧ erase t = p) ↔
      ReferenceStep.Fixed.Step relEnv language (erase s) p :=
  transform_adequate_binder_of_reads (inClass_of_core core) (reads_of_core core) canonical p

end CoreReading

/-! ## Reference steps of a language, by inversion -/

/-- A pattern that no rule matches does not step. -/
theorem stuck_of_unmatched_in {relEnv : Engine.RelationEnv} {language : LanguageDef.Source} {source : Pattern}
    (unmatched : ∀ rule ∈ language.rewrites, ReferenceStep.matchRule rule source = []) :
    ∀ witness p, ¬ ReferenceStep.Fixed.StepValid relEnv language source witness p := by
  intro witness p valid
  cases valid with
  | @rule _ _ index rule initial final witnesses found matched premises reduced =>
      rw [ReferenceStep.Inputs.left_literal, unmatched rule (List.mem_of_getElem? found)] at matched
      cases matched

namespace BinderControls

open Controls (T)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification
  (CanonicalObject reifiedObject? reifiedObject?_sound)

def zGrammar : GrammarRule := { label := "Z", category := "T", params := [], syntaxPattern := [.terminal "Z"] }

def cGrammar : GrammarRule := { label := "C", category := "T", params := [], syntaxPattern := [.terminal "C"] }

def fGrammar : GrammarRule :=
  { label := "F", category := "T", params := [.simple "arg" T], syntaxPattern := [.terminal "f", .nonTerminal "arg"] }

def gGrammar : GrammarRule :=
  { label := "G", category := "T", params := [.simple "first" T, .simple "second" T],
    syntaxPattern := [.terminal "g", .nonTerminal "first", .nonTerminal "second"] }

def lamGrammar : GrammarRule :=
  { label := "Lam", category := "T", params := [.abstraction "body" (.arrow T T)],
    syntaxPattern := [.terminal "lam", .nonTerminal "body"] }

/-- `M` has no dependencies. -/
def dropSpec : RuleBindingSpec where
  dependencies := [("M", [])]
  occurrences := []

/-- `F(M) ⟶ M`. -/
def dropRule : RewriteRule where
  name := "Drop"
  typeContext := [("M", T)]
  premises := []
  left := .apply "F" [.fvar "M"]
  right := .fvar "M"
  bindings := some dropSpec

/-- `M` and `M'` depend on the binder, read at it on both sides and at the premise. -/
def lamSpec : RuleBindingSpec where
  dependencies := [("M", [T]), ("M'", [T])]
  occurrences := [
    { name := "M", site := .left, path := [0, 0], arguments := [.bvar 0] },
    { name := "M'", site := .right, path := [0, 0], arguments := [.bvar 0] },
    { name := "M", site := .premise 0 0 0, path := [], arguments := [.bvar 0] },
    { name := "M'", site := .premise 0 0 1, path := [], arguments := [.bvar 0] }]

/-- `Lam(x. M) ⟶ Lam(x. M')` if `[x] ⊢ M ⟶ M'`: congruence under the binder. -/
def lamRule : RewriteRule where
  name := "LamCong"
  typeContext := [("M", T), ("M'", T)]
  premises := [.scopedStep ⟨[T], T, .fvar "M", .fvar "M'"⟩]
  left := .apply "Lam" [.lambda none (.fvar "M")]
  right := .apply "Lam" [.lambda none (.fvar "M'")]
  bindings := some lamSpec

/-- `M` has no dependencies. -/
def pairSpec : RuleBindingSpec where
  dependencies := [("M", [])]
  occurrences := []

/-- `G(M, M) ⟶ C`: both arguments are the same term. -/
def pairRule : RewriteRule where
  name := "Pair"
  typeContext := [("M", T)]
  premises := []
  left := .apply "G" [.fvar "M", .fvar "M"]
  right := .apply "C" []
  bindings := some pairSpec

def binderLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "LamCong" [TypeDecl.plain "T"] [zGrammar, cGrammar, fGrammar, gGrammar, lamGrammar] []
    [dropRule, lamRule, pairRule]

theorem drop_reads : (Authored.read binderLanguage ⟨0, by decide⟩ T).isSome = true := by decide +kernel

theorem lam_reads : (Authored.read binderLanguage ⟨1, by decide⟩ T).isSome = true := by decide +kernel

theorem pair_reads : (Authored.read binderLanguage ⟨2, by decide⟩ T).isSome = true := by decide +kernel

/-- The rules as the compilation reads them. -/
def dropSite : Authored binderLanguage ⟨0, by decide⟩ T :=
  (Authored.read binderLanguage ⟨0, by decide⟩ T).get drop_reads

def lamSite : Authored binderLanguage ⟨1, by decide⟩ T := (Authored.read binderLanguage ⟨1, by decide⟩ T).get lam_reads

def pairSite : Authored binderLanguage ⟨2, by decide⟩ T :=
  (Authored.read binderLanguage ⟨2, by decide⟩ T).get pair_reads

theorem drop_spec : dropSite.left.spec = dropSpec := Option.some.inj dropSite.left.attached.symm

theorem lam_spec : lamSite.left.spec = lamSpec := Option.some.inj lamSite.left.attached.symm

/-- `Lam(x. F(x))`. -/
def lamFPattern : Pattern := .apply "Lam" [.lambda none (.apply "F" [.bvar 0])]

/-- `Lam(x. x)`. -/
def lamXPattern : Pattern := .apply "Lam" [.lambda none (.bvar 0)]

/-- `F(x)`, under the binder `x`. -/
def fxPattern : Pattern := .apply "F" [.bvar 0]

/-- `x`, under the binder `x`. -/
def xPattern : Pattern := .bvar 0

theorem lamF_reified : (reifiedObject? binderLanguage lamRule lamSpec [] lamFPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. F(x))`. -/
def lamF : Term (signatureOf binderLanguage) [] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [] lamFPattern T).get lamF_reified

theorem lamF_canonical : CanonicalObject lamF ∧ erase lamF = lamFPattern :=
  reifiedObject?_sound (Option.some_get lamF_reified).symm

theorem lamX_reified : (reifiedObject? binderLanguage lamRule lamSpec [] lamXPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. x)`. -/
def lamX : Term (signatureOf binderLanguage) [] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [] lamXPattern T).get lamX_reified

theorem lamX_canonical : CanonicalObject lamX ∧ erase lamX = lamXPattern :=
  reifiedObject?_sound (Option.some_get lamX_reified).symm

theorem fx_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] fxPattern T).isSome = true := by
  decide +kernel

/-- The open term `F(x)`, in the context `x : T`. -/
def fx : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] fxPattern T).get fx_reified

theorem fx_canonical : CanonicalObject fx ∧ erase fx = fxPattern :=
  reifiedObject?_sound (Option.some_get fx_reified).symm

theorem x_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] xPattern T).isSome = true := by
  decide +kernel

/-- The open term `x`, in the context `x : T`. -/
def varX : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] xPattern T).get x_reified

theorem x_canonical : CanonicalObject varX ∧ erase varX = xPattern :=
  reifiedObject?_sound (Option.some_get x_reified).symm

/-! ### `Lam(x. F(x)) ⟶ Lam(x. x)`, on both sides -/

/-- **The reference step**, by its witness: the congruence rule matches `M := F(x)` under the binder, its premise
steps the open term `F(x)` to `x` by the drop rule, and binds `M' := x` there. -/
theorem lamF_reference (relEnv : Engine.RelationEnv) :
    ReferenceStep.Fixed.Step relEnv binderLanguage lamFPattern lamXPattern := by
  have inner : ReferenceStep.Fixed.StepValid relEnv binderLanguage fxPattern (.rule 0 [("M", .bvar 0)] []) xPattern :=
    .rule (rule := dropRule) (final := [("M", .bvar 0)]) rfl (by decide +kernel) (.nil _) (by decide +kernel)
  have premise : ReferenceStep.Fixed.PremisesValid relEnv binderLanguage (ReferenceStep.captureSites lamRule)
      [("M", fxPattern)] lamRule.premises
      [.premiseStep (.rule 0 [("M", .bvar 0)] []) xPattern [("M'", xPattern)] [("M'", xPattern), ("M", fxPattern)]]
      [("M'", xPattern), ("M", fxPattern)] :=
    .cons (.step (source := .fvar "M") (target := .fvar "M'") (instantiated := fxPattern) rfl (by decide +kernel)
      inner (by decide +kernel) (by decide +kernel)) (.nil _)
  exact ⟨.rule 1 [("M", fxPattern)]
      [.premiseStep (.rule 0 [("M", .bvar 0)] []) xPattern [("M'", xPattern)] [("M'", xPattern), ("M", fxPattern)]],
    .rule (rule := lamRule) rfl (by decide +kernel) premise (by decide +kernel)⟩

/-- The drop rule's metavariable, at the context `x : T`: `M := x`. -/
def dropBodies : ContextualAssignment (signatureOf binderLanguage) (metaArities (language := binderLanguage)
    (binderLanguage.rewrites.get ⟨0, by decide⟩) dropSite.left.spec) [T] :=
  drop_spec ▸ fun j => match j with
    | ⟨0, _⟩ => varX
    | ⟨k + 1, bound⟩ => absurd (show k + 1 < 1 from bound) (by omega)

theorem drop_open_left :
    CanonicalObject (ContextualAssignment.instantiate dropBodies
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        dropSite.left.compiled.term) ∧
      erase (ContextualAssignment.instantiate dropBodies
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        dropSite.left.compiled.term) = fxPattern := by
  decide +kernel

theorem drop_open_right :
    CanonicalObject (ContextualAssignment.instantiate dropBodies
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm dropSite.left dropSite.right)) ∧
      erase (ContextualAssignment.instantiate dropBodies
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm dropSite.left dropSite.right)) = xPattern := by
  decide +kernel

/-- **The premise under the binder is derived by the drop rule read at the extended context**: in the context
`x : T`, the open claim `F(x) ⟶ x`, with `M := x` a contextual body there. -/
theorem body_holds : (presentation binderLanguage).Holds
    (claim (F := objectFrame (signatureOf binderLanguage)) (includeTerm (noMetas (signatureOf binderLanguage)) fx)
      (includeTerm (noMetas (signatureOf binderLanguage)) varX)) := by
  have holds : (presentation binderLanguage).Holds ((dropSite.inferenceAt [T]).conclusion.instantiate
      (G := objectFrame (signatureOf binderLanguage)) (liftBodies (noMetas (signatureOf binderLanguage)) dropBodies)) :=
    Presentation.Holds.rule (G := presentation binderLanguage) (B := objectFrame (signatureOf binderLanguage))
      (⟨(⟨0, by decide⟩, T), drop_reads⟩, [T]) (liftBodies (noMetas (signatureOf binderLanguage)) dropBodies)
      (fun premise member => by
        have inside : premise ∈ dropSite.inference.premises.map (extendAmbientJudgment [T]) := member
        rw [inference_premises_eq_nil (source := dropSite) rfl] at inside
        cases inside)
  have concluded := (conclusionAt_instance (noMetas (signatureOf binderLanguage)) dropSite [T] dropBodies).trans
    (claim_eq_of_heq rfl rfl
      (heq_of_canonical lamRule lamSpec rfl rfl drop_open_left.1 fx_canonical.1
        (drop_open_left.2.trans fx_canonical.2.symm))
      (heq_of_canonical lamRule lamSpec rfl rfl drop_open_right.1 x_canonical.1
        (drop_open_right.2.trans x_canonical.2.symm)))
  exact (congrArg (fun judgment => (presentation binderLanguage).Holds judgment) concluded).mp holds

/-- The congruence rule's metavariables, as closed bodies: `M := F(x)`, `M' := x`, each under its binder. -/
def lamBodies : Bodies (signatureOf binderLanguage) (metaArities (language := binderLanguage)
    (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec) :=
  lam_spec ▸ fun j => match j with
    | ⟨0, _⟩ => fx
    | ⟨1, _⟩ => varX
    | ⟨k + 2, bound⟩ => absurd (show k + 2 < 2 from bound) (by omega)

theorem lam_left :
    CanonicalObject (Mettapedia.OSLF.Binding.instantiate lamBodies lamSite.left.compiled.term) ∧
      erase (Mettapedia.OSLF.Binding.instantiate lamBodies lamSite.left.compiled.term) = lamFPattern := by
  decide +kernel

theorem lam_right :
    CanonicalObject (Mettapedia.OSLF.Binding.instantiate lamBodies (outputTerm lamSite.left lamSite.right)) ∧
      erase (Mettapedia.OSLF.Binding.instantiate lamBodies (outputTerm lamSite.left lamSite.right)) =
        lamXPattern := by
  decide +kernel

theorem lam_endpoints :
    (lamSite.premises ⟨0, by decide⟩).step.binders = [T] ∧ (lamSite.premises ⟨0, by decide⟩).step.resultType = T := by
  decide +kernel

theorem lam_source_instance :
    CanonicalObject (endpointInstance lamSite ⟨0, by decide⟩ lamBodies (by decide)
        (lamSite.premises ⟨0, by decide⟩).source) ∧
      erase (endpointInstance lamSite ⟨0, by decide⟩ lamBodies (by decide)
        (lamSite.premises ⟨0, by decide⟩).source) = fxPattern := by
  decide +kernel

theorem lam_target_instance :
    CanonicalObject (endpointInstance lamSite ⟨0, by decide⟩ lamBodies (by decide)
        (lamSite.premises ⟨0, by decide⟩).target) ∧
      erase (endpointInstance lamSite ⟨0, by decide⟩ lamBodies (by decide)
        (lamSite.premises ⟨0, by decide⟩).target) = xPattern := by
  decide +kernel

/-- The premise of the congruence rule at these bodies is the open claim `F(x) ⟶ x`, in the context `x : T`. -/
theorem lam_premise_claim : ((lamSite.premises ⟨0, by decide⟩).toClaim lamSite.left).instantiate
      (fun i => includeTerm (noMetas (signatureOf binderLanguage)) (lamBodies i)) =
    claim (F := objectFrame (signatureOf binderLanguage)) (includeTerm (noMetas (signatureOf binderLanguage)) fx)
      (includeTerm (noMetas (signatureOf binderLanguage)) varX) := by
  rw [premise_instance lamSite ⟨0, by decide⟩ lamBodies]
  exact claim_eq_of_heq lam_endpoints.1 lam_endpoints.2
    (heq_of_canonical lamRule lamSpec lam_endpoints.1 lam_endpoints.2 lam_source_instance.1 fx_canonical.1
      (lam_source_instance.2.trans fx_canonical.2.symm))
    (heq_of_canonical lamRule lamSpec lam_endpoints.1 lam_endpoints.2 lam_target_instance.1 x_canonical.1
      (lam_target_instance.2.trans x_canonical.2.symm))

/-- **The congruence rule derives `Lam(x. F(x)) ⟶ Lam(x. x)`**, from its premise under the binder, derived by the
drop rule read at the extended context. -/
theorem lamF_holds : (presentation binderLanguage).Holds (objectClaim lamF lamX) := by
  have leftIs : Mettapedia.OSLF.Binding.instantiate lamBodies lamSite.left.compiled.term = lamF :=
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      lamRule lamSpec lam_left.1 lamF_canonical.1 (lam_left.2.trans lamF_canonical.2.symm)
  have rightIs : Mettapedia.OSLF.Binding.instantiate lamBodies (outputTerm lamSite.left lamSite.right) = lamX :=
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      lamRule lamSpec lam_right.1 lamX_canonical.1 (lam_right.2.trans lamX_canonical.2.symm)
  have conclusion : lamSite.conclusion.instantiate
      (fun i => includeTerm (noMetas (signatureOf binderLanguage)) (lamBodies i)) = objectClaim lamF lamX :=
    congrArg₂ (claim (F := objectFrame (signatureOf binderLanguage)))
      ((instantiate_includeBodies _ lamBodies lamSite.left.compiled.term).trans (congrArg _ leftIs))
      ((instantiate_includeBodies _ lamBodies (outputTerm lamSite.left lamSite.right)).trans (congrArg _ rightIs))
  have holds := holds_closed (language := binderLanguage) ⟨(⟨1, by decide⟩, T), lam_reads⟩
    (fun i => includeTerm (noMetas (signatureOf binderLanguage)) (lamBodies i))
    (fun premise member => by
      have inside : premise ∈ lamSite.inference.premises := member
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
      obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by
        have bound : j.val < 1 := j.isLt
        show j.val = 0
        omega)
      exact (congrArg (fun judgment => (presentation binderLanguage).Holds judgment) lam_premise_claim).mpr
        body_holds)
  exact conclusion ▸ holds

/-- **Congruence under a binder, on both sides and on the transform step**: `Lam(x. F(x)) ⟶ Lam(x. x)` is a
reference step, the presentation derives the claim between the object terms, and the compiled transform step
answers it. -/
theorem lamF_step (relEnv : Engine.RelationEnv) :
    ReferenceStep.Fixed.Step relEnv binderLanguage (erase lamF) (erase lamX) ∧
      (presentation binderLanguage).Holds (objectClaim lamF lamX) ∧
      ((presentation binderLanguage).firings (label binderLanguage)).calls.leastModel (objectClaim lamF lamX) () := by
  rw [lamF_canonical.2, lamX_canonical.2]
  exact ⟨lamF_reference relEnv, lamF_holds, (transform_iff_holds binderLanguage _).mpr lamF_holds⟩


/-! ### Capture is refused -/

/-- `F(y)`, under the binder `x` at the ambient `y`. -/
def fyPattern : Pattern := .apply "F" [.bvar 1]

/-- `y`, under the binder `x` at the ambient `y`. -/
def yPattern : Pattern := .bvar 1

/-- `Lam(x. F(y))`, at the ambient `y`. -/
def lamFyPattern : Pattern := .apply "Lam" [.lambda none fyPattern]

/-- `Lam(x. y)`, at the ambient `y`. -/
def lamYPattern : Pattern := .apply "Lam" [.lambda none yPattern]

/-- `F(y)` steps only to `y`. -/
theorem fy_steps {relEnv : Engine.RelationEnv} {witness : ReferenceStep.Witness} {q : Pattern}
    (valid : ReferenceStep.Fixed.StepValid relEnv binderLanguage fyPattern witness q) : q = yPattern := by
  cases valid with
  | @rule _ _ index rule initial final witnesses found matched premises reduced =>
      have member := List.mem_of_getElem? found
      simp only [binderLanguage, LanguageDef.Source.ofRows, List.mem_cons, List.not_mem_nil, or_false] at member
      rw [ReferenceStep.Inputs.left_literal] at matched
      rcases member with rfl | rfl | rfl
      · have only : ReferenceStep.matchRule dropRule fyPattern = [[("M", yPattern)]] := by decide +kernel
        rw [only, List.mem_singleton] at matched
        subst matched
        cases premises
        have computed : ReferenceStep.ruleReduct? dropRule [("M", yPattern)] = some yPattern := by decide +kernel
        exact Option.some.inj (reduced.symm.trans computed)
      · have none : ReferenceStep.matchRule lamRule fyPattern = [] := by decide +kernel
        rw [none] at matched
        cases matched
      · have none : ReferenceStep.matchRule pairRule fyPattern = [] := by decide +kernel
        rw [none] at matched
        cases matched

/-- **Capture is refused on the reference side.** At the ambient `y`, `Lam(x. F(y))` steps to `Lam(x. y)` and to
nothing else; in particular not to `Lam(x. x)`, which would capture `y` by the binder. -/
theorem lamFy_reference (relEnv : Engine.RelationEnv) (p : Pattern) :
    ReferenceStep.Fixed.Step relEnv binderLanguage lamFyPattern p ↔ p = lamYPattern := by
  constructor
  · rintro ⟨witness, valid⟩
    cases valid with
    | @rule _ _ index rule initial final witnesses found matched premises reduced =>
        have member := List.mem_of_getElem? found
        simp only [binderLanguage, LanguageDef.Source.ofRows, List.mem_cons, List.not_mem_nil, or_false] at member
        rw [ReferenceStep.Inputs.left_literal] at matched
        rcases member with rfl | rfl | rfl
        · have none : ReferenceStep.matchRule dropRule lamFyPattern = [] := by decide +kernel
          rw [none] at matched
          cases matched
        · have only : ReferenceStep.matchRule lamRule lamFyPattern = [[("M", fyPattern)]] := by decide +kernel
          rw [only, List.mem_singleton] at matched
          subst matched
          cases premises with
          | cons head rest =>
              cases head with
              | base isBase _ => simp [ReferenceStep.isBase] at isBase
              | @step _ _ matched' result _ src tgt instantiated candidate subWitness endpoints moved stepped hit
                  merged =>
                  simp only [ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
                  obtain ⟨rfl, rfl⟩ := endpoints
                  have computed : ReferenceStep.applyBindingsMoved? (ReferenceStep.captureSites lamRule)
                      [("M", fyPattern)]
                      (ReferenceStep.stepDepth (ReferenceStep.captureSites lamRule)
                        (.scopedStep ⟨[T], T, .fvar "M", .fvar "M'"⟩)) (.fvar "M") = some fyPattern := by
                    decide +kernel
                  obtain rfl : fyPattern = instantiated := Option.some.inj (computed.symm.trans moved)
                  obtain rfl := fy_steps stepped
                  have bound : Match.matchPattern (.fvar "M'") yPattern = [[("M'", yPattern)]] := by decide +kernel
                  simp only [ReferenceStep.Inputs.outputs, bound, List.mem_singleton] at hit
                  subst hit
                  have joined : Match.mergeBindings [("M", fyPattern)] [("M'", yPattern)] =
                      some [("M'", yPattern), ("M", fyPattern)] := by decide +kernel
                  obtain rfl := Option.some.inj (joined.symm.trans merged)
                  cases rest
                  have computedReduct : ReferenceStep.ruleReduct? lamRule [("M'", yPattern), ("M", fyPattern)] =
                      some lamYPattern := by decide +kernel
                  exact (Option.some.inj (reduced.symm.trans computedReduct))
        · have none : ReferenceStep.matchRule pairRule lamFyPattern = [] := by decide +kernel
          rw [none] at matched
          cases matched
  · rintro rfl
    have inner : ReferenceStep.Fixed.StepValid relEnv binderLanguage fyPattern (.rule 0 [("M", yPattern)] []) yPattern :=
      .rule (rule := dropRule) (final := [("M", yPattern)]) rfl (by decide +kernel) (.nil _) (by decide +kernel)
    have premise : ReferenceStep.Fixed.PremisesValid relEnv binderLanguage (ReferenceStep.captureSites lamRule)
        [("M", fyPattern)] lamRule.premises
        [.premiseStep (.rule 0 [("M", yPattern)] []) yPattern [("M'", yPattern)]
          [("M'", yPattern), ("M", fyPattern)]]
        [("M'", yPattern), ("M", fyPattern)] :=
      .cons (.step (source := .fvar "M") (target := .fvar "M'") (instantiated := fyPattern) rfl (by decide +kernel)
        inner (by decide +kernel) (by decide +kernel)) (.nil _)
    exact ⟨.rule 1 [("M", fyPattern)]
        [.premiseStep (.rule 0 [("M", yPattern)] []) yPattern [("M'", yPattern)]
          [("M'", yPattern), ("M", fyPattern)]],
      .rule (rule := lamRule) rfl (by decide +kernel) premise (by decide +kernel)⟩

/-! ### A non-fresh opening is refused -/

/-- `G(x, y)`, under the binder `x` at the ambient `y`. -/
def gxyPattern : Pattern := .apply "G" [.bvar 0, .bvar 1]

/-- `G(y, y)`: `G(x, y)` with `x` identified with `y`. -/
def gyyPattern : Pattern := .apply "G" [.bvar 1, .bvar 1]

/-- `C`. -/
def cPattern : Pattern := .apply "C" []

/-- `Lam(x. G(x, y))`, at the ambient `y`. -/
def lamGxyPattern : Pattern := .apply "Lam" [.lambda none gxyPattern]

/-- `Lam(x. G(y, y))`, at the ambient `y`. -/
def lamGyyPattern : Pattern := .apply "Lam" [.lambda none gyyPattern]

/-- `Lam(x. C)`. -/
def lamCPattern : Pattern := .apply "Lam" [.lambda none cPattern]

theorem gxy_unmatched : ∀ rule ∈ binderLanguage.rewrites, ReferenceStep.matchRule rule gxyPattern = [] := by
  decide +kernel

/-- **A non-fresh opening is refused on the reference side.** At the ambient `y`, the body `G(x, y)` of
`Lam(x. G(x, y))` opens `x` fresh, distinct from `y`, so the rule `G(M, M) ⟶ C` does not apply to it and
`Lam(x. G(x, y))` does not step; identifying `x` with `y`, `Lam(x. G(y, y))` steps to `Lam(x. C)`. -/
theorem lamGxy_reference (relEnv : Engine.RelationEnv) :
    (∀ p, ¬ ReferenceStep.Fixed.Step relEnv binderLanguage lamGxyPattern p) ∧
      ReferenceStep.Fixed.Step relEnv binderLanguage lamGyyPattern lamCPattern := by
  constructor
  · rintro p ⟨witness, valid⟩
    cases valid with
    | @rule _ _ index rule initial final witnesses found matched premises reduced =>
        have member := List.mem_of_getElem? found
        simp only [binderLanguage, LanguageDef.Source.ofRows, List.mem_cons, List.not_mem_nil, or_false] at member
        rw [ReferenceStep.Inputs.left_literal] at matched
        rcases member with rfl | rfl | rfl
        · have none : ReferenceStep.matchRule dropRule lamGxyPattern = [] := by decide +kernel
          rw [none] at matched
          cases matched
        · have only : ReferenceStep.matchRule lamRule lamGxyPattern = [[("M", gxyPattern)]] := by decide +kernel
          rw [only, List.mem_singleton] at matched
          subst matched
          cases premises with
          | cons head rest =>
              cases head with
              | base isBase _ => simp [ReferenceStep.isBase] at isBase
              | @step _ _ matched' result _ src tgt instantiated candidate subWitness endpoints moved stepped _ _ =>
                  simp only [ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
                  obtain ⟨rfl, rfl⟩ := endpoints
                  have computed : ReferenceStep.applyBindingsMoved? (ReferenceStep.captureSites lamRule)
                      [("M", gxyPattern)]
                      (ReferenceStep.stepDepth (ReferenceStep.captureSites lamRule)
                        (.scopedStep ⟨[T], T, .fvar "M", .fvar "M'"⟩)) (.fvar "M") = some gxyPattern := by
                    decide +kernel
                  obtain rfl : gxyPattern = instantiated := Option.some.inj (computed.symm.trans moved)
                  exact stuck_of_unmatched_in gxy_unmatched _ _ stepped
        · have none : ReferenceStep.matchRule pairRule lamGxyPattern = [] := by decide +kernel
          rw [none] at matched
          cases matched
  · have inner : ReferenceStep.Fixed.StepValid relEnv binderLanguage gyyPattern (.rule 2 [("M", yPattern)] []) cPattern :=
      .rule (rule := pairRule) (final := [("M", yPattern)]) rfl (by decide +kernel) (.nil _) (by decide +kernel)
    have premise : ReferenceStep.Fixed.PremisesValid relEnv binderLanguage (ReferenceStep.captureSites lamRule)
        [("M", gyyPattern)] lamRule.premises
        [.premiseStep (.rule 2 [("M", yPattern)] []) cPattern [("M'", cPattern)]
          [("M'", cPattern), ("M", gyyPattern)]]
        [("M'", cPattern), ("M", gyyPattern)] :=
      .cons (.step (source := .fvar "M") (target := .fvar "M'") (instantiated := gyyPattern) rfl (by decide +kernel)
        inner (by decide +kernel) (by decide +kernel)) (.nil _)
    exact ⟨.rule 1 [("M", gyyPattern)]
        [.premiseStep (.rule 2 [("M", yPattern)] []) cPattern [("M'", cPattern)]
          [("M'", cPattern), ("M", gyyPattern)]],
      .rule (rule := lamRule) rfl (by decide +kernel) premise (by decide +kernel)⟩

/-! ### The typed side at the ambient `y`, by inversion of derivations -/

section TypedControls

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct? instantiateAt? instantiateAt?_congr AgreeOn)
open Mettapedia.GSLT.Compilation.ScopedStepInference (premiseOperand)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (toListSchema)

/-- The rules of the language. -/
theorem binder_rules (n : Fin binderLanguage.rewrites.length) :
    n = ⟨0, by decide⟩ ∨ n = ⟨1, by decide⟩ ∨ n = ⟨2, by decide⟩ := by
  obtain ⟨value, bound⟩ := n
  have small : value < 3 := bound
  have cases : value = 0 ∨ value = 1 ∨ value = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The step premise of the congruence rule, as read: `[x] ⊢ M ⟶ M'`. -/
theorem lam_step : (lamSite.premises ⟨0, by decide⟩).step = ⟨[T], T, .fvar "M", .fvar "M'"⟩ := by
  have found := (lamSite.premises ⟨0, by decide⟩).found
  exact Premise.scopedStep.inj (Option.some.inj (found.symm.trans
    (rfl : (binderLanguage.rewrites.get ⟨1, by decide⟩).premises[0]? =
      some (.scopedStep ⟨[T], T, .fvar "M", .fvar "M'"⟩))))

theorem lamFy_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] lamFyPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. F(y))`, at the ambient `y`. -/
def lamFy : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] lamFyPattern T).get lamFy_reified

theorem lamFy_canonical : CanonicalObject lamFy ∧ erase lamFy = lamFyPattern :=
  reifiedObject?_sound (Option.some_get lamFy_reified).symm

theorem lamXy_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] lamXPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. x)`, at the ambient `y`. -/
def lamXy : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] lamXPattern T).get lamXy_reified

theorem lamXy_canonical : CanonicalObject lamXy ∧ erase lamXy = lamXPattern :=
  reifiedObject?_sound (Option.some_get lamXy_reified).symm

theorem lamGxy_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] lamGxyPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. G(x, y))`, at the ambient `y`. -/
def lamGxy : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] lamGxyPattern T).get lamGxy_reified

theorem lamGxy_canonical : CanonicalObject lamGxy ∧ erase lamGxy = lamGxyPattern :=
  reifiedObject?_sound (Option.some_get lamGxy_reified).symm

/-- **The congruence rule's reduct is its premise's target under the binder**, at every assignment and ambient
context: the right side `Lam(x. M')` reads `M'` exactly as the premise's target does. -/
theorem lam_link (raw : ScopedRuleMatching.Assignment) (ambient : Nat) :
    reduct? (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec ambient raw =
      (instantiateAt? (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec ambient (.premise 0 0 1) [] 1 raw
        (.fvar "M'")).map (fun body => .apply "Lam" [.lambda none body]) := by
  rw [lam_spec]
  have rightArguments : RuleBinding.arguments? lamRule lamSpec "M'" .right [0, 0] = some [.bvar 0] := by
    decide +kernel
  have premiseArguments : RuleBinding.arguments? lamRule lamSpec "M'" (.premise 0 0 1) [] = some [.bvar 0] := by
    decide +kernel
  show instantiateAt? lamRule lamSpec ambient .right [] 0 raw (.apply "Lam" [.lambda none (.fvar "M'")]) =
    (instantiateAt? lamRule lamSpec ambient (.premise 0 0 1) [] 1 raw (.fvar "M'")).map
      (fun body => .apply "Lam" [.lambda none body])
  simp only [instantiateAt?, ScopedRuleMatching.instantiateWith?, ScopedRuleMatching.instantiateArgsWith?,
    List.nil_append, List.cons_append, Nat.zero_add, rightArguments, premiseArguments]
  cases ScopedRuleMatching.lookup raw "M'" with
  | none => rfl
  | some value =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases RuleBinding.instantiateValue? value ambient 1 [.bvar 0] <;> rfl

/-- **A non-fresh opening is refused on the typed side.** At the ambient `y`, the presentation derives no claim
from `Lam(x. G(x, y))`: the congruence rule's premise would derive a claim from the body `G(x, y)`, opened at a fresh
`x`, and no rule concludes one, `G(M, M) ⟶ C` least of all. -/
theorem lamGxy_typed (t : Term (signatureOf binderLanguage) [T] T) :
    ¬ (presentation binderLanguage).Holds (claim (F := objectFrame (signatureOf binderLanguage))
      (includeTerm (noMetas (signatureOf binderLanguage)) lamGxy)
      (includeTerm (noMetas (signatureOf binderLanguage)) t)) := by
  intro holds
  obtain ⟨n, source, read, bodies, leftIs, -, premises⟩ := holds_inversion holds
  obtain ⟨raw, hit, captured⟩ := raw_match_at read bodies
  rw [leftIs, lamGxy_canonical.2] at hit
  rcases binder_rules n with rfl | rfl | rfl
  · obtain rfl : source = dropSite := Option.some.inj (read.symm.trans (Option.some_get drop_reads).symm)
    have none : matchRuleAt (binderLanguage.rewrites.get ⟨0, by decide⟩) dropSite.left.spec [T].length
        lamGxyPattern = [] := by decide +kernel
    rw [none] at hit
    cases hit
  · obtain rfl : source = lamSite := Option.some.inj (read.symm.trans (Option.some_get lam_reads).symm)
    have sourceIs : erase (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).source))) = gxyPattern := by
      apply Option.some.inj
      rw [← endpoint_at ⟨0, by decide⟩ bodies (by decide) (lamSite.premises ⟨0, by decide⟩).source]
      have names : ((if (0 : Nat) = 0 then (lamSite.premises ⟨0, by decide⟩).step.source
          else (lamSite.premises ⟨0, by decide⟩).step.target).eraseBinderMetadata).freeFvarNames = ["M"] := by
        decide +kernel
      have agree : AgreeOn (totalAssignment (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec bodies)
          raw ((if (0 : Nat) = 0 then (lamSite.premises ⟨0, by decide⟩).step.source
            else (lamSite.premises ⟨0, by decide⟩).step.target).eraseBinderMetadata).freeFvarNames := by
        rw [names]
        intro name member
        rw [List.mem_singleton] at member
        subst member
        exact (lookup_of_captures captured (by decide +kernel)).symm
      have fact : ∀ r ∈ matchRuleAt (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec [T].length
          lamGxyPattern,
          instantiateAt? (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec [T].length (.premise 0 0 0) []
            (lamSite.premises ⟨0, by decide⟩).step.binders.length r
            ((if (0 : Nat) = 0 then (lamSite.premises ⟨0, by decide⟩).step.source
              else (lamSite.premises ⟨0, by decide⟩).step.target).eraseBinderMetadata) = some gxyPattern := by
        decide +kernel
      exact (instantiateAt?_congr _ _ _ _ _ _ _ raw _ agree).trans (fact raw hit)
    obtain ⟨n', source', read', bodies', leftIs', -, -⟩ := holds_inversion (premises ⟨0, by decide⟩)
    obtain ⟨raw', hit', -⟩ := raw_match_at read' bodies'
    rw [leftIs', sourceIs] at hit'
    rcases binder_rules n' with rfl | rfl | rfl
    · have spec' : source'.left.spec = dropSpec := Option.some.inj (source'.left.attached.symm.trans rfl)
      rw [spec'] at hit'
      have none : matchRuleAt (binderLanguage.rewrites.get ⟨0, by decide⟩) dropSpec
          ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length gxyPattern = [] := by decide +kernel
      rw [none] at hit'
      cases hit'
    · have spec' : source'.left.spec = lamSpec := Option.some.inj (source'.left.attached.symm.trans rfl)
      rw [spec'] at hit'
      have none : matchRuleAt (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSpec
          ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length gxyPattern = [] := by decide +kernel
      rw [none] at hit'
      cases hit'
    · have spec' : source'.left.spec = pairSpec := Option.some.inj (source'.left.attached.symm.trans rfl)
      rw [spec'] at hit'
      have none : matchRuleAt (binderLanguage.rewrites.get ⟨2, by decide⟩) pairSpec
          ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length gxyPattern = [] := by decide +kernel
      rw [none] at hit'
      cases hit'
  · obtain rfl : source = pairSite := Option.some.inj (read.symm.trans (Option.some_get pair_reads).symm)
    have none : matchRuleAt (binderLanguage.rewrites.get ⟨2, by decide⟩) pairSite.left.spec [T].length
        lamGxyPattern = [] := by decide +kernel
    rw [none] at hit
    cases hit

theorem innerDrop_reads :
    (Authored.read binderLanguage ⟨0, by decide⟩ (lamSite.premises ⟨0, by decide⟩).step.resultType).isSome = true := by
  decide +kernel

/-- **Capture is refused on the typed side.** At the ambient `y`, the presentation does not derive
`Lam(x. F(y)) ⟶ Lam(x. x)`: only the congruence rule concludes a claim from `Lam(x. F(y))`, its premise would derive
`F(y) ⟶ x` in the context `x, y`, and the only rule concluding a claim from `F(y)` there, the drop rule, concludes
`F(y) ⟶ y`. -/
theorem lamFy_typed : ¬ (presentation binderLanguage).Holds (claim (F := objectFrame (signatureOf binderLanguage))
      (includeTerm (noMetas (signatureOf binderLanguage)) lamFy)
      (includeTerm (noMetas (signatureOf binderLanguage)) lamXy)) := by
  intro holds
  obtain ⟨n, source, read, bodies, leftIs, rightIs, premises⟩ := holds_inversion holds
  obtain ⟨raw, hit, captured⟩ := raw_match_at read bodies
  rw [leftIs, lamFy_canonical.2] at hit
  rcases binder_rules n with rfl | rfl | rfl
  · obtain rfl : source = dropSite := Option.some.inj (read.symm.trans (Option.some_get drop_reads).symm)
    have none : matchRuleAt (binderLanguage.rewrites.get ⟨0, by decide⟩) dropSite.left.spec [T].length
        lamFyPattern = [] := by decide +kernel
    rw [none] at hit
    cases hit
  · obtain rfl : source = lamSite := Option.some.inj (read.symm.trans (Option.some_get lam_reads).symm)
    -- The premise's target erases to `x`, the body of the claimed target.
    have targetIs : erase (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).target))) = xPattern := by
      have reduced := reduct?_totalAssignment_at (source := lamSite) (by decide +kernel) bodies
      have rightErase : erase (ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
          (fun _ position => .var (injPrefix [] position)) (outputTerm lamSite.left lamSite.right)) = lamXPattern := by
        rw [rightIs]
        exact lamXy_canonical.2
      have endpoint := endpoint_at ⟨0, by decide⟩ bodies (by decide) (lamSite.premises ⟨0, by decide⟩).target
      have key : instantiateAt? (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec [T].length
          (.premise 0 0 1) [] 1 (totalAssignment (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec bodies)
          (.fvar "M'") = some (erase (ContextualAssignment.instantiate bodies
            (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
              (lamSite.premises ⟨0, by decide⟩).step.binders position))
            (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
              (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
            (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
              (lamSite.premises ⟨0, by decide⟩).target)))) := by
        rw [← endpoint, lam_step]
        rfl
      have mapped := (lam_link _ [T].length).symm.trans (reduced.trans (congrArg some rightErase))
      rw [key, Option.map_some, Option.some.injEq] at mapped
      simp only [lamXPattern, Pattern.apply.injEq, List.cons.injEq, Pattern.lambda.injEq, and_true, true_and]
        at mapped
      exact mapped
    -- The premise's source erases to `F(y)`, the body of the claimed source.
    have sourceIs : erase (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).source))) = fyPattern := by
      apply Option.some.inj
      rw [← endpoint_at ⟨0, by decide⟩ bodies (by decide) (lamSite.premises ⟨0, by decide⟩).source]
      have names : ((if (0 : Nat) = 0 then (lamSite.premises ⟨0, by decide⟩).step.source
          else (lamSite.premises ⟨0, by decide⟩).step.target).eraseBinderMetadata).freeFvarNames = ["M"] := by
        decide +kernel
      have agree : AgreeOn (totalAssignment (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec bodies)
          raw ((if (0 : Nat) = 0 then (lamSite.premises ⟨0, by decide⟩).step.source
            else (lamSite.premises ⟨0, by decide⟩).step.target).eraseBinderMetadata).freeFvarNames := by
        rw [names]
        intro name member
        rw [List.mem_singleton] at member
        subst member
        exact (lookup_of_captures captured (by decide +kernel)).symm
      have fact : ∀ r ∈ matchRuleAt (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec [T].length
          lamFyPattern,
          instantiateAt? (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec [T].length (.premise 0 0 0) []
            (lamSite.premises ⟨0, by decide⟩).step.binders.length r
            ((if (0 : Nat) = 0 then (lamSite.premises ⟨0, by decide⟩).step.source
              else (lamSite.premises ⟨0, by decide⟩).step.target).eraseBinderMetadata) = some fyPattern := by
        decide +kernel
      exact (instantiateAt?_congr _ _ _ _ _ _ _ raw _ agree).trans (fact raw hit)
    -- The premise is concluded by a rule; only the drop rule matches `F(y)`, and it concludes `F(y) ⟶ y`.
    obtain ⟨n', source', read', bodies', leftIs', rightIs', -⟩ := holds_inversion (premises ⟨0, by decide⟩)
    obtain ⟨raw', hit', captured'⟩ := raw_match_at read' bodies'
    rw [leftIs', sourceIs] at hit'
    rcases binder_rules n' with rfl | rfl | rfl
    · obtain rfl : source' = (Authored.read binderLanguage ⟨0, by decide⟩
          (lamSite.premises ⟨0, by decide⟩).step.resultType).get innerDrop_reads :=
        Option.some.inj (read'.symm.trans (Option.some_get innerDrop_reads).symm)
      have reduced' := reduct?_totalAssignment_at (by decide +kernel) bodies'
      rw [rightIs', targetIs] at reduced'
      have names : (binderLanguage.rewrites.get ⟨0, by decide⟩).right.freeFvarNames = ["M"] := by decide +kernel
      have agree : AgreeOn (totalAssignment (binderLanguage.rewrites.get ⟨0, by decide⟩)
          ((Authored.read binderLanguage ⟨0, by decide⟩
            (lamSite.premises ⟨0, by decide⟩).step.resultType).get innerDrop_reads).left.spec bodies')
          raw' (binderLanguage.rewrites.get ⟨0, by decide⟩).right.freeFvarNames := by
        rw [names]
        intro name member
        rw [List.mem_singleton] at member
        subst member
        exact (lookup_of_captures captured' (by decide +kernel)).symm
      have same : reduct? (binderLanguage.rewrites.get ⟨0, by decide⟩)
          ((Authored.read binderLanguage ⟨0, by decide⟩
            (lamSite.premises ⟨0, by decide⟩).step.resultType).get innerDrop_reads).left.spec
          ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length
          (totalAssignment (binderLanguage.rewrites.get ⟨0, by decide⟩)
            ((Authored.read binderLanguage ⟨0, by decide⟩
              (lamSite.premises ⟨0, by decide⟩).step.resultType).get innerDrop_reads).left.spec bodies') =
          reduct? (binderLanguage.rewrites.get ⟨0, by decide⟩)
            ((Authored.read binderLanguage ⟨0, by decide⟩
              (lamSite.premises ⟨0, by decide⟩).step.resultType).get innerDrop_reads).left.spec
            ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length raw' :=
        instantiateAt?_congr _ _ _ _ _ _ _ _ _ agree
      have fact : ∀ r ∈ matchRuleAt (binderLanguage.rewrites.get ⟨0, by decide⟩)
          ((Authored.read binderLanguage ⟨0, by decide⟩
            (lamSite.premises ⟨0, by decide⟩).step.resultType).get innerDrop_reads).left.spec
          ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length fyPattern,
          reduct? (binderLanguage.rewrites.get ⟨0, by decide⟩)
            ((Authored.read binderLanguage ⟨0, by decide⟩
              (lamSite.premises ⟨0, by decide⟩).step.resultType).get innerDrop_reads).left.spec
            ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length r = some yPattern := by
        decide +kernel
      have clash := (fact raw' hit').symm.trans (same.symm.trans reduced')
      exact absurd (Option.some.inj clash) (by decide)
    · have spec' : source'.left.spec = lamSpec := Option.some.inj (source'.left.attached.symm.trans rfl)
      rw [spec'] at hit'
      have none : matchRuleAt (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSpec
          ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length fyPattern = [] := by decide +kernel
      rw [none] at hit'
      cases hit'
    · have spec' : source'.left.spec = pairSpec := Option.some.inj (source'.left.attached.symm.trans rfl)
      rw [spec'] at hit'
      have none : matchRuleAt (binderLanguage.rewrites.get ⟨2, by decide⟩) pairSpec
          ((lamSite.premises ⟨0, by decide⟩).step.binders ++ [T]).length fyPattern = [] := by decide +kernel
      rw [none] at hit'
      cases hit'
  · obtain rfl : source = pairSite := Option.some.inj (read.symm.trans (Option.some_get pair_reads).symm)
    have none : matchRuleAt (binderLanguage.rewrites.get ⟨2, by decide⟩) pairSite.left.spec [T].length
        lamFyPattern = [] := by decide +kernel
    rw [none] at hit
    cases hit

end TypedControls

/-! ### The typed side at the ambient `y`: the steps that are derived -/

section TypedSteps

open Mettapedia.GSLT.Compilation.ScopedStepInference (premiseOperand)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (toListSchema)

theorem fyObj_reified : (reifiedObject? binderLanguage lamRule lamSpec [T, T] fyPattern T).isSome = true := by
  decide +kernel

/-- The open term `F(y)`, in the context `x, y`. -/
def fyObj : Term (signatureOf binderLanguage) [T, T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T, T] fyPattern T).get fyObj_reified

theorem fyObj_canonical : CanonicalObject fyObj ∧ erase fyObj = fyPattern :=
  reifiedObject?_sound (Option.some_get fyObj_reified).symm

theorem yObj_reified : (reifiedObject? binderLanguage lamRule lamSpec [T, T] yPattern T).isSome = true := by
  decide +kernel

/-- The open term `y`, in the context `x, y`. -/
def yObj : Term (signatureOf binderLanguage) [T, T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T, T] yPattern T).get yObj_reified

theorem yObj_canonical : CanonicalObject yObj ∧ erase yObj = yPattern :=
  reifiedObject?_sound (Option.some_get yObj_reified).symm

theorem gyyObj_reified : (reifiedObject? binderLanguage lamRule lamSpec [T, T] gyyPattern T).isSome = true := by
  decide +kernel

/-- The open term `G(y, y)`, in the context `x, y`. -/
def gyyObj : Term (signatureOf binderLanguage) [T, T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T, T] gyyPattern T).get gyyObj_reified

theorem gyyObj_canonical : CanonicalObject gyyObj ∧ erase gyyObj = gyyPattern :=
  reifiedObject?_sound (Option.some_get gyyObj_reified).symm

theorem cObj_reified : (reifiedObject? binderLanguage lamRule lamSpec [T, T] cPattern T).isSome = true := by
  decide +kernel

/-- The term `C`, in the context `x, y`. -/
def cObj : Term (signatureOf binderLanguage) [T, T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T, T] cPattern T).get cObj_reified

theorem cObj_canonical : CanonicalObject cObj ∧ erase cObj = cPattern :=
  reifiedObject?_sound (Option.some_get cObj_reified).symm

theorem lamYy_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] lamYPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. y)`, at the ambient `y`. -/
def lamYy : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] lamYPattern T).get lamYy_reified

theorem lamYy_canonical : CanonicalObject lamYy ∧ erase lamYy = lamYPattern :=
  reifiedObject?_sound (Option.some_get lamYy_reified).symm

theorem lamGyy_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] lamGyyPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. G(y, y))`, at the ambient `y`. -/
def lamGyy : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] lamGyyPattern T).get lamGyy_reified

theorem lamGyy_canonical : CanonicalObject lamGyy ∧ erase lamGyy = lamGyyPattern :=
  reifiedObject?_sound (Option.some_get lamGyy_reified).symm

theorem lamCy_reified : (reifiedObject? binderLanguage lamRule lamSpec [T] lamCPattern T).isSome = true := by
  decide +kernel

/-- The object term `Lam(x. C)`, at the ambient `y`. -/
def lamCy : Term (signatureOf binderLanguage) [T] T :=
  (reifiedObject? binderLanguage lamRule lamSpec [T] lamCPattern T).get lamCy_reified

theorem lamCy_canonical : CanonicalObject lamCy ∧ erase lamCy = lamCPattern :=
  reifiedObject?_sound (Option.some_get lamCy_reified).symm

theorem pair_spec : pairSite.left.spec = pairSpec := Option.some.inj pairSite.left.attached.symm

/-- The context of the congruence rule's premise at the ambient `y` is `x, y`. -/
theorem lam_premise_context : (lamSite.premises ⟨0, by decide⟩).step.binders ++ [T] = [T, T] := by decide +kernel

/-- The drop rule's metavariable in the context `x, y`: `M := y`. -/
def dropBodiesY : ContextualAssignment (signatureOf binderLanguage) (metaArities (language := binderLanguage)
    (binderLanguage.rewrites.get ⟨0, by decide⟩) dropSite.left.spec) [T, T] :=
  drop_spec ▸ fun j => match j with
    | ⟨0, _⟩ => yObj
    | ⟨k + 1, bound⟩ => absurd (show k + 1 < 1 from bound) (by omega)

theorem dropY_left :
    CanonicalObject (ContextualAssignment.instantiate dropBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        dropSite.left.compiled.term) ∧
      erase (ContextualAssignment.instantiate dropBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        dropSite.left.compiled.term) = fyPattern := by
  decide +kernel

theorem dropY_right :
    CanonicalObject (ContextualAssignment.instantiate dropBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm dropSite.left dropSite.right)) ∧
      erase (ContextualAssignment.instantiate dropBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm dropSite.left dropSite.right)) = yPattern := by
  decide +kernel

/-- **`F(y) ⟶ y` in the context `x, y`**, by the drop rule read at that context. -/
theorem fy_holds : (presentation binderLanguage).Holds
    (claim (F := objectFrame (signatureOf binderLanguage)) (includeTerm (noMetas (signatureOf binderLanguage)) fyObj)
      (includeTerm (noMetas (signatureOf binderLanguage)) yObj)) := by
  have holds : (presentation binderLanguage).Holds ((dropSite.inferenceAt [T, T]).conclusion.instantiate
      (G := objectFrame (signatureOf binderLanguage))
      (liftBodies (noMetas (signatureOf binderLanguage)) dropBodiesY)) :=
    Presentation.Holds.rule (G := presentation binderLanguage) (B := objectFrame (signatureOf binderLanguage))
      (⟨(⟨0, by decide⟩, T), drop_reads⟩, [T, T]) (liftBodies (noMetas (signatureOf binderLanguage)) dropBodiesY)
      (fun premise member => by
        have inside : premise ∈ dropSite.inference.premises.map (extendAmbientJudgment [T, T]) := member
        rw [inference_premises_eq_nil (source := dropSite) rfl] at inside
        cases inside)
  have concluded := (conclusionAt_instance (noMetas (signatureOf binderLanguage)) dropSite [T, T] dropBodiesY).trans
    (claim_eq_of_heq rfl rfl
      (heq_of_canonical lamRule lamSpec rfl rfl dropY_left.1 fyObj_canonical.1
        (dropY_left.2.trans fyObj_canonical.2.symm))
      (heq_of_canonical lamRule lamSpec rfl rfl dropY_right.1 yObj_canonical.1
        (dropY_right.2.trans yObj_canonical.2.symm)))
  exact (congrArg (fun judgment => (presentation binderLanguage).Holds judgment) concluded).mp holds

/-- The pair rule's metavariable in the context `x, y`: `M := y`. -/
def pairBodiesY : ContextualAssignment (signatureOf binderLanguage) (metaArities (language := binderLanguage)
    (binderLanguage.rewrites.get ⟨2, by decide⟩) pairSite.left.spec) [T, T] :=
  pair_spec ▸ fun j => match j with
    | ⟨0, _⟩ => yObj
    | ⟨k + 1, bound⟩ => absurd (show k + 1 < 1 from bound) (by omega)

theorem pairY_left :
    CanonicalObject (ContextualAssignment.instantiate pairBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        pairSite.left.compiled.term) ∧
      erase (ContextualAssignment.instantiate pairBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        pairSite.left.compiled.term) = gyyPattern := by
  decide +kernel

theorem pairY_right :
    CanonicalObject (ContextualAssignment.instantiate pairBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm pairSite.left pairSite.right)) ∧
      erase (ContextualAssignment.instantiate pairBodiesY
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm pairSite.left pairSite.right)) = cPattern := by
  decide +kernel

/-- **`G(y, y) ⟶ C` in the context `x, y`**, by the pair rule read at that context: identifying `x` with `y`
in `G(x, y)` makes the pair rule apply. -/
theorem gyy_holds : (presentation binderLanguage).Holds
    (claim (F := objectFrame (signatureOf binderLanguage)) (includeTerm (noMetas (signatureOf binderLanguage)) gyyObj)
      (includeTerm (noMetas (signatureOf binderLanguage)) cObj)) := by
  have holds : (presentation binderLanguage).Holds ((pairSite.inferenceAt [T, T]).conclusion.instantiate
      (G := objectFrame (signatureOf binderLanguage))
      (liftBodies (noMetas (signatureOf binderLanguage)) pairBodiesY)) :=
    Presentation.Holds.rule (G := presentation binderLanguage) (B := objectFrame (signatureOf binderLanguage))
      (⟨(⟨2, by decide⟩, T), pair_reads⟩, [T, T]) (liftBodies (noMetas (signatureOf binderLanguage)) pairBodiesY)
      (fun premise member => by
        have inside : premise ∈ pairSite.inference.premises.map (extendAmbientJudgment [T, T]) := member
        rw [inference_premises_eq_nil (source := pairSite) rfl] at inside
        cases inside)
  have concluded := (conclusionAt_instance (noMetas (signatureOf binderLanguage)) pairSite [T, T] pairBodiesY).trans
    (claim_eq_of_heq rfl rfl
      (heq_of_canonical lamRule lamSpec rfl rfl pairY_left.1 gyyObj_canonical.1
        (pairY_left.2.trans gyyObj_canonical.2.symm))
      (heq_of_canonical lamRule lamSpec rfl rfl pairY_right.1 cObj_canonical.1
        (pairY_right.2.trans cObj_canonical.2.symm)))
  exact (congrArg (fun judgment => (presentation binderLanguage).Holds judgment) concluded).mp holds

/-- The congruence rule's metavariables at the ambient `y`: `M := F(y)` and `M' := y`, under the binder `x`. -/
def lamBodiesFy : ContextualAssignment (signatureOf binderLanguage) (metaArities (language := binderLanguage)
    (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec) [T] :=
  lam_spec ▸ fun j => match j with
    | ⟨0, _⟩ => fyObj
    | ⟨1, _⟩ => yObj
    | ⟨k + 2, bound⟩ => absurd (show k + 2 < 2 from bound) (by omega)

/-- The congruence rule's metavariables at the ambient `y`: `M := G(y, y)` and `M' := C`, under the binder `x`. -/
def lamBodiesGyy : ContextualAssignment (signatureOf binderLanguage) (metaArities (language := binderLanguage)
    (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec) [T] :=
  lam_spec ▸ fun j => match j with
    | ⟨0, _⟩ => gyyObj
    | ⟨1, _⟩ => cObj
    | ⟨k + 2, bound⟩ => absurd (show k + 2 < 2 from bound) (by omega)

/-- **The congruence rule read at the ambient `y` derives its conclusion from a derived premise**, at given
bodies, once the instances are the expected objects. -/
theorem lam_holds_at (bodies : ContextualAssignment (signatureOf binderLanguage)
      (metaArities (language := binderLanguage) (binderLanguage.rewrites.get ⟨1, by decide⟩) lamSite.left.spec) [T])
    {s t : Term (signatureOf binderLanguage) [T] T} {a b : Term (signatureOf binderLanguage) [T, T] T}
    (left : ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
      (fun _ position => .var (injPrefix [] position)) lamSite.left.compiled.term = s)
    (right : ContextualAssignment.instantiate bodies (fun _ position => .var (weakenVar [] position))
      (fun _ position => .var (injPrefix [] position)) (outputTerm lamSite.left lamSite.right) = t)
    (sourceHeq : HEq (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).source))) a)
    (targetHeq : HEq (ContextualAssignment.instantiate bodies
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).target))) b)
    (premise : (presentation binderLanguage).Holds (claim (F := objectFrame (signatureOf binderLanguage))
      (includeTerm (noMetas (signatureOf binderLanguage)) a) (includeTerm (noMetas (signatureOf binderLanguage)) b))) :
    (presentation binderLanguage).Holds (claim (F := objectFrame (signatureOf binderLanguage))
      (includeTerm (noMetas (signatureOf binderLanguage)) s)
        (includeTerm (noMetas (signatureOf binderLanguage)) t)) := by
  have holds : (presentation binderLanguage).Holds ((lamSite.inferenceAt [T]).conclusion.instantiate
      (G := objectFrame (signatureOf binderLanguage)) (liftBodies (noMetas (signatureOf binderLanguage)) bodies)) :=
    Presentation.Holds.rule (G := presentation binderLanguage) (B := objectFrame (signatureOf binderLanguage))
      (⟨(⟨1, by decide⟩, T), lam_reads⟩, [T]) (liftBodies (noMetas (signatureOf binderLanguage)) bodies)
      (fun premise' member => by
        have inside : premise' ∈ (lamSite.inferenceAt [T]).premises := member
        rw [premisesAt_eq] at inside
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
        obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by
          have bound : j.val < 1 := j.isLt
          show j.val = 0
          omega)
        refine (congrArg (fun judgment => (presentation binderLanguage).Holds judgment)
          (premiseAt_instance (noMetas (signatureOf binderLanguage)) lamSite [T] bodies ⟨0, by decide⟩)).mpr ?_
        exact (congrArg (fun judgment => (presentation binderLanguage).Holds judgment)
          (claim_eq_of_heq lam_premise_context lam_endpoints.2 sourceHeq targetHeq)).mpr premise)
  have concluded := (conclusionAt_instance (noMetas (signatureOf binderLanguage)) lamSite [T] bodies).trans
    (congrArg₂ (fun first second => claim (F := objectFrame (signatureOf binderLanguage))
      (includeTerm (noMetas (signatureOf binderLanguage)) first)
      (includeTerm (noMetas (signatureOf binderLanguage)) second)) left right)
  exact (congrArg (fun judgment => (presentation binderLanguage).Holds judgment) concluded).mp holds

/-- **Capture is refused, the derived step**: at the ambient `y`, `Lam(x. F(y)) ⟶ Lam(x. y)` is derived by the
congruence rule from `F(y) ⟶ y` in the context `x, y`. -/
theorem lamFy_holds : (presentation binderLanguage).Holds (claim (F := objectFrame (signatureOf binderLanguage))
    (includeTerm (noMetas (signatureOf binderLanguage)) lamFy)
    (includeTerm (noMetas (signatureOf binderLanguage)) lamYy)) := by
  have leftFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesFy
      (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
      lamSite.left.compiled.term) ∧
      erase (ContextualAssignment.instantiate lamBodiesFy
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        lamSite.left.compiled.term) = lamFyPattern := by decide +kernel
  have rightFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesFy
      (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
      (outputTerm lamSite.left lamSite.right)) ∧
      erase (ContextualAssignment.instantiate lamBodiesFy
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm lamSite.left lamSite.right)) = lamYPattern := by decide +kernel
  have sourceFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesFy
      (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders position))
      (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
      (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
        (lamSite.premises ⟨0, by decide⟩).source))) ∧
      erase (ContextualAssignment.instantiate lamBodiesFy
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).source))) = fyPattern := by decide +kernel
  have targetFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesFy
      (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders position))
      (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
      (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
        (lamSite.premises ⟨0, by decide⟩).target))) ∧
      erase (ContextualAssignment.instantiate lamBodiesFy
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).target))) = yPattern := by decide +kernel
  exact lam_holds_at lamBodiesFy
    (Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      lamRule lamSpec leftFacts.1 lamFy_canonical.1 (leftFacts.2.trans lamFy_canonical.2.symm))
    (Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      lamRule lamSpec rightFacts.1 lamYy_canonical.1 (rightFacts.2.trans lamYy_canonical.2.symm))
    (heq_of_canonical lamRule lamSpec lam_premise_context lam_endpoints.2 sourceFacts.1 fyObj_canonical.1
      (sourceFacts.2.trans fyObj_canonical.2.symm))
    (heq_of_canonical lamRule lamSpec lam_premise_context lam_endpoints.2 targetFacts.1 yObj_canonical.1
      (targetFacts.2.trans yObj_canonical.2.symm))
    fy_holds

/-- **A non-fresh opening is refused, the derived step**: at the ambient `y`, identifying `x` with `y`,
`Lam(x. G(y, y)) ⟶ Lam(x. C)` is derived by the congruence rule from `G(y, y) ⟶ C` in the context `x, y`. -/
theorem lamGyy_holds : (presentation binderLanguage).Holds (claim (F := objectFrame (signatureOf binderLanguage))
    (includeTerm (noMetas (signatureOf binderLanguage)) lamGyy)
    (includeTerm (noMetas (signatureOf binderLanguage)) lamCy)) := by
  have leftFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesGyy
      (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
      lamSite.left.compiled.term) ∧
      erase (ContextualAssignment.instantiate lamBodiesGyy
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        lamSite.left.compiled.term) = lamGyyPattern := by decide +kernel
  have rightFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesGyy
      (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
      (outputTerm lamSite.left lamSite.right)) ∧
      erase (ContextualAssignment.instantiate lamBodiesGyy
        (fun _ position => .var (weakenVar [] position)) (fun _ position => .var (injPrefix [] position))
        (outputTerm lamSite.left lamSite.right)) = lamCPattern := by decide +kernel
  have sourceFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesGyy
      (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders position))
      (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
      (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
        (lamSite.premises ⟨0, by decide⟩).source))) ∧
      erase (ContextualAssignment.instantiate lamBodiesGyy
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).source))) = gyyPattern := by decide +kernel
  have targetFacts : CanonicalObject (ContextualAssignment.instantiate lamBodiesGyy
      (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders position))
      (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
        (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
      (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
        (lamSite.premises ⟨0, by decide⟩).target))) ∧
      erase (ContextualAssignment.instantiate lamBodiesGyy
        (fun _ position => .var (weakenVar (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders position))
        (fun _ position => .var (injPrefix (S := signatureOf binderLanguage)
          (lamSite.premises ⟨0, by decide⟩).step.binders (Γ := [T]) position))
        (toListSchema (premiseOperand lamSite.left (lamSite.premises ⟨0, by decide⟩).found (by decide)
          (lamSite.premises ⟨0, by decide⟩).target))) = cPattern := by decide +kernel
  exact lam_holds_at lamBodiesGyy
    (Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      lamRule lamSpec leftFacts.1 lamGyy_canonical.1 (leftFacts.2.trans lamGyy_canonical.2.symm))
    (Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      lamRule lamSpec rightFacts.1 lamCy_canonical.1 (rightFacts.2.trans lamCy_canonical.2.symm))
    (heq_of_canonical lamRule lamSpec lam_premise_context lam_endpoints.2 sourceFacts.1 gyyObj_canonical.1
      (sourceFacts.2.trans gyyObj_canonical.2.symm))
    (heq_of_canonical lamRule lamSpec lam_premise_context lam_endpoints.2 targetFacts.1 cObj_canonical.1
      (targetFacts.2.trans cObj_canonical.2.symm))
    gyy_holds

end TypedSteps

/-! ### The class -/

/-- **The core reads every rule of the language**, each in the binder class at its one redex sort `T`. -/
theorem binder_core : ∀ n : Fin binderLanguage.rewrites.length, coreRefusal? binderLanguage n = none := by
  decide +kernel

/-- The closed congruence rule of the congruence controls is in the binder class, with no binders. -/
theorem cong_inBinderClass : binderRule CongruenceControls.congSite = true := by decide +kernel

/-- **Every rule of the language is in the binder class**, so the general soundness theorem applies to it. -/
theorem binder_class : ∀ (n : Fin binderLanguage.rewrites.length) (ty : TypeExpr)
    (read : (Authored.read binderLanguage n ty).isSome = true),
    binderRule ((Authored.read binderLanguage n ty).get read) = true :=
  inClass_of_core binder_core

/-! ### The controls at an open ambient, on all three sides -/

/-- **Congruence under a binder at an open ambient, with capture refused, on all three sides.** At the ambient
`y`, the reference semantics steps `Lam(x. F(y))` to `Lam(x. y)` and to nothing else; the presentation derives that
claim, the compiled transform step answers it, and the general soundness theorem reads it back as that reference
step; neither the presentation nor the transform step derives or answers the capturing claim
`Lam(x. F(y)) ⟶ Lam(x. x)`. -/
theorem capture_control (relEnv : Engine.RelationEnv) :
    (∀ p, ReferenceStep.Fixed.Step relEnv binderLanguage (erase lamFy) p ↔ p = erase lamYy) ∧
      ((presentation binderLanguage).firings (label binderLanguage)).calls.leastModel
        (claim (F := objectFrame (signatureOf binderLanguage))
          (includeTerm (noMetas (signatureOf binderLanguage)) lamFy)
          (includeTerm (noMetas (signatureOf binderLanguage)) lamYy)) () ∧
      ReferenceStep.Fixed.Step relEnv binderLanguage (erase lamFy) (erase lamYy) ∧
      ¬ (presentation binderLanguage).Holds (claim (F := objectFrame (signatureOf binderLanguage))
        (includeTerm (noMetas (signatureOf binderLanguage)) lamFy)
        (includeTerm (noMetas (signatureOf binderLanguage)) lamXy)) ∧
      ¬ ((presentation binderLanguage).firings (label binderLanguage)).calls.leastModel
        (claim (F := objectFrame (signatureOf binderLanguage))
          (includeTerm (noMetas (signatureOf binderLanguage)) lamFy)
          (includeTerm (noMetas (signatureOf binderLanguage)) lamXy)) () := by
  refine ⟨fun p => ?_, (transform_iff_holds binderLanguage _).mpr lamFy_holds,
    holds_sound_binder binder_class lamFy_holds, lamFy_typed,
    fun answered => lamFy_typed ((transform_iff_holds binderLanguage _).mp answered)⟩
  rw [lamFy_canonical.2, lamYy_canonical.2]
  exact lamFy_reference relEnv p

/-- **A non-fresh opening is refused, on all three sides.** At the ambient `y`, `Lam(x. G(x, y))` has no reference
step and the compiled transform step answers no claim from it; identifying `x` with `y`, the reference semantics
steps `Lam(x. G(y, y))` to `Lam(x. C)`, and the transform step answers that claim. -/
theorem fresh_opening_control (relEnv : Engine.RelationEnv) :
    (∀ p, ¬ ReferenceStep.Fixed.Step relEnv binderLanguage (erase lamGxy) p) ∧
      (∀ t : Term (signatureOf binderLanguage) [T] T,
        ¬ ((presentation binderLanguage).firings (label binderLanguage)).calls.leastModel
          (claim (F := objectFrame (signatureOf binderLanguage))
            (includeTerm (noMetas (signatureOf binderLanguage)) lamGxy)
            (includeTerm (noMetas (signatureOf binderLanguage)) t)) ()) ∧
      ReferenceStep.Fixed.Step relEnv binderLanguage (erase lamGyy) (erase lamCy) ∧
      ((presentation binderLanguage).firings (label binderLanguage)).calls.leastModel
        (claim (F := objectFrame (signatureOf binderLanguage))
          (includeTerm (noMetas (signatureOf binderLanguage)) lamGyy)
          (includeTerm (noMetas (signatureOf binderLanguage)) lamCy)) () := by
  obtain ⟨stuck, steps⟩ := lamGxy_reference relEnv
  refine ⟨?_, fun t answered => lamGxy_typed t ((transform_iff_holds binderLanguage _).mp answered), ?_,
    (transform_iff_holds binderLanguage _).mpr lamGyy_holds⟩
  · rw [lamGxy_canonical.2]
    exact stuck
  · rw [lamGyy_canonical.2, lamCy_canonical.2]
    exact steps

/-! ### A rule outside the class -/

/-- `M`, `N` and `M'` have no dependencies. -/
def outsideSpec : RuleBindingSpec where
  dependencies := [("M", []), ("N", []), ("M'", [])]
  occurrences := []

/-- `G(M, N) ⟶ M'` if `F(N) ⟶ M'`: a premise whose source is not a metavariable. -/
def outsideRule : RewriteRule where
  name := "Outside"
  typeContext := [("M", T), ("N", T), ("M'", T)]
  premises := [.scopedStep ⟨[], T, .apply "F" [.fvar "N"], .fvar "M'"⟩]
  left := .apply "G" [.fvar "M", .fvar "N"]
  right := .fvar "M'"
  bindings := some outsideSpec

def outsideLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Outside" [TypeDecl.plain "T"] [zGrammar, cGrammar, fGrammar, gGrammar, lamGrammar] []
    [dropRule, outsideRule]

theorem outside_reads : (Authored.read outsideLanguage ⟨1, by decide⟩ T).isSome = true := by decide +kernel

def outsideSite : Authored outsideLanguage ⟨1, by decide⟩ T :=
  (Authored.read outsideLanguage ⟨1, by decide⟩ T).get outside_reads

/-- `G(Z, C)`. -/
def gzcPattern : Pattern := .apply "G" [.apply "Z" [], cPattern]

/-- **A rule outside the class that the reference steps**: the rule reads, the class excludes it (its premise
steps the compound `F(N)`), and the reference steps `G(Z, C)` to `C` by it, its premise `F(C) ⟶ C` stepped by the
drop rule. -/
theorem outside_control (relEnv : Engine.RelationEnv) :
    binderRule outsideSite = false ∧ ReferenceStep.Fixed.Step relEnv outsideLanguage gzcPattern cPattern := by
  refine ⟨by decide +kernel, ?_⟩
  have inner : ReferenceStep.Fixed.StepValid relEnv outsideLanguage (.apply "F" [cPattern]) (.rule 0 [("M", cPattern)] [])
      cPattern :=
    .rule (rule := dropRule) (final := [("M", cPattern)]) rfl (by decide +kernel) (.nil _) (by decide +kernel)
  have premise : ReferenceStep.Fixed.PremisesValid relEnv outsideLanguage (ReferenceStep.captureSites outsideRule)
      [("N", cPattern), ("M", .apply "Z" [])] outsideRule.premises
      [.premiseStep (.rule 0 [("M", cPattern)] []) cPattern [("M'", cPattern)]
        [("M'", cPattern), ("N", cPattern), ("M", .apply "Z" [])]]
      [("M'", cPattern), ("N", cPattern), ("M", .apply "Z" [])] :=
    .cons (.step (source := .apply "F" [.fvar "N"]) (target := .fvar "M'") (instantiated := .apply "F" [cPattern])
      rfl (by decide +kernel) inner (by decide +kernel) (by decide +kernel)) (.nil _)
  exact ⟨.rule 1 [("N", cPattern), ("M", .apply "Z" [])]
      [.premiseStep (.rule 0 [("M", cPattern)] []) cPattern [("M'", cPattern)]
        [("M'", cPattern), ("N", cPattern), ("M", .apply "Z" [])]],
    .rule (rule := outsideRule) rfl (by decide +kernel) premise (by decide +kernel)⟩


/-! ### The core's refusals, by name -/

/-- `K` is the one constructor of the sort `U`. -/
def kGrammar : GrammarRule := { label := "K", category := "U", params := [], syntaxPattern := [.terminal "K"] }

/-- `F(M) ⟶ K`: an ill-typed rule, its left side of the sort `T` and its right side of the sort `U`. -/
def sortSwapRule : RewriteRule where
  name := "SortSwap"
  typeContext := [("M", T)]
  premises := []
  left := .apply "F" [.fvar "M"]
  right := .apply "K" []
  bindings := some dropSpec

def sortSwapLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "SortSwap" [TypeDecl.plain "T", TypeDecl.plain "U"] [zGrammar, fGrammar, kGrammar] []
    [sortSwapRule]

/-- `F(Z)`. -/
def fzPattern : Pattern := .apply "F" [.apply "Z" []]

/-- `K`. -/
def kPattern : Pattern := .apply "K" []

theorem fz_reified : (reifiedObject? sortSwapLanguage sortSwapRule dropSpec [] fzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(Z)`. -/
def fz : Term (signatureOf sortSwapLanguage) [] T :=
  (reifiedObject? sortSwapLanguage sortSwapRule dropSpec [] fzPattern T).get fz_reified

theorem fz_canonical : CanonicalObject fz ∧ erase fz = fzPattern :=
  reifiedObject?_sound (Option.some_get fz_reified).symm

/-- **An ill-typed rule that validates, that the reference fires on an object, and that the core refuses by name.**
The language validates; the reference steps the object `F(Z)`, of the sort `T`, to `K`, of the sort `U`; and the core
refuses the rule by name: the read is none, its right side untyped at `T`. -/
theorem sortSwap_control (relEnv : Engine.RelationEnv) :
    sortSwapLanguage.validate = [] ∧ ReferenceStep.Fixed.Step relEnv sortSwapLanguage (erase fz) kPattern ∧
      (Authored.read sortSwapLanguage ⟨0, by decide⟩ T).isNone = true ∧
      coreRefusal? sortSwapLanguage ⟨0, by decide⟩ = some (.rightUntyped T) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  rw [fz_canonical.2]
  exact ⟨.rule 0 [("M", .apply "Z" [])] [],
    .rule (rule := sortSwapRule) (final := [("M", .apply "Z" [])]) rfl (by decide +kernel) (.nil _)
      (by decide +kernel)⟩

/-- **The refusal is necessary**: no object of the sort `T` erases to `K`, so for this language the presentation
does not answer the reference step from `F(Z)`. -/
theorem sortSwap_inadequate (relEnv : Engine.RelationEnv) :
    ¬ ((∃ t : Term (signatureOf sortSwapLanguage) [] T, (presentation sortSwapLanguage).Holds
      (claim (F := objectFrame (signatureOf sortSwapLanguage)) (includeTerm (noMetas (signatureOf sortSwapLanguage)) fz)
        (includeTerm (noMetas (signatureOf sortSwapLanguage)) t)) ∧ erase t = kPattern) ↔
      ReferenceStep.Fixed.Step relEnv sortSwapLanguage (erase fz) kPattern) := by
  intro adequate
  obtain ⟨t, -, erased⟩ := adequate.mpr (sortSwap_control relEnv).2.1
  obtain ⟨rule, member, labelled, sorted⟩ := erase_apply t erased
  simp only [sortSwapLanguage, LanguageDef.Source.ofRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact absurd labelled (by decide +kernel)
  · exact absurd labelled (by decide +kernel)
  · exact absurd sorted (by decide +kernel)

/-- **An object of a sort without constructors is built from a variable of that sort**, so the sort has no object
in a context without one. -/
theorem mem_of_unconstructed {language : LanguageDef.Source} {category : String}
    (unconstructed : ∀ rule ∈ language.terms, rule.category ≠ category) :
    ∀ {Γ : List TypeExpr} {sort : TypeExpr}, Term (signatureOf language) Γ sort → sort = .base category →
      .base category ∈ Γ
  | _, _, .var position, rfl => List.mem_iff_getElem?.mpr
      ⟨_, Mettapedia.GSLT.LanguageDef.BindingSyntax.variableIndex_lookup position⟩
  | _, _, .op (.constructor rule member _ _) _, sorted => absurd (TypeExpr.base.inj sorted) (unconstructed rule member)
  | _, _, .op (.collectionConstructor rule member ..) _, sorted =>
      absurd (TypeExpr.base.inj sorted) (unconstructed rule member)
  | _, _, .op (.lambda _ _) _, sorted => nomatch sorted
  | _, _, .op (.multiLambda _ _ _) _, sorted => nomatch sorted
  | _, _, .op (.subst _ _) children, sorted =>
      match children with
      | .cons body (.cons replacement .nil) =>
          match List.mem_append.mp (mem_of_unconstructed unconstructed body sorted) with
          | .inl bound => mem_of_unconstructed unconstructed replacement (List.mem_singleton.mp bound).symm
          | .inr ambient => ambient
  | _, _, .op (.collection ..) _, sorted => nomatch sorted
termination_by _ _ term _ => termSize term
decreasing_by
  all_goals simp_wf
  all_goals simp only [termSize, argsSize]
  all_goals omega

/-- `M` and `D` have no dependencies. -/
def deadSpec : RuleBindingSpec where
  dependencies := [("M", []), ("D", [])]
  occurrences := []

/-- `F(M) ⟶ M`, declaring also `D : E`, which neither side nor any premise uses. -/
def deadRule : RewriteRule where
  name := "Dead"
  typeContext := [("M", T), ("D", .base "E")]
  premises := []
  left := .apply "F" [.fvar "M"]
  right := .fvar "M"
  bindings := some deadSpec

/-- The sort `E` is declared and has no constructor. -/
def deadLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Dead" [TypeDecl.plain "T", TypeDecl.plain "E"] [zGrammar, fGrammar] [] [deadRule]

theorem fzDead_reified : (reifiedObject? deadLanguage deadRule deadSpec [] fzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(Z)`. -/
def fzDead : Term (signatureOf deadLanguage) [] T :=
  (reifiedObject? deadLanguage deadRule deadSpec [] fzPattern T).get fzDead_reified

theorem fzDead_canonical : CanonicalObject fzDead ∧ erase fzDead = fzPattern :=
  reifiedObject?_sound (Option.some_get fzDead_reified).symm

/-- No constructor of the language is of the sort `E`. -/
theorem dead_unconstructed : ∀ rule ∈ deadLanguage.terms, rule.category ≠ "E" := by
  intro rule member
  simp only [deadLanguage, LanguageDef.Source.ofRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide +kernel

/-- **A dead declaration: a rule the reference steps by, that no derivation uses.** The language validates and
the rule reads, but the core refuses it as outside the class: it declares `D : E`, which neither side nor any
premise uses. The reference steps the object `F(Z)` to `Z` by it, yet no claim from `F(Z)` holds, since a
derivation needs a body for `D` and the sort `E` has no closed object. -/
theorem dead_control (relEnv : Engine.RelationEnv) :
    deadLanguage.validate = [] ∧ (Authored.read deadLanguage ⟨0, by decide⟩ T).isSome = true ∧
      coreRefusal? deadLanguage ⟨0, by decide⟩ = some (.outsideClass T) ∧
      ReferenceStep.Fixed.Step relEnv deadLanguage (erase fzDead) (.apply "Z" []) ∧
      ∀ t : Term (signatureOf deadLanguage) [] T, ¬ (presentation deadLanguage).Holds
        (claim (F := objectFrame (signatureOf deadLanguage)) (includeTerm (noMetas (signatureOf deadLanguage)) fzDead)
          (includeTerm (noMetas (signatureOf deadLanguage)) t)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, fun t holds => ?_⟩
  · rw [fzDead_canonical.2]
    exact ⟨.rule 0 [("M", .apply "Z" [])] [],
      .rule (rule := deadRule) (final := [("M", .apply "Z" [])]) rfl (by decide +kernel) (.nil _)
        (by decide +kernel)⟩
  · obtain ⟨⟨⟨n, ty⟩, read⟩, bodies, -⟩ := holds_cases holds
    obtain rfl : n = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp n.isLt)
    have specIs : ((Authored.read deadLanguage ⟨0, by decide⟩ ty).get read).left.spec = deadSpec :=
      Option.some.inj ((Authored.read deadLanguage ⟨0, by decide⟩ ty).get read).left.attached.symm
    have noBodies : ∀ arities : List (List TypeExpr × TypeExpr), arities = [([], T), ([], .base "E")] →
        ContextualAssignment (signatureOf deadLanguage) arities [] → False := by
      rintro _ rfl bodies
      exact absurd (mem_of_unconstructed dead_unconstructed (bodies ⟨1, by decide⟩) rfl) (by decide +kernel)
    have arities : metaArities (language := deadLanguage) (deadLanguage.rewrites.get ⟨0, by decide⟩) deadSpec =
        [([], T), ([], .base "E")] := by decide +kernel
    exact noBodies _ (by rw [specIs]; exact arities) bodies



/-- `F(M) ⟶ M`, declaring no binding of `M`. -/
def undeclaredRule : RewriteRule where
  name := "Undeclared"
  typeContext := [("M", T)]
  premises := []
  left := .apply "F" [.fvar "M"]
  right := .fvar "M"
  bindings := none

def undeclaredLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Undeclared" [TypeDecl.plain "T"] [zGrammar, fGrammar] [] [undeclaredRule]

theorem fzUndeclared_reified :
    (reifiedObject? undeclaredLanguage dropRule dropSpec [] fzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(Z)`. -/
def fzUndeclared : Term (signatureOf undeclaredLanguage) [] T :=
  (reifiedObject? undeclaredLanguage dropRule dropSpec [] fzPattern T).get fzUndeclared_reified

theorem fzUndeclared_canonical : CanonicalObject fzUndeclared ∧ erase fzUndeclared = fzPattern :=
  reifiedObject?_sound (Option.some_get fzUndeclared_reified).symm

/-- **An undeclared rule: the reference fires on an object by it, and the core refuses it by name.** The language
validates; the reference reads the rule by capture and steps the object `F(Z)` to `Z`; the core refuses the rule as
undeclared. -/
theorem undeclared_control (relEnv : Engine.RelationEnv) :
    undeclaredLanguage.validate = [] ∧
      ReferenceStep.Fixed.Step relEnv undeclaredLanguage (erase fzUndeclared) (.apply "Z" []) ∧
      coreRefusal? undeclaredLanguage ⟨0, by decide⟩ = some .undeclared := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [fzUndeclared_canonical.2]
  exact ⟨.rule 0 [("M", .apply "Z" [])] [],
    .rule (rule := undeclaredRule) (final := [("M", .apply "Z" [])]) rfl (by decide +kernel) (.nil _)
      (by decide +kernel)⟩

/-- `M` has no dependencies; `D` depends on the sort `Q`, which the language does not declare. -/
def strayDependencySpec : RuleBindingSpec where
  dependencies := [("M", []), ("D", [.base "Q"])]
  occurrences := []

/-- `F(M) ⟶ M`, declaring also an unused `D : T` whose dependency is of the undeclared sort `Q`. -/
def strayDependencyRule : RewriteRule where
  name := "StrayDependency"
  typeContext := [("M", T), ("D", T)]
  premises := []
  left := .apply "F" [.fvar "M"]
  right := .fvar "M"
  bindings := some strayDependencySpec

def strayDependencyLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "StrayDependency" [TypeDecl.plain "T"] [zGrammar, fGrammar] [] [strayDependencyRule]

theorem fzStray_reified :
    (reifiedObject? strayDependencyLanguage dropRule dropSpec [] fzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(Z)`. -/
def fzStray : Term (signatureOf strayDependencyLanguage) [] T :=
  (reifiedObject? strayDependencyLanguage dropRule dropSpec [] fzPattern T).get fzStray_reified

theorem fzStray_canonical : CanonicalObject fzStray ∧ erase fzStray = fzPattern :=
  reifiedObject?_sound (Option.some_get fzStray_reified).symm

/-- **The validator does not check dependency sorts.** The language validates, though its rule's declaration names
the undeclared sort `Q`; the reference steps the object `F(Z)` to `Z` by the rule; the core refuses it by name. -/
theorem strayDependency_control (relEnv : Engine.RelationEnv) :
    strayDependencyLanguage.validate = [] ∧
      ReferenceStep.Fixed.Step relEnv strayDependencyLanguage (erase fzStray) (.apply "Z" []) ∧
      coreRefusal? strayDependencyLanguage ⟨0, by decide⟩ = some .undeclaredSorts := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [fzStray_canonical.2]
  exact ⟨.rule 0 [("M", .apply "Z" [])] [],
    .rule (rule := strayDependencyRule) (final := [("M", .apply "Z" [])]) rfl (by decide +kernel) (.nil _)
      (by decide +kernel)⟩


/-- `M` and `M'` have no dependencies. -/
def congruencePremiseSpec : RuleBindingSpec where
  dependencies := [("M", []), ("M'", [])]
  occurrences := []

/-- `F(M) ⟶ M'` if `M ⟶ M'`: a step premise in the unscoped congruence form. -/
def congruencePremiseRule : RewriteRule where
  name := "CongruencePremise"
  typeContext := [("M", T), ("M'", T)]
  premises := [.congruence (.fvar "M") (.fvar "M'")]
  left := .apply "F" [.fvar "M"]
  right := .fvar "M'"
  bindings := some congruencePremiseSpec

def congruencePremiseLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "CongruencePremise" [TypeDecl.plain "T"] [zGrammar, fGrammar] [] [dropRule, congruencePremiseRule]

/-- `F(F(Z))`. -/
def ffzPattern : Pattern := .apply "F" [fzPattern]

theorem ffz_reified :
    (reifiedObject? congruencePremiseLanguage dropRule dropSpec [] ffzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(F(Z))`. -/
def ffz : Term (signatureOf congruencePremiseLanguage) [] T :=
  (reifiedObject? congruencePremiseLanguage dropRule dropSpec [] ffzPattern T).get ffz_reified

theorem ffz_canonical : CanonicalObject ffz ∧ erase ffz = ffzPattern :=
  reifiedObject?_sound (Option.some_get ffz_reified).symm

/-- **A premise the core does not read: the reference steps by it, and the core refuses it by name.** The language
validates; the reference steps the object `F(F(Z))` to `Z` by the rule, its premise `F(Z) ⟶ Z` stepped by the drop
rule; the core refuses the rule, its premise unread at `T`. -/
theorem congruencePremise_control (relEnv : Engine.RelationEnv) :
    congruencePremiseLanguage.validate = [] ∧
      ReferenceStep.Fixed.Step relEnv congruencePremiseLanguage (erase ffz) (.apply "Z" []) ∧
      coreRefusal? congruencePremiseLanguage ⟨1, by decide⟩ = some (.premiseUnread T) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [ffz_canonical.2]
  have inner : ReferenceStep.Fixed.StepValid relEnv congruencePremiseLanguage fzPattern
      (.rule 0 [("M", .apply "Z" [])] []) (.apply "Z" []) :=
    .rule (rule := dropRule) (final := [("M", .apply "Z" [])]) rfl (by decide +kernel) (.nil _) (by decide +kernel)
  have premise : ReferenceStep.Fixed.PremisesValid relEnv congruencePremiseLanguage
      (ReferenceStep.captureSites congruencePremiseRule) [("M", fzPattern)] congruencePremiseRule.premises
      [.premiseStep (.rule 0 [("M", .apply "Z" [])] []) (.apply "Z" []) [("M'", .apply "Z" [])]
        [("M'", .apply "Z" []), ("M", fzPattern)]]
      [("M'", .apply "Z" []), ("M", fzPattern)] :=
    .cons (.step (source := .fvar "M") (target := .fvar "M'") (instantiated := fzPattern) rfl (by decide +kernel)
      inner (by decide +kernel) (by decide +kernel)) (.nil _)
  exact ⟨.rule 1 [("M", fzPattern)]
      [.premiseStep (.rule 0 [("M", .apply "Z" [])] []) (.apply "Z" []) [("M'", .apply "Z" [])]
        [("M'", .apply "Z" []), ("M", fzPattern)]],
    .rule (rule := congruencePremiseRule) rfl (by decide +kernel) premise (by decide +kernel)⟩


/-- A declaration of no metavariable. -/
def emptySpec : RuleBindingSpec where
  dependencies := []
  occurrences := []

/-- `F(M) ⟶ M`, its declaration leaving `M` out. -/
def unadmittedRule : RewriteRule where
  name := "Unadmitted"
  typeContext := [("M", T)]
  premises := []
  left := .apply "F" [.fvar "M"]
  right := .fvar "M"
  bindings := some emptySpec

def unadmittedLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Unadmitted" [TypeDecl.plain "T"] [zGrammar, fGrammar] [] [unadmittedRule]

theorem fzUnadmitted_reified :
    (reifiedObject? unadmittedLanguage dropRule dropSpec [] fzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(Z)`. -/
def fzUnadmitted : Term (signatureOf unadmittedLanguage) [] T :=
  (reifiedObject? unadmittedLanguage dropRule dropSpec [] fzPattern T).get fzUnadmitted_reified

theorem fzUnadmitted_canonical : CanonicalObject fzUnadmitted ∧ erase fzUnadmitted = fzPattern :=
  reifiedObject?_sound (Option.some_get fzUnadmitted_reified).symm

/-- **A declaration not admitted for its rule, by which the reference does not fire either.** The language
validates; the core refuses the rule by name; and the reference, reading the rule by its declaration, does not match
its left side at the object `F(Z)`, the declaration leaving `M` out. -/
theorem unadmitted_control :
    unadmittedLanguage.validate = [] ∧ coreRefusal? unadmittedLanguage ⟨0, by decide⟩ = some .unadmitted ∧
      ReferenceStep.matchRule unadmittedRule (erase fzUnadmitted) = [] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [fzUnadmitted_canonical.2]
  decide +kernel

/-- `F(M) ⟶ M`, declaring `M : U` where `F` takes an argument of the sort `T`. -/
def misdeclaredRule : RewriteRule where
  name := "Misdeclared"
  typeContext := [("M", .base "U")]
  premises := []
  left := .apply "F" [.fvar "M"]
  right := .fvar "M"
  bindings := some dropSpec

def misdeclaredLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Misdeclared" [TypeDecl.plain "T", TypeDecl.plain "U"] [zGrammar, fGrammar, kGrammar] []
    [misdeclaredRule]

theorem fzMisdeclared_reified :
    (reifiedObject? misdeclaredLanguage dropRule dropSpec [] fzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(Z)`. -/
def fzMisdeclared : Term (signatureOf misdeclaredLanguage) [] T :=
  (reifiedObject? misdeclaredLanguage dropRule dropSpec [] fzPattern T).get fzMisdeclared_reified

theorem fzMisdeclared_canonical : CanonicalObject fzMisdeclared ∧ erase fzMisdeclared = fzPattern :=
  reifiedObject?_sound (Option.some_get fzMisdeclared_reified).symm

/-- **An ill-typed left side that fires on an object.** The language validates; the untyped reference steps the
object `F(Z)` to `Z` by the rule, binding `M := Z` of the sort `T`, though `M` is declared of the sort `U`; the core
refuses the rule by name, its left side untyped at `T`. -/
theorem misdeclared_control (relEnv : Engine.RelationEnv) :
    misdeclaredLanguage.validate = [] ∧
      ReferenceStep.Fixed.Step relEnv misdeclaredLanguage (erase fzMisdeclared) (.apply "Z" []) ∧
      coreRefusal? misdeclaredLanguage ⟨0, by decide⟩ = some (.leftUntyped T) := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [fzMisdeclared_canonical.2]
  exact ⟨.rule 0 [("M", .apply "Z" [])] [],
    .rule (rule := misdeclaredRule) (final := [("M", .apply "Z" [])]) rfl (by decide +kernel) (.nil _)
      (by decide +kernel)⟩


/-- `M ⟶ Z`: a left side that is not a constructor application. -/
def unheadedRule : RewriteRule where
  name := "Unheaded"
  typeContext := [("M", T)]
  premises := []
  left := .fvar "M"
  right := .apply "Z" []
  bindings := some dropSpec

def unheadedLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Unheaded" [TypeDecl.plain "T"] [zGrammar, fGrammar] [] [unheadedRule]

theorem fzUnheaded_reified :
    (reifiedObject? unheadedLanguage dropRule dropSpec [] fzPattern T).isSome = true := by
  decide +kernel

/-- The object term `F(Z)`. -/
def fzUnheaded : Term (signatureOf unheadedLanguage) [] T :=
  (reifiedObject? unheadedLanguage dropRule dropSpec [] fzPattern T).get fzUnheaded_reified

theorem fzUnheaded_canonical : CanonicalObject fzUnheaded ∧ erase fzUnheaded = fzPattern :=
  reifiedObject?_sound (Option.some_get fzUnheaded_reified).symm

/-- **A left side headed by no constructor.** The language validates; the reference steps the object `F(Z)` to `Z`
by the rule, its left side matching anything; the core refuses the rule by name, since its left side determines no
sort of its redexes. -/
theorem unheaded_control (relEnv : Engine.RelationEnv) :
    unheadedLanguage.validate = [] ∧
      ReferenceStep.Fixed.Step relEnv unheadedLanguage (erase fzUnheaded) (.apply "Z" []) ∧
      coreRefusal? unheadedLanguage ⟨0, by decide⟩ = some .unheaded := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  rw [fzUnheaded_canonical.2]
  exact ⟨.rule 0 [("M", fzPattern)] [],
    .rule (rule := unheadedRule) (final := [("M", fzPattern)]) rfl (by decide +kernel) (.nil _)
      (by decide +kernel)⟩

/-! ### The owners of the refused rules -/

section Owners

open Mettapedia.GSLT.LanguageDef.SortedRewriting (TypesRedexesAt instanceContext)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.ScopedPermissions (canonical_erase_open_sorted)
open Mettapedia.GSLT.Compilation.Uniform.DemandTransformation (Derives)
open Mettapedia.GSLT.Compilation.Uniform.DemandRules (premiseRelations stepRelation derives_step_iff)
open Mettapedia.GSLT.Compilation.Uniform.EquationRules (clausesOf clausesOf_spec LanguageOpenRows)
open Mettapedia.GSLT.Compilation.Uniform.EquationRules.Controls (empty_dataRows)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)

/-- **The typing judgment refuses the dead declaration**: the language types its redexes at `T` over no family of
contexts holding the empty one, since a match-sorted typing binds every declared variable of a rule's instances,
and the redex `F(Z)` binds `M` only. -/
theorem dead_untyped {signatures : List Syntax.LogicRelationDecl}
    {free : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext} {contexts : Set (List TypeExpr)}
    (empty : [] ∈ contexts) : ¬ TypesRedexesAt signatures deadLanguage free contexts T := by
  rintro ⟨sorts, atT, typed⟩
  have sorted := canonical_erase_open_sorted fzDead fzDead_canonical.1 free
  rw [fzDead_canonical.2] at sorted
  obtain ⟨scope, matchSorted, -⟩ := typed deadRule (by simp [deadLanguage, LanguageDef.Source.ofRows]) empty atT sorted
    (MatchSpec.matchPattern_sound (bs := [("M", .apply "Z" [])]) (by decide +kernel))
  exact absurd (matchSorted.declaredBound ("D", .base "E") (by decide +kernel)) (by decide +kernel)

/-- **The demand route owns the ill-typed rule**: it compiles the language, and its program derives from `F(Z)`
exactly the reference steps, `K` among them. -/
theorem sortSwap_demand : ∃ program, clausesOf sortSwapLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty sortSwapLanguage) program stepRelation (encode fzPattern)
      w ↔ ∃ t, w = encode t ∧ ReferenceStep.Fixed.Step Engine.RelationEnv.empty sortSwapLanguage fzPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf sortSwapLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

/-- **The demand route owns the dead declaration**, which it does not read: it compiles the language, and its
program derives from `F(Z)` exactly the reference steps, `Z` among them. -/
theorem dead_demand : ∃ program, clausesOf deadLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty deadLanguage) program stepRelation (encode fzPattern)
      w ↔ ∃ t, w = encode t ∧ ReferenceStep.Fixed.Step Engine.RelationEnv.empty deadLanguage fzPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf deadLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

/-- **The demand route owns the undeclared rule**: it compiles the language, and its program derives from `F(Z)`
exactly the reference steps, `Z` among them. -/
theorem undeclared_demand : ∃ program, clausesOf undeclaredLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty undeclaredLanguage) program stepRelation
      (encode fzPattern) w ↔ ∃ t, w = encode t ∧ ReferenceStep.Fixed.Step Engine.RelationEnv.empty undeclaredLanguage
        fzPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf undeclaredLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

/-- **The demand route owns the rule with an undeclared dependency sort**, which it does not read: it compiles the
language, and its program derives from `F(Z)` exactly the reference steps. -/
theorem strayDependency_demand : ∃ program, clausesOf strayDependencyLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty strayDependencyLanguage) program stepRelation
      (encode fzPattern) w ↔ ∃ t, w = encode t ∧ ReferenceStep.Fixed.Step Engine.RelationEnv.empty strayDependencyLanguage
        fzPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf strayDependencyLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

/-- **The demand route owns the unread premise**: it compiles the language, and its program derives from `F(F(Z))`
exactly the reference steps, `Z` among them. -/
theorem congruencePremise_demand : ∃ program, clausesOf congruencePremiseLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty congruencePremiseLanguage) program stepRelation
      (encode ffzPattern) w ↔ ∃ t, w = encode t ∧
        ReferenceStep.Fixed.Step Engine.RelationEnv.empty congruencePremiseLanguage ffzPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf congruencePremiseLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

/-- **The demand route refuses the unadmitted declaration as well**, by name: no route steps by the rule. -/
theorem unadmitted_demand : clausesOf unadmittedLanguage [] = .error (.declaredBinding "Unadmitted") := by rfl

/-- **The demand route owns the ill-typed left side**, being untyped: it compiles the language, and its program
derives from `F(Z)` exactly the reference steps. -/
theorem misdeclared_demand : ∃ program, clausesOf misdeclaredLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty misdeclaredLanguage) program stepRelation
      (encode fzPattern) w ↔ ∃ t, w = encode t ∧ ReferenceStep.Fixed.Step Engine.RelationEnv.empty misdeclaredLanguage
        fzPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf misdeclaredLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

/-- **The demand route owns the unheaded rule**: it compiles the language, and its program derives from `F(Z)`
exactly the reference steps, `Z` among them. -/
theorem unheaded_demand : ∃ program, clausesOf unheadedLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty unheadedLanguage) program stepRelation
      (encode fzPattern) w ↔ ∃ t, w = encode t ∧ ReferenceStep.Fixed.Step Engine.RelationEnv.empty unheadedLanguage
        fzPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf unheadedLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

/-- **The typing judgment refuses the ill-typed left side**, by `not_untyped_of_typing`: the core refuses the rule
as untyped at `T` where it fires on the object `F(Z)`, so the language types its redexes at `T` over no family of
contexts holding the empty one. -/
theorem misdeclared_untyped {signatures : List Syntax.LogicRelationDecl}
    {free : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext} {contexts : Set (List TypeExpr)}
    (empty : [] ∈ contexts) : ¬ TypesRedexesAt signatures misdeclaredLanguage free contexts T := by
  rintro ⟨sorts, atT, typed⟩
  have refused : refusalAt? misdeclaredLanguage ⟨0, by decide⟩ T = some (.leftUntyped T) := by decide +kernel
  have fires : MatchSpec.MatchRel (misdeclaredLanguage.rewrites.get ⟨0, by decide⟩).left (erase fzMisdeclared)
      [("M", .apply "Z" [])] := by
    rw [fzMisdeclared_canonical.2]
    exact MatchSpec.matchPattern_sound (by decide +kernel)
  exact (not_untyped_of_typing (typed _ (List.get_mem _ _)) (by decide +kernel) (by decide +kernel) empty atT
    fzMisdeclared_canonical.1 fires).1 refused

/-- **The demand route owns the rule outside the class**: it compiles the language, and its program derives from
`G(Z, C)` exactly the reference steps, `C` among them. -/
theorem outside_demand : ∃ program, clausesOf outsideLanguage [] = .ok program ∧
    ∀ w, Derives (premiseRelations Engine.RelationEnv.empty outsideLanguage) program stepRelation
      (encode gzcPattern) w ↔ ∃ t, w = encode t ∧ ReferenceStep.Fixed.Step Engine.RelationEnv.empty outsideLanguage
        gzcPattern t := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf outsideLanguage [] = .ok program := ⟨_, rfl⟩
  exact ⟨program, computed, fun _ => derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (Uniform.StepPremises.splicesClose_of_within (by decide) _) (by decide)⟩

end Owners

#print axioms instance_eq_scoped
#print axioms holds_sound_binder
#print axioms transform_sound_binder
#print axioms raw_match_at
#print axioms lookup_of_captures
#print axioms endpoint_at
#print axioms reduct?_totalAssignment_at
#print axioms holds_inversion
#print axioms lamF_reference
#print axioms body_holds
#print axioms lamF_holds
#print axioms lamF_step
#print axioms fy_steps
#print axioms lamFy_reference
#print axioms lamGxy_reference
#print axioms binder_core
#print axioms cong_inBinderClass
#print axioms outside_control
#print axioms lam_link
#print axioms lamGxy_typed
#print axioms lamFy_typed
#print axioms fy_holds
#print axioms gyy_holds
#print axioms lamFy_holds
#print axioms lamGyy_holds
#print axioms binder_class
#print axioms capture_control
#print axioms fresh_opening_control
#print axioms ruleReduct?_binder
#print axioms endpoint_heq_at
#print axioms premisesValid_binder_inv
#print axioms holds_of_stepValid_binder
#print axioms holds_complete_binder_of_reads
#print axioms holds_adequate_binder_of_reads
#print axioms transform_adequate_binder_of_reads
#print axioms reads_of_core
#print axioms inClass_of_core
#print axioms not_untyped_of_typing
#print axioms holds_adequate_binder_of_core
#print axioms transform_adequate_binder_of_core
#print axioms sortSwap_control
#print axioms sortSwap_inadequate
#print axioms mem_of_unconstructed
#print axioms dead_control
#print axioms dead_untyped
#print axioms sortSwap_demand
#print axioms dead_demand
#print axioms undeclared_control
#print axioms strayDependency_control
#print axioms undeclared_demand
#print axioms strayDependency_demand
#print axioms congruencePremise_control
#print axioms congruencePremise_demand
#print axioms unadmitted_control
#print axioms misdeclared_control
#print axioms unadmitted_demand
#print axioms misdeclared_demand
#print axioms unheaded_control
#print axioms unheaded_demand
#print axioms misdeclared_untyped
#print axioms outside_demand
#print axioms compileSchemaWithFuel?_reads
#print axioms compileSchemaWithFuel?_instance_canonical
#print axioms reading_at

end BinderControls

end Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
