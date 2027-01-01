module

public import Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRaw
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatchingConverse
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement
public import Mettapedia.OSLF.Syntax.ContextualRigidTerms

/-!
# Adequacy of the core's premise-free rewrite rules

The core compiles each rewrite rule that reads at a result type to one inference over step judgments at every
ambient object context (`presentation`). For rules without premises, the claims it derives between closed object
terms are, through erasure, exactly the root steps of the rules on raw patterns, read under their binding
declarations.

**Closed claims.** Object terms embed rigidly in the frame without metavariables (`objectFrame`); `objectClaim s t`
says that `s` steps to `t`. Instances of a rule's conclusion at closed claims are closed bodies instantiating its
two sides (`conclusion_instance_iff`), and without premises a claim holds exactly when one rule's conclusion has
it as an instance (`holds_iff_concludes`), closed claims being derived by the closed rule instances
(`holds_closed`, `holds_closed_induction`).

**The pattern-level step** of a declared rule is the reference step: the left side is matched as the inverse of
its declared instantiation (`ReferenceStep.matchRule`) and the reduct is the right side instantiated under the
declaration (`ReferenceStep.ruleReduct?`); `RuleStep` compares reducts up to binder labels and `ReadStep` collects
the rules that read at a type. The engine ignores declarations; it agrees on the rules both read alike
(`ruleStep_iff_engine`) and can otherwise leave a bound variable dangling (`Controls.engine_ignores_declaration`).

**The proof.** Typed instances are the scoped raw steps of the declaration (`raw_of_instance`, `bodies_of_raw`,
`instance_iff_raw`). Scoped and reference matches correspond (`DeclaredInstantiation.matchRule_of_matchRuleAt`,
`DeclaredInstantiation.matchRuleAt_of_matchRule`); a reference match binds each name once
(`nodup_of_mem_matchPatternReading`), so on a closed term its support is empty (`support_eq_zero`), and there
the reference reduct is the scoped reduct, whether or not the declaration reads by capture
(`ruleReduct?_eq_of_reduct?`, using `right_restFree`).

**Adequacy.** From a canonical object `s`, a pattern is the erasure of some `t` with `s ⟶ t` derived exactly
when it is a root step of a rule that reads (`concludes_adequate`, `holds_adequate`), provided the rules that
read are premise-free, use on the right only what the left captures (`covers`), and have closed bodies;
soundness holds for all closed terms (`holds_sound`). At canonical targets this is an equivalence for rules that
keep objects canonical (`concludes_iff_of_keepsCanonical`, `holds_iff_of_canonicalOutputs`). The pattern-level
step is the reference step of a premise-free language (`holds_adequate_referenceStep`), and the engine's least
contextual step of an aligned one (`holds_adequate_contextualStep`).

**Hypotheses.** A right-side metavariable the left side does not capture lets the inference conclude claims that
are no step (`Controls.leak_unsound`). A declared metavariable whose arity has no closed term leaves the inference
without instances, while the pattern step never reads it. Typed left sides use the language's selected
constructors, while matching reads labels only, hence canonical sources.

**Controls.** `Ap(Lam(x. M)) ⟶ M[Z/x]`, with `M` depending on the binder: `Ap(Lam(x. Ap(x))) ⟶ Ap(Z)` holds on
both sides, each checked on its own (`Controls.beta_step`), and completeness finds the claim from the pattern step
(`Controls.beta_step_complete`); `Ap(Lam(x. Ap(x))) ⟶ Ap(Ap(Z))` and every step from `Ap(Z)` fail on both
(`Controls.beta_nonstep`, `Controls.stuck_irreducible`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoreRewrites

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment Judgment)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm includeArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (Bodies toFamily toFamilyArgs)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source TypeExpr Pattern RewriteRule RuleBindingSpec)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (signatureOf erase)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaArities)
open Mettapedia.GSLT.Compilation.ScopedStepInference (Authored Claims claim ruleFrame)
open Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule (outputTerm)

/-! ## The instances of a rule's conclusion at a closed claim -/

section Conclusions

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- **The closed claim** that the object term `source` steps to the object term `target`. -/
abbrev objectClaim (source target : Term (signatureOf language) [] ty) :
    Claims (signatureOf language) (objectFrame (signatureOf language)) :=
  claim (includeTerm (noMetas (signatureOf language)) source) (includeTerm (noMetas (signatureOf language)) target)

/-- **The instances of a rule's conclusion at a closed claim are its object instances**: an assignment of
the rule's metavariables to closed terms concludes that `s` steps to `t` exactly when bodies for its
metavariables instantiate the left side to `s` and the right side to `t`. -/
theorem conclusion_instance_iff (source : Authored language n ty) (s t : Term (signatureOf language) [] ty) :
    (∃ assignment : Assignment (ruleFrame source.left).arity (noMetas (signatureOf language)),
        source.conclusion.instantiate assignment = objectClaim s t) ↔
      ∃ σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
          source.left.spec),
        Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term = s ∧
          Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right) = t := by
  constructor
  · rintro ⟨assignment, concluded⟩
    let σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        source.left.spec) := fun identity => strip (assignment identity)
    have restored : assignment = fun identity => includeTerm (noMetas (signatureOf language)) (σ identity) :=
      funext fun identity => (include_strip (assignment identity)).symm
    rw [restored] at concluded
    obtain ⟨left, right⟩ := claim_injective concluded
    exact ⟨σ,
      includeTerm_injective ((instantiate_includeBodies _ σ source.left.compiled.term).symm.trans left),
      includeTerm_injective
        ((instantiate_includeBodies _ σ (outputTerm source.left source.right)).symm.trans right)⟩
  · rintro ⟨σ, left, right⟩
    refine ⟨fun identity => includeTerm (noMetas (signatureOf language)) (σ identity), ?_⟩
    exact congrArg₂ (claim (F := objectFrame (signatureOf language)))
      ((instantiate_includeBodies _ σ source.left.compiled.term).trans (congrArg _ left))
      ((instantiate_includeBodies _ σ (outputTerm source.left source.right)).trans (congrArg _ right))

end Conclusions

/-! ## Typed instances and the scoped match of the rule -/

section ScopedMatch

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct? instantiateAt? matchAt
  instantiateAt?_eraseBinderMetadata)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (contextualValue)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration
  (elaborateAuthoredSchema? elaborateAuthoredOutput? SchemaSignature outputInstantiation CapturesOutputs outputName
    outputIndex)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence
  (AmbientBodies scopedInstantiation ContextualCapturesInputs scopedInstantiation_ofClosed_empty)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientMatching
  (elaborateAuthoredSchema?_matching contextualAgreesInputs_empty erase_hasCanonicalBinderMetadata)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification
  (CanonicalObject reifyTarget?_canonical_iff)
open Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule (alignBodies)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- A rule that reads at a result type has its two sides read by the typed elaborations. -/
theorem read_sides {source : Authored language n ty} (read : Authored.read language n ty = some source) :
    elaborateAuthoredSchema? language n .left ty = some source.left ∧
      elaborateAuthoredOutput? language n .right ty = some source.right := by
  unfold Authored.read at read
  cases left : elaborateAuthoredSchema? language n .left ty with
  | none => simp [left] at read
  | some found =>
      cases right : elaborateAuthoredOutput? language n .right ty with
      | none => simp [left, right] at read
      | some output =>
          simp only [left, right, Option.bind_eq_bind, Option.bind_some] at read
          split at read
          · obtain rfl := Option.some.inj read
            exact ⟨rfl, rfl⟩
          · cases read

/-- **Every metavariable occurrence of the right side is an input occurrence of the left side**, of the same
metavariable: what the right side uses, the left side captures. This is the check of
`EvaluationAuthoredScopedRule.Program.coveredOutputs`, made on the two sides as read, without the single-hole
extraction a `Program` also requires. -/
def covers (source : Authored language n ty) : Bool :=
  source.right.compiled.occurrences.all fun output => source.left.compiled.inputOccurrences.any fun input =>
    inputName input == outputName output && (inputIndex input).val == (outputIndex output).val

/-- The bodies of the left side's declaration, read at the right side's declaration, which is the same. -/
def outputBodies (source : Authored language n ty) {Γ : List TypeExpr}
    (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ) :
    AmbientBodies language (language.rewrites.get n) source.right.spec Γ :=
  alignBodies (Option.some.inj (source.left.attached.symm.trans source.right.attached)) bodies

private theorem aligned_value {r : RewriteRule} {s t : RuleBindingSpec} {Γ : List TypeExpr}
    (same : s = t) (bodies : AmbientBodies language r s Γ)
    (first : Fin (metaArities (language := language) r s).length)
    (second : Fin (metaArities (language := language) r t).length) (index : first.val = second.val) :
    contextualValue (bodies first) = contextualValue ((alignBodies same bodies) second) := by
  subst t
  obtain rfl : first = second := Fin.ext index
  rfl

/-- What the left side captures covers what the right side uses. -/
private theorem captures_outputs {source : Authored language n ty} {Γ : List TypeExpr}
    (covered : covers source = true)
    (bodies : AmbientBodies language (language.rewrites.get n) source.left.spec Γ)
    (raw : ScopedRuleMatching.Assignment)
    (matched : ContextualCapturesInputs source.left.compiled.inputOccurrences raw bodies) :
    CapturesOutputs source.right.compiled.occurrences raw (outputBodies source bodies) := by
  intro output inside
  obtain ⟨input, found, yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered output inside)
  obtain ⟨name, index⟩ := Bool.and_eq_true_iff.mp yes
  rw [← beq_iff_eq.mp name, matched input found]
  exact congrArg some (aligned_value _ bodies _ _ (beq_iff_eq.mp index))

private def moveTerm {r : RewriteRule} {s t : RuleBindingSpec} {loc : List TypeExpr}
    (term : Term (SchemaSignature language r s) loc ty) (same : s = t) (empty : loc = []) :
    Term (SchemaSignature language r t) [] ty := by
  rw [same, empty] at term
  exact term

private theorem closed_output {r : RewriteRule} {s t : RuleBindingSpec} {loc : List TypeExpr}
    (term : Term (SchemaSignature language r s) loc ty) (same : s = t) (empty : loc = [])
    (σ : Bodies (signatureOf language) (metaArities (language := language) r t)) :
    erase (outputInstantiation (alignBodies same.symm (ContextualAssignment.ofClosed σ [])) term) =
      erase (Mettapedia.OSLF.Binding.instantiate σ (moveTerm term same empty)) := by
  subst t loc
  have substitution : (fun k (v : Var [] k) =>
      Term.var (S := signatureOf language) (injPrefix (S := signatureOf language) (Γ := []) [] v)) =
      (fun _ v => Term.var v) := by
    funext k v
    exact nomatch v
  change erase (ContextualAssignment.instantiate (ContextualAssignment.ofClosed σ []) _ _ term) = _
  rw [ContextualAssignment.instantiate_ofClosed, substitution, bind_id]
  rfl

/-- **A closed typed instance is matched, and every match of it produces its typed reduct.** The scoped
matcher of the rule's declaration matches the erasure of the instance of the left side at closed bodies, and
the scoped reduct of each match is, with binder labels erased, the erasure of the instance of the right side at
the same bodies. This is `EvaluationAuthoredScopedRule.Program.raw_instances` at closed bodies, for every rule
that reads rather than only the single-hole rules a `Program` extracts. -/
theorem raw_of_instance {source : Authored language n ty} (read : Authored.read language n ty = some source)
    (covered : covers source = true)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) :
    matchRuleAt (language.rewrites.get n) source.left.spec 0
        (erase (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term)) ≠ [] ∧
      ∀ raw ∈ matchRuleAt (language.rewrites.get n) source.left.spec 0
          (erase (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term)),
        (reduct? (language.rewrites.get n) source.left.spec 0 raw).map Pattern.eraseBinderMetadata =
          some (erase (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right))) := by
  let bodies := ContextualAssignment.ofClosed σ []
  have leftInstance := scopedInstantiation_ofClosed_empty (language := language)
    (rule := language.rewrites.get n) (spec := source.left.spec) (locals := []) σ source.left.compiled.term
  have observed := (elaborateAuthoredSchema?_matching (ambient := []) source.left (read_sides read).1).1 [] bodies
  have src := source.left.comparison_eq (authored := (language.rewrites.get n).left) rfl
  have hits (a : ScopedRuleMatching.Assignment) :
      a ∈ matchRuleAt (language.rewrites.get n) source.left.spec 0
          (erase (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term)) ↔
        a ∈ matchAt (language.rewrites.get n) source.left.spec 0 .left [] 0 [] source.left.source.eraseBinderMetadata
          (erase (scopedInstantiation bodies source.left.compiled.term)) := by
    rw [leftInstance]
    let subject := erase (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term)
    let readMatches := fun pattern =>
      matchAt (language.rewrites.get n) source.left.spec 0 .left [] 0 [] pattern subject
    change a ∈ readMatches (language.rewrites.get n).left ↔ a ∈ readMatches source.left.source.eraseBinderMetadata
    have labels := Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching.matchAt_eraseBinderMetadata
      (language.rewrites.get n) source.left.spec 0 .left [] 0 [] (language.rewrites.get n).left subject
    exact (congrArg (fun results => a ∈ results) (labels.symm.trans (congrArg readMatches src.symm))).to_iff
  obtain ⟨raw, hit⟩ := observed.complete (contextualAgreesInputs_empty _ bodies)
  refine ⟨List.ne_nil_of_mem ((hits raw).mpr hit), ?_⟩
  intro a actual
  have captured := captures_outputs covered bodies a (observed.captures a ((hits a).mp actual))
  have specs := Option.some.inj (source.left.attached.symm.trans source.right.attached)
  have instantiated := source.right.instantiates a (outputBodies source bodies) captured
  have locals : source.right.locals = [] := Option.some.inj source.right.atBinders.symm
  have output := closed_output source.right.compiled.term
    (Option.some.inj (source.right.attached.symm.trans source.left.attached))
    (Option.some.inj source.right.atBinders.symm) σ
  rw [show erase (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right)) =
      erase (outputInstantiation (outputBodies source bodies) source.right.compiled.term) from output.symm]
  rw [specs, reduct?, instantiateAt?_eraseBinderMetadata, ← source.right.comparison_eq rfl]
  rw [show instantiateAt? (language.rewrites.get n) source.right.spec 0 .right [] 0 a source.right.source.eraseBinderMetadata =
      some (erase (outputInstantiation (outputBodies source bodies) source.right.compiled.term)) by
    simpa only [locals, List.length_nil] using instantiated]
  rw [Option.map_some, Pattern.eraseBinderMetadata_eq_self_of_canonical (erase_hasCanonicalBinderMetadata _)]

/-- **A scoped match of a canonical object reads closed bodies**: when the rule's declaration has closed
bodies at all, a scoped match of the erasure of a canonical object `s` comes from bodies instantiating the left
side to `s`. -/
theorem bodies_of_raw {source : Authored language n ty} (read : Authored.read language n ty = some source)
    (inhabited : Nonempty (Bodies (signatureOf language) (metaArities (language := language)
      (language.rewrites.get n) source.left.spec)))
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) {raw : ScopedRuleMatching.Assignment}
    (matched : raw ∈ matchRuleAt (language.rewrites.get n) source.left.spec 0 (erase s)) :
    ∃ σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        source.left.spec),
      Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term = s := by
  classical
  obtain ⟨defaults⟩ := inhabited
  obtain ⟨z, _⟩ := Option.isSome_iff_exists.mp
    ((reifyTarget?_canonical_iff language (language.rewrites.get n) source.left.spec [] (erase s) ty).mpr
      ⟨s, canonical, rfl⟩)
  have same : z.term = s :=
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      (language.rewrites.get n) source.left.spec z.canonical canonical z.readback
  have table := Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching.authored_left_match
    source.left (read_sides read).1 z
  obtain ⟨a, yes, -⟩ := table.raw_sound raw matched
  let σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec) := fun identity => (a.metas identity).getD (defaults identity)
  have extend : MExtends (fun _ v => Term.var v) σ a := by
    constructor
    · intro _ v
      exact nomatch v
    · intro identity value found
      simp [σ, found]
  have equal := smatchT_sound emptyMAcc a source.left.compiled.term z.term yes _ σ extend
  exact ⟨σ, by simpa only [bind_id, same] using equal⟩

/-- **The typed instances of a rule are its scoped raw steps**, on a canonical object: a pattern `p` is,
with binder labels erased, the scoped reduct of a scoped match of the erasure of `s` exactly when closed bodies
instantiate the left side to `s` and the right side to a term erasing to `p`. -/
theorem instance_iff_raw {source : Authored language n ty} (read : Authored.read language n ty = some source)
    (covered : covers source = true)
    (inhabited : Nonempty (Bodies (signatureOf language) (metaArities (language := language)
      (language.rewrites.get n) source.left.spec)))
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        source.left.spec),
      Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term = s ∧
        erase (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right)) = p) ↔
      ∃ raw ∈ matchRuleAt (language.rewrites.get n) source.left.spec 0 (erase s),
        (reduct? (language.rewrites.get n) source.left.spec 0 raw).map Pattern.eraseBinderMetadata = some p := by
  constructor
  · rintro ⟨σ, rfl, rfl⟩
    obtain ⟨nonempty, reducts⟩ := raw_of_instance read covered σ
    obtain ⟨raw, member⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨raw, member, reducts raw member⟩
  · rintro ⟨raw, member, reduced⟩
    obtain ⟨σ, instantiated⟩ := bodies_of_raw read inhabited canonical member
    subst instantiated
    refine ⟨σ, rfl, ?_⟩
    exact Option.some.inj (((raw_of_instance read covered σ).2 raw member).symm.trans reduced)

end ScopedMatch

/-! ## The scoped match and the reference step of a premise-free declared rule -/

section Reference

open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth captureDepthList OccurrenceReading matchPatternReading
  matchArgsReading matchBagReading readBinding)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct? instantiateWith? instantiateArgsWith?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType RulePatternSite)

mutual
/-- **A reference match binds each name once.** -/
theorem nodup_of_mem_matchPatternReading (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (pattern term : Pattern) (path : List Nat) (depth : Nat) (bindings : Bindings),
      bindings ∈ matchPatternReading equivalent reading path depth pattern term → (bindings.map Prod.fst).Nodup
  | .fvar name, term, path, depth, bindings, matched => by
      simp only [matchPatternReading, readBinding] at matched
      cases reads : reading name path depth term with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          simp
  | .bvar _, term, _, _, bindings, matched => by
      cases term
      case bvar actual =>
        simp only [matchPatternReading] at matched
        split at matched
        · simp only [List.mem_singleton] at matched
          subst matched
          simp
        · simp at matched
      all_goals simp [matchPatternReading] at matched
  | .apply _ patterns, term, path, depth, bindings, matched => by
      cases term
      case apply actualLabel targets =>
        simp only [matchPatternReading] at matched
        split at matched
        · exact nodup_of_mem_matchArgsReading equivalent reading patterns targets path depth 0 bindings matched
        · simp at matched
      all_goals simp [matchPatternReading] at matched
  | .lambda _ body, term, path, depth, bindings, matched => by
      cases term
      case lambda _ targetBody =>
        simp only [matchPatternReading] at matched
        exact nodup_of_mem_matchPatternReading equivalent reading body targetBody _ _ bindings matched
      all_goals simp [matchPatternReading] at matched
  | .multiLambda _ _ body, term, path, depth, bindings, matched => by
      cases term
      case multiLambda _ _ targetBody =>
        simp only [matchPatternReading] at matched
        split at matched
        · exact nodup_of_mem_matchPatternReading equivalent reading body targetBody _ _ bindings matched
        · simp at matched
      all_goals simp [matchPatternReading] at matched
  | .subst body replacement, term, path, depth, bindings, matched => by
      cases term
      case subst targetBody targetReplacement =>
        simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨first, firstMatched, second, -, merged⟩ := matched
        exact DeclaredInstantiation.mergeBindingsWith_nodup merged
          (nodup_of_mem_matchPatternReading equivalent reading body targetBody _ _ first firstMatched)
      all_goals simp [matchPatternReading] at matched
  | .collection kind patterns rest, term, path, depth, bindings, matched => by
      cases term
      case collection actualKind targets actualRest =>
        by_cases sameKind : kind = actualKind
        · subst sameKind
          by_cases vector : kind = .vec
          · subst vector
            cases rest with
            | none =>
                simp only [matchPatternReading, beq_self_eq_true, ite_true] at matched
                exact nodup_of_mem_matchArgsReading equivalent reading patterns targets path depth 0 bindings matched
            | some name =>
                simp only [matchPatternReading, beq_self_eq_true, ite_true, List.mem_filterMap] at matched
                obtain ⟨first, firstMatched, restRead⟩ := matched
                obtain ⟨read, -, merged⟩ := Option.bind_eq_some_iff.mp restRead
                exact DeclaredInstantiation.mergeBindingsWith_nodup merged
                  (nodup_of_mem_matchArgsReading equivalent reading patterns _ path depth 0 first firstMatched)
          · have bag : bindings ∈ matchBagReading equivalent reading path depth 0 patterns rest kind targets := by
              cases rest <;> simpa [matchPatternReading, vector] using matched
            exact nodup_of_mem_matchBagReading equivalent reading patterns rest kind targets path depth 0 bindings bag
        · simp [matchPatternReading, sameKind] at matched
      all_goals simp [matchPatternReading] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- A reference match of a row binds each name once. -/
theorem nodup_of_mem_matchArgsReading (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (patterns terms : List Pattern) (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchArgsReading equivalent reading path depth index patterns terms →
      (bindings.map Prod.fst).Nodup
  | [], [], _, _, _, bindings, matched => by
      simp only [matchArgsReading, List.mem_singleton] at matched
      subst matched
      simp
  | [], _ :: _, _, _, _, _, matched => by simp [matchArgsReading] at matched
  | _ :: _, [], _, _, _, _, matched => by simp [matchArgsReading] at matched
  | pattern :: patterns, term :: terms, path, depth, index, bindings, matched => by
      simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨first, firstMatched, second, -, merged⟩ := matched
      exact DeclaredInstantiation.mergeBindingsWith_nodup merged
        (nodup_of_mem_matchPatternReading equivalent reading pattern term _ _ first firstMatched)
termination_by patterns => sizeOf patterns
decreasing_by sizeOf_pattern_dec

/-- A reference match of a bag binds each name once. -/
theorem nodup_of_mem_matchBagReading (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern)
      (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchBagReading equivalent reading path depth index patterns rest kind terms →
      (bindings.map Prod.fst).Nodup
  | [], none, _, terms, _, _, _, bindings, matched => by
      simp only [matchBagReading] at matched
      split at matched
      · simp only [List.mem_singleton] at matched
        subst matched
        simp
      · simp at matched
  | [], some name, kind, terms, path, depth, index, bindings, matched => by
      simp only [matchBagReading, readBinding] at matched
      cases reads : reading name (path ++ [index]) depth (.collection kind terms none) with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          simp
  | pattern :: patterns, rest, kind, terms, path, depth, index, bindings, matched => by
      simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨term, selected⟩, -, first, firstMatched, second, -, merged⟩ := matched
      exact DeclaredInstantiation.mergeBindingsWith_nodup merged
        (nodup_of_mem_matchPatternReading equivalent reading pattern term _ _ first firstMatched)
termination_by patterns => sizeOf patterns
decreasing_by sizeOf_pattern_dec
end

/-- In bindings that bind each name once, every binding is the one a name looks up. -/
theorem lookup_of_nodup : ∀ {bindings : Bindings}, (bindings.map Prod.fst).Nodup →
    ∀ {entry : String × Pattern}, entry ∈ bindings → bindings.lookup entry.1 = some entry.2
  | [], _, _, member => absurd member List.not_mem_nil
  | (key, value) :: rest, distinct, entry, member => by
      rw [List.map_cons, List.nodup_cons] at distinct
      rw [DeclaredInstantiation.bindings_lookup_cons]
      rcases List.mem_cons.mp member with same | later
      · subst same
        simp
      · have differ : key ≠ entry.1 := fun same => distinct.1 (by
          rw [same]
          exact List.mem_map.mpr ⟨entry, later, rfl⟩)
        simp only [differ, ↓reduceIte]
        exact lookup_of_nodup distinct.2 later

/-- **Every binding of a reference match of a closed term has a contextual value in the empty ambient
context.** -/
theorem fits_of_mem_matchRule {rule : RewriteRule} {spec : RuleBindingSpec} {source : Pattern} {bindings : Bindings}
    (declared : rule.bindings = some spec) (matched : bindings ∈ ReferenceStep.matchRule rule source)
    (closed : source.isWellScopedAt 0 = true) :
    ∀ entry ∈ bindings, (DeclaredInstantiation.contextualValue? rule spec rule.left 0 entry.1 entry.2).isSome :=
  fun _ member => DeclaredInstantiation.contextualValue?_isSome_of_matchRule declared matched closed _ _
    (lookup_of_nodup (nodup_of_mem_matchPatternReading _ _ rule.left source [] 0 bindings matched) member)

/-- A premise-free rule binds its metavariables at its left side. -/
theorem captureDepth_captureSites_of_premiseFree {rule : RewriteRule} (premiseFree : rule.premises = [])
    (name : String) :
    captureDepth name 0 (ReferenceStep.captureSites rule) = captureDepth name 0 rule.left := by
  simp only [ReferenceStep.captureSites, ReferenceStep.captureSitesOf, premiseFree, List.foldl_nil, captureDepth,
    captureDepthList]
  cases captureDepth name 0 rule.left <;> rfl

/-- At a premise-free rule, contextual values read at its binding sites are read at its left side. -/
theorem contextualValue?_captureSites_of_premiseFree {rule : RewriteRule} (premiseFree : rule.premises = [])
    (spec : RuleBindingSpec) :
    DeclaredInstantiation.contextualValue? rule spec (ReferenceStep.captureSites rule) =
      DeclaredInstantiation.contextualValue? rule spec rule.left := by
  funext ambient name value
  simp only [DeclaredInstantiation.contextualValue?, captureDepth_captureSites_of_premiseFree premiseFree]

/-- A value with a contextual value in the empty ambient context reaches no ambient binder. -/
theorem reach_eq_zero_of_contextualValue? {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {name : String} {value : Pattern} {contextual : RuleBinding.ContextualValue}
    (read : DeclaredInstantiation.contextualValue? rule spec sites 0 name value = some contextual) :
    value.looseBVarRange - (captureDepth name 0 sites).getD 0 = 0 := by
  unfold DeclaredInstantiation.contextualValue? at read
  dsimp only at read
  split at read
  · omega
  · cases read

/-- **Bindings of a closed term have empty support.** -/
theorem support_eq_zero {rule : RewriteRule} {spec : RuleBindingSpec} (premiseFree : rule.premises = []) :
    ∀ {bindings : Bindings},
      (∀ entry ∈ bindings,
        (DeclaredInstantiation.contextualValue? rule spec rule.left 0 entry.1 entry.2).isSome) →
      DeclaredInstantiation.support (ReferenceStep.captureSites rule) bindings = 0
  | [], _ => rfl
  | entry :: rest, fits => by
      have here : entry.2.looseBVarRange - (captureDepth entry.1 0 (ReferenceStep.captureSites rule)).getD 0 = 0 := by
        obtain ⟨contextual, read⟩ := Option.isSome_iff_exists.mp (fits entry List.mem_cons_self)
        rw [captureDepth_captureSites_of_premiseFree premiseFree]
        exact reach_eq_zero_of_contextualValue? read
      have later := support_eq_zero premiseFree fun other member => fits other (List.mem_cons_of_mem _ member)
      change max _ (DeclaredInstantiation.support _ rest) = 0
      rw [here, later]
      rfl

/-- **The declared reduct in the empty ambient context is the scoped reduct** of an assignment holding the
contextual values of the bindings. -/
theorem declaredReduct?_eq_reduct? {rule : RewriteRule} {spec : RuleBindingSpec} (premiseFree : rule.premises = [])
    {bindings : Bindings} {raw : ScopedRuleMatching.Assignment}
    (agree : ∀ name, ScopedRuleMatching.lookup raw name =
      (bindings.lookup name).bind (DeclaredInstantiation.contextualValue? rule spec rule.left 0 name)) :
    DeclaredInstantiation.declaredReduct? rule spec (ReferenceStep.captureSites rule) 0 bindings =
      reduct? rule spec 0 raw := by
  unfold DeclaredInstantiation.declaredReduct? reduct?
  refine ScopedRuleMatching.instantiateAt?_congr rule spec 0 .right [] 0 _ _ rule.right fun name _ => ?_
  rw [DeclaredInstantiation.lookup_assignment, agree, contextualValue?_captureSites_of_premiseFree premiseFree]
  simp only [Bindings.lookup]
  cases bindings.find? (·.1 == name) <;> rfl

mutual
/-- **A scoped instance reads every metavariable of its pattern.** -/
theorem lookup_isSome_of_instantiateWith? {operation : Pattern → Pattern → Pattern} {rule : RewriteRule}
    {spec : RuleBindingSpec} {ambient : Nat} {site : RulePatternSite} {assignment : ScopedRuleMatching.Assignment} :
    ∀ (pattern : Pattern) (path : List Nat) (depth : Nat) {result : Pattern},
      instantiateWith? operation rule spec ambient site path depth assignment pattern = some result →
      ∀ name ∈ pattern.freeFvarNames, (ScopedRuleMatching.lookup assignment name).isSome
  | .bvar _, _, _, _, _, name, inside => by simp [Pattern.freeFvarNames] at inside
  | .fvar other, path, depth, result, found, name, inside => by
      simp only [Pattern.freeFvarNames, List.mem_singleton] at inside
      subst inside
      simp only [instantiateWith?, Option.bind_eq_bind] at found
      cases looked : ScopedRuleMatching.lookup assignment name with
      | none => simp [looked] at found
      | some _ => rfl
  | .apply _ arguments, path, depth, result, found, name, inside => by
      simp only [instantiateWith?, Option.bind_eq_bind] at found
      obtain ⟨results, argumentsFound, -⟩ := Option.bind_eq_some_iff.mp found
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at inside
      exact lookup_isSome_of_instantiateArgsWith? arguments path depth 0 argumentsFound name inside
  | .lambda _ body, path, depth, result, found, name, inside => by
      simp only [instantiateWith?, Option.bind_eq_bind] at found
      obtain ⟨bodyResult, bodyFound, -⟩ := Option.bind_eq_some_iff.mp found
      simp only [Pattern.freeFvarNames] at inside
      exact lookup_isSome_of_instantiateWith? body (path ++ [0]) (depth + 1) bodyFound name inside
  | .multiLambda arity _ body, path, depth, result, found, name, inside => by
      simp only [instantiateWith?, Option.bind_eq_bind] at found
      obtain ⟨bodyResult, bodyFound, -⟩ := Option.bind_eq_some_iff.mp found
      simp only [Pattern.freeFvarNames] at inside
      exact lookup_isSome_of_instantiateWith? body (path ++ [0]) (depth + arity) bodyFound name inside
  | .subst body replacement, path, depth, result, found, name, inside => by
      simp only [instantiateWith?, Option.bind_eq_bind] at found
      obtain ⟨bodyResult, bodyFound, rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨replacementResult, replacementFound, -⟩ := Option.bind_eq_some_iff.mp rest
      simp only [Pattern.freeFvarNames, List.mem_append] at inside
      rcases inside with inBody | inReplacement
      · exact lookup_isSome_of_instantiateWith? body (path ++ [0]) (depth + 1) bodyFound name inBody
      · exact lookup_isSome_of_instantiateWith? replacement (path ++ [1]) depth replacementFound name inReplacement
  | .collection kind elements rest, path, depth, result, found, name, inside => by
      simp only [instantiateWith?, Option.bind_eq_bind] at found
      obtain ⟨explicit, elementsFound, restFound⟩ := Option.bind_eq_some_iff.mp found
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_append] at inside
      rcases inside with inElements | inRest
      · exact lookup_isSome_of_instantiateArgsWith? elements path depth 0 elementsFound name inElements
      · cases rest with
        | none => simp at inRest
        | some restName =>
            simp only [Option.toList_some, List.mem_singleton] at inRest
            subst inRest
            cases looked : ScopedRuleMatching.lookup assignment name with
            | none => simp [looked] at restFound
            | some _ => rfl
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- A scoped instance of a row reads every metavariable of the row. -/
theorem lookup_isSome_of_instantiateArgsWith? {operation : Pattern → Pattern → Pattern} {rule : RewriteRule}
    {spec : RuleBindingSpec} {ambient : Nat} {site : RulePatternSite} {assignment : ScopedRuleMatching.Assignment} :
    ∀ (patterns : List Pattern) (path : List Nat) (depth index : Nat) {results : List Pattern},
      instantiateArgsWith? operation rule spec ambient site path depth assignment index patterns = some results →
      ∀ name ∈ patterns.flatMap Pattern.freeFvarNames, (ScopedRuleMatching.lookup assignment name).isSome
  | [], _, _, _, _, _, name, inside => by simp at inside
  | pattern :: patterns, path, depth, index, results, found, name, inside => by
      simp only [instantiateArgsWith?, Option.bind_eq_bind] at found
      obtain ⟨head, headFound, rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨tail, tailFound, -⟩ := Option.bind_eq_some_iff.mp rest
      simp only [List.flatMap_cons, List.mem_append] at inside
      rcases inside with here | later
      · exact lookup_isSome_of_instantiateWith? pattern (path ++ [index]) depth headFound name here
      · exact lookup_isSome_of_instantiateArgsWith? patterns path depth (index + 1) tailFound name later
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

mutual
/-- **A pattern without collection rests has no rest occurrence.** -/
theorem restKind_eq_none_of_restFree (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth : Nat) (pattern : Pattern), pattern.restFree = true →
      ∀ entry ∈ spineOccurrences capture site path depth pattern, entry.restKind = none
  | _, _, .bvar _, _, entry, inside => by simp [spineOccurrences] at inside
  | _, _, .fvar _, _, entry, inside => by
      simp only [spineOccurrences, List.mem_singleton] at inside
      subst inside
      rfl
  | path, depth, .apply _ arguments, free, entry, inside =>
      restKind_eq_none_of_restFreeList capture site path depth 0 arguments
        (by simpa only [Pattern.restFree] using free) entry (by simpa only [spineOccurrences] using inside)
  | path, depth, .lambda _ body, free, entry, inside =>
      restKind_eq_none_of_restFree capture site (path ++ [0]) (depth + 1) body
        (by simpa only [Pattern.restFree] using free) entry (by simpa only [spineOccurrences] using inside)
  | path, depth, .multiLambda arity _ body, free, entry, inside =>
      restKind_eq_none_of_restFree capture site (path ++ [0]) (depth + arity) body
        (by simpa only [Pattern.restFree] using free) entry (by simpa only [spineOccurrences] using inside)
  | path, depth, .subst body replacement, free, entry, inside => by
      simp only [Pattern.restFree, Bool.and_eq_true] at free
      simp only [spineOccurrences, List.mem_append] at inside
      rcases inside with inBody | inReplacement
      · exact restKind_eq_none_of_restFree capture site (path ++ [0]) (depth + 1) body free.1 entry inBody
      · exact restKind_eq_none_of_restFree capture site (path ++ [1]) depth replacement free.2 entry inReplacement
  | path, depth, .collection kind elements rest, free, entry, inside => by
      simp only [Pattern.restFree, Bool.and_eq_true, Option.isNone_iff_eq_none] at free
      obtain ⟨noRest, elementsFree⟩ := free
      subst noRest
      simp only [spineOccurrences, Option.toList_none, List.map_nil, List.append_nil] at inside
      exact restKind_eq_none_of_restFreeList capture site path depth 0 elements elementsFree entry inside
termination_by _ _ pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- A row without collection rests has no rest occurrence. -/
theorem restKind_eq_none_of_restFreeList (capture : String → Nat) (site : RulePatternSite) :
    ∀ (path : List Nat) (depth start : Nat) (patterns : List Pattern), Pattern.restFreeList patterns = true →
      ∀ entry ∈ spineOccurrencesList capture site path depth start patterns, entry.restKind = none
  | _, _, _, [], _, entry, inside => by simp [spineOccurrencesList] at inside
  | path, depth, start, pattern :: patterns, free, entry, inside => by
      simp only [Pattern.restFreeList, Bool.and_eq_true] at free
      simp only [spineOccurrencesList, List.mem_append] at inside
      rcases inside with here | later
      · exact restKind_eq_none_of_restFree capture site (path ++ [start]) depth pattern free.1 entry here
      · exact restKind_eq_none_of_restFreeList capture site path depth (start + 1) patterns free.2 entry later
termination_by _ _ _ patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

/-- **The reference reduct is the scoped reduct.** At a premise-free rule with a declaration whose right side
carries no collection rest, bindings of a closed term whose contextual values an assignment holds give, by the
reference reading of the rule, the reduct the scoped reading gives at that assignment, whenever the latter has
one. -/
theorem ruleReduct?_eq_of_reduct? {rule : RewriteRule} {spec : RuleBindingSpec}
    (premiseFree : rule.premises = []) (declared : rule.bindings = some spec)
    (restFree : rule.right.restFree = true) {bindings : Bindings}
    (fits : ∀ entry ∈ bindings,
      (DeclaredInstantiation.contextualValue? rule spec rule.left 0 entry.1 entry.2).isSome)
    {raw : ScopedRuleMatching.Assignment}
    (agree : ∀ name, ScopedRuleMatching.lookup raw name =
      (bindings.lookup name).bind (DeclaredInstantiation.contextualValue? rule spec rule.left 0 name))
    {result : Pattern} (reduced : reduct? rule spec 0 raw = some result) :
    ReferenceStep.ruleReduct? rule bindings = some result := by
  have atSupport : DeclaredInstantiation.declaredReduct? rule spec (ReferenceStep.captureSites rule)
      (DeclaredInstantiation.support (ReferenceStep.captureSites rule) bindings) bindings = some result := by
    rw [support_eq_zero premiseFree fits, declaredReduct?_eq_reduct? premiseFree agree, reduced]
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
        rw [agree] at looked
        cases bound : bindings.lookup entry.occurrence.name with
        | none => simp [bound] at looked
        | some value =>
            refine ⟨value, rfl, fun kind kinded => ?_⟩
            rw [restKind_eq_none_of_restFree _ _ [] 0 rule.right restFree entry inside] at kinded
            cases kinded
      rw [ReferenceStep.ruleReduct?_of_readsByCapture reads,
        ← ReferenceStep.declaredReduct?_of_readsByCapture declared reads covers]
      exact atSupport

/-- **A scoped step of a premise-free declared rule is a reference step**, on a closed term: each scoped match
with a reduct comes from a reference match with the same reduct. -/
theorem reference_of_scoped {rule : RewriteRule} {spec : RuleBindingSpec} (premiseFree : rule.premises = [])
    (declared : rule.bindings = some spec) (restFree : rule.right.restFree = true) {source : Pattern}
    (closed : source.isWellScopedAt 0 = true) {raw : ScopedRuleMatching.Assignment}
    (matched : raw ∈ matchRuleAt rule spec 0 source) {result : Pattern}
    (reduced : reduct? rule spec 0 raw = some result) :
    ∃ bindings ∈ ReferenceStep.matchRule rule source, ReferenceStep.ruleReduct? rule bindings = some result := by
  obtain ⟨bindings, member, agree⟩ := DeclaredInstantiation.matchRule_of_matchRuleAt declared matched
  exact ⟨bindings, member, ruleReduct?_eq_of_reduct? premiseFree declared restFree
    (fits_of_mem_matchRule declared member closed) agree reduced⟩

end Reference

/-! ## Objects and rule sides carry no collection rest -/

section Rests

open Mettapedia.GSLT.LanguageDef.BindingSyntax (ParameterScope ParameterScopes eraseArguments
  eraseConstructorArguments)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (SchemaSignature readback
  readbackArguments readbackConstructorArguments)

variable {language : LanguageDef.Source}

theorem wrap_restFree {parameter : Syntax.TermParam} {binders : List TypeExpr} {sort : TypeExpr}
    (scope : ParameterScope parameter binders sort) (body : Pattern) :
    (scope.wrap body).restFree = body.restFree := by
  cases scope <;> rfl

mutual
/-- **The erasure of an object term carries no collection rest.** -/
theorem erase_restFree : ∀ {bound : List TypeExpr} {sort : TypeExpr} (term : Term (signatureOf language) bound sort),
    (erase term).restFree = true
  | _, _, .var _ => rfl
  | _, _, .op (.constructor _ _ _ scopes) arguments => by
      simpa only [erase, Pattern.restFree] using eraseConstructorArguments_restFree scopes arguments
  | _, _, .op (.collectionConstructor _ _ _ _ _ _ _) arguments => by
      simpa only [erase, Pattern.restFree, Option.isNone_none, Bool.true_and] using eraseArguments_restFree arguments
  | _, _, .op (.lambda _ _) arguments =>
      match arguments with
      | .cons body .nil => by simpa only [erase, Pattern.restFree] using erase_restFree body
  | _, _, .op (.multiLambda _ _ _) arguments =>
      match arguments with
      | .cons body .nil => by simpa only [erase, Pattern.restFree] using erase_restFree body
  | _, _, .op (.subst _ _) arguments =>
      match arguments with
      | .cons body (.cons replacement .nil) => by
          simp only [erase, Pattern.restFree, Bool.and_eq_true]
          exact ⟨erase_restFree body, erase_restFree replacement⟩
  | _, _, .op (.collection _ _ _) arguments => by
      simpa only [erase, Pattern.restFree, Option.isNone_none, Bool.true_and] using eraseArguments_restFree arguments

theorem eraseArguments_restFree : ∀ {arity : List (List TypeExpr × TypeExpr)} {bound : List TypeExpr}
    (arguments : Args (signatureOf language) arity bound), Pattern.restFreeList (eraseArguments arguments) = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
      simp only [eraseArguments, Pattern.restFreeList, Bool.and_eq_true]
      exact ⟨erase_restFree head, eraseArguments_restFree tail⟩

theorem eraseConstructorArguments_restFree : ∀ {parameters : List Syntax.TermParam}
    {arity : List (List TypeExpr × TypeExpr)} {bound : List TypeExpr} (scopes : ParameterScopes parameters arity)
    (arguments : Args (signatureOf language) arity bound),
    Pattern.restFreeList (eraseConstructorArguments scopes arguments) = true
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons scope scopes, .cons head tail => by
      simp only [eraseConstructorArguments, Pattern.restFreeList, wrap_restFree, Bool.and_eq_true]
      exact ⟨erase_restFree head, eraseConstructorArguments_restFree scopes tail⟩
end

mutual
/-- **The readback of a schema carries no collection rest.** -/
theorem readback_restFree {rule : RewriteRule} {spec : RuleBindingSpec} :
    ∀ {bound : List TypeExpr} {sort : TypeExpr} (term : Term (SchemaSignature language rule spec) bound sort),
      (readback term).restFree = true
  | _, _, .var _ => rfl
  | _, _, .op (.inr (.mk _)) _ => rfl
  | _, _, .op (.inl (.constructor _ _ _ scopes)) arguments => by
      simpa only [readback, Pattern.restFree] using readbackConstructorArguments_restFree scopes arguments
  | _, _, .op (.inl (.collectionConstructor _ _ _ _ _ _ _)) arguments => by
      simpa only [readback, Pattern.restFree, Option.isNone_none, Bool.true_and] using
        readbackArguments_restFree arguments
  | _, _, .op (.inl (.lambda _ _)) arguments =>
      match arguments with
      | .cons body .nil => readback_restFree body
  | _, _, .op (.inl (.multiLambda _ _ _)) arguments =>
      match arguments with
      | .cons body .nil => readback_restFree body
  | _, _, .op (.inl (.subst _ _)) arguments =>
      match arguments with
      | .cons body (.cons replacement .nil) =>
          show ((readback body).restFree && (readback replacement).restFree) = true from
            Bool.and_eq_true_iff.mpr ⟨readback_restFree body, readback_restFree replacement⟩
  | _, _, .op (.inl (.collection _ _ _)) arguments => by
      simpa only [readback, Pattern.restFree, Option.isNone_none, Bool.true_and] using
        readbackArguments_restFree arguments

theorem readbackArguments_restFree {rule : RewriteRule} {spec : RuleBindingSpec} :
    ∀ {arity : List (List TypeExpr × TypeExpr)} {bound : List TypeExpr}
      (arguments : Args (SchemaSignature language rule spec) arity bound),
      Pattern.restFreeList (readbackArguments arguments) = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => by
      simp only [readbackArguments, Pattern.restFreeList, Bool.and_eq_true]
      exact ⟨readback_restFree head, readbackArguments_restFree tail⟩

theorem readbackConstructorArguments_restFree {rule : RewriteRule} {spec : RuleBindingSpec} :
    ∀ {parameters : List Syntax.TermParam} {arity : List (List TypeExpr × TypeExpr)} {bound : List TypeExpr}
      (scopes : ParameterScopes parameters arity) (arguments : Args (SchemaSignature language rule spec) arity bound),
      Pattern.restFreeList (readbackConstructorArguments scopes arguments) = true
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons scope scopes, .cons head tail => by
      simp only [readbackConstructorArguments, Pattern.restFreeList, wrap_restFree, Bool.and_eq_true]
      exact ⟨readback_restFree head, readbackConstructorArguments_restFree scopes tail⟩
end

/-- Erasing binder labels keeps the collection rests. -/
theorem restFree_eraseBinderMetadata (pattern : Pattern) :
    pattern.eraseBinderMetadata.restFree = pattern.restFree := by
  have rows : ∀ (patterns : List Pattern), (∀ q ∈ patterns, q.eraseBinderMetadata.restFree = q.restFree) →
      Pattern.restFreeList (patterns.map Pattern.eraseBinderMetadata) = Pattern.restFreeList patterns := by
    intro patterns recurse
    rw [Bool.eq_iff_iff, Pattern.restFreeList_iff, Pattern.restFreeList_iff]
    constructor
    · intro all q member
      rw [← recurse q member]
      exact all _ (List.mem_map_of_mem member)
    · intro all erased member
      obtain ⟨q, inside, rfl⟩ := List.mem_map.mp member
      rw [recurse q inside]
      exact all q inside
  induction pattern using Pattern.inductionOn with
  | hbvar => rfl
  | hfvar => rfl
  | happly constructor arguments recurse =>
      simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, Pattern.restFree]
      exact rows arguments recurse
  | hlambda binder body recurse => simpa only [Pattern.eraseBinderMetadata, Pattern.restFree] using recurse
  | hmultiLambda arity binders body recurse =>
      simpa only [Pattern.eraseBinderMetadata, Pattern.restFree] using recurse
  | hsubst body replacement bodyRecurse replacementRecurse =>
      simp only [Pattern.eraseBinderMetadata, Pattern.restFree, bodyRecurse, replacementRecurse]
  | hcollection kind elements rest recurse =>
      simp only [Pattern.eraseBinderMetadata, Pattern.eraseBinderMetadataList_eq_map, Pattern.restFree]
      rw [rows elements recurse]

/-- **The right side of a rule that reads carries no collection rest.** -/
theorem right_restFree {n : Fin language.rewrites.length} {ty : TypeExpr} (source : Authored language n ty) :
    (language.rewrites.get n).right.restFree = true := by
  rw [← restFree_eraseBinderMetadata, ← source.right.comparison_eq (authored := (language.rewrites.get n).right) rfl,
    ← source.right.compiled.source_readback]
  exact readback_restFree _

end Rests

/-! ## Adequacy -/

section Adequacy

open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct?)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (erase_wellScoped)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)

variable {language : LanguageDef.Source}

/-- **The pattern-level root step of a rule**: a reference match of its left side whose reference reduct is,
with binder labels erased, the target. -/
def RuleStep (rule : RewriteRule) (source target : Pattern) : Prop :=
  ∃ bindings ∈ ReferenceStep.matchRule rule source,
    (ReferenceStep.ruleReduct? rule bindings).map Pattern.eraseBinderMetadata = some target

/-- **What a rule's inference concludes about closed terms**: an instance of its conclusion is the claim that
`s` steps to `t`. -/
def Concludes {n : Fin language.rewrites.length} {ty : TypeExpr} (source : Authored language n ty)
    (s t : Term (signatureOf language) [] ty) : Prop :=
  ∃ assignment : Assignment (ruleFrame source.left).arity (noMetas (signatureOf language)),
    source.conclusion.instantiate assignment = objectClaim s t

variable {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- **Soundness at a rule**: what a premise-free rule's inference concludes about closed terms is a root step
of the rule between their erasures. -/
theorem concludes_sound {source : Authored language n ty} (read : Authored.read language n ty = some source)
    (premiseFree : (language.rewrites.get n).premises = []) (covered : covers source = true)
    {s t : Term (signatureOf language) [] ty} (concluded : Concludes source s t) :
    RuleStep (language.rewrites.get n) (erase s) (erase t) := by
  obtain ⟨σ, left, right⟩ := (conclusion_instance_iff source s t).mp concluded
  subst left right
  obtain ⟨nonempty, reducts⟩ := raw_of_instance read covered σ
  obtain ⟨raw, member⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨result, reduced, erased⟩ := Option.map_eq_some_iff.mp (reducts raw member)
  obtain ⟨bindings, matched, ruleReduced⟩ := reference_of_scoped premiseFree source.left.attached
    (right_restFree source) (erase_wellScoped (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term))
    member reduced
  exact ⟨bindings, matched, by rw [ruleReduced, Option.map_some, erased]⟩

/-- **Completeness at a rule**: on a canonical object, each root step of a premise-free rule is the erasure of
something its inference concludes. -/
theorem concludes_complete {source : Authored language n ty} (read : Authored.read language n ty = some source)
    (premiseFree : (language.rewrites.get n).premises = []) (covered : covers source = true)
    (inhabited : Nonempty (Bodies (signatureOf language) (metaArities (language := language)
      (language.rewrites.get n) source.left.spec)))
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) {p : Pattern}
    (step : RuleStep (language.rewrites.get n) (erase s) p) :
    ∃ t, Concludes source s t ∧ erase t = p := by
  obtain ⟨bindings, matched, reduced⟩ := step
  obtain ⟨result, ruleReduced, erased⟩ := Option.map_eq_some_iff.mp reduced
  obtain ⟨raw, member, agree⟩ := DeclaredInstantiation.matchRuleAt_of_matchRule source.left.attached matched
    (erase_restFree s) (erase_wellScoped s)
  obtain ⟨σ, instantiated⟩ := bodies_of_raw read inhabited canonical member
  subst instantiated
  obtain ⟨computed, computedReduced, computedErased⟩ :=
    Option.map_eq_some_iff.mp ((raw_of_instance read covered σ).2 raw member)
  have same := ruleReduct?_eq_of_reduct? premiseFree source.left.attached (right_restFree source)
    (fits_of_mem_matchRule source.left.attached matched
      (erase_wellScoped (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term))) agree computedReduced
  obtain rfl : result = computed := Option.some.inj (ruleReduced.symm.trans same)
  exact ⟨_, (conclusion_instance_iff source _ _).mpr ⟨σ, rfl, rfl⟩, computedErased.symm.trans erased⟩

/-- **Adequacy at a rule.** On a canonical object `s`, a pattern is the erasure of something a premise-free
rule's inference concludes about `s` exactly when it is a root step of the rule from the erasure of `s`. -/
theorem concludes_adequate {source : Authored language n ty} (read : Authored.read language n ty = some source)
    (premiseFree : (language.rewrites.get n).premises = []) (covered : covers source = true)
    (inhabited : Nonempty (Bodies (signatureOf language) (metaArities (language := language)
      (language.rewrites.get n) source.left.spec)))
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t, Concludes source s t ∧ erase t = p) ↔ RuleStep (language.rewrites.get n) (erase s) p :=
  ⟨fun ⟨_, concluded, erased⟩ => erased ▸ concludes_sound read premiseFree covered concluded,
    concludes_complete read premiseFree covered inhabited canonical⟩

/-- **Adequacy at a rule, at canonical targets.** When the rule instantiates its right side to a canonical object
wherever it instantiates its left side to one, its inference concludes a claim between canonical objects
exactly when the claim is a root step of the rule between their erasures. -/
theorem concludes_iff_of_keepsCanonical {source : Authored language n ty}
    (read : Authored.read language n ty = some source)
    (premiseFree : (language.rewrites.get n).premises = []) (covered : covers source = true)
    (inhabited : Nonempty (Bodies (signatureOf language) (metaArities (language := language)
      (language.rewrites.get n) source.left.spec)))
    (keepsCanonical : ∀ σ : Bodies (signatureOf language) (metaArities (language := language)
        (language.rewrites.get n) source.left.spec),
      CanonicalObject (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term) →
        CanonicalObject (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right)))
    {s t : Term (signatureOf language) [] ty} (canonicalSource : CanonicalObject s)
    (canonicalTarget : CanonicalObject t) :
    Concludes source s t ↔ RuleStep (language.rewrites.get n) (erase s) (erase t) := by
  refine ⟨concludes_sound read premiseFree covered, fun step => ?_⟩
  obtain ⟨found, concluded, erased⟩ := concludes_complete read premiseFree covered inhabited canonicalSource step
  obtain ⟨σ, left, right⟩ := (conclusion_instance_iff source s found).mp concluded
  have canonicalFound : CanonicalObject found := by
    rw [← right]
    exact keepsCanonical σ (by rw [left]; exact canonicalSource)
  obtain rfl :=
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      (language.rewrites.get n) source.left.spec canonicalFound canonicalTarget erased
  exact concluded

/-- **The pattern-level step of the rules that read at a result type**: a root step of one of them. -/
def ReadStep (language : LanguageDef.Source) (ty : TypeExpr) (source target : Pattern) : Prop :=
  ∃ n : Fin language.rewrites.length, (Authored.read language n ty).isSome = true ∧
    RuleStep (language.rewrites.get n) source target

/-- A premise-free rule's inference has no premise. -/
theorem inference_premises_eq_nil {source : Authored language n ty}
    (premiseFree : (language.rewrites.get n).premises = []) : source.inference.premises = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [Authored.inference, List.length_ofFn, premiseFree, List.length_nil]

/-- **A closed claim holds exactly when one rule's inference concludes it**, when the rules that read at its
type are premise-free. -/
theorem holds_iff_concludes
    (premiseFree : ∀ n : Fin language.rewrites.length, (Authored.read language n ty).isSome = true →
      (language.rewrites.get n).premises = [])
    (s t : Term (signatureOf language) [] ty) :
    (presentation language).Holds (objectClaim s t) ↔
      ∃ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
        Concludes ((Authored.read language n ty).get read) s t := by
  constructor
  · intro holds
    refine holds_closed_induction (motive := fun judgment => judgment = objectClaim s t →
        ∃ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
          Concludes ((Authored.read language n ty).get read) s t)
      (fun site assignment _ same => ?_) holds rfl rfl
    obtain ⟨⟨k, sort⟩, read⟩ := site
    obtain rfl : sort = ty := congrArg Judgment.head same
    exact ⟨k, read, assignment, same⟩
  · rintro ⟨k, read, assignment, concluded⟩
    have empty := inference_premises_eq_nil (source := (Authored.read language k ty).get read) (premiseFree k read)
    have holds := holds_closed (language := language) ⟨(k, ty), read⟩ assignment (fun premise member => by
        have inside : premise ∈ ((Authored.read language k ty).get read).inference.premises := member
        rw [empty] at inside
        cases inside)
    exact concluded ▸ holds

/-- **Soundness of the presentation**: a closed claim that holds is a root step, between the erasures, of a
rule that reads at its type. -/
theorem holds_sound
    (premiseFree : ∀ n : Fin language.rewrites.length, (Authored.read language n ty).isSome = true →
      (language.rewrites.get n).premises = [])
    (covered : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      covers ((Authored.read language n ty).get read) = true)
    {s t : Term (signatureOf language) [] ty} (holds : (presentation language).Holds (objectClaim s t)) :
    ReadStep language ty (erase s) (erase t) := by
  obtain ⟨n, read, concluded⟩ := (holds_iff_concludes premiseFree s t).mp holds
  exact ⟨n, read, concludes_sound (Option.some_get read).symm (premiseFree n read) (covered n read) concluded⟩

/-- **Adequacy of the presentation.** When the rules that read at a type are premise-free, use only what their
left sides capture, and have closed bodies, then from a canonical object `s` of that type the closed claims
that hold are, through erasure, exactly the root steps of those rules: a pattern is the erasure of a `t` with
`s ⟶ t` holding exactly when it is such a root step from the erasure of `s`. -/
theorem holds_adequate
    (premiseFree : ∀ n : Fin language.rewrites.length, (Authored.read language n ty).isSome = true →
      (language.rewrites.get n).premises = [])
    (covered : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      covers ((Authored.read language n ty).get read) = true)
    (inhabited : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      Nonempty (Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)))
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t, (presentation language).Holds (objectClaim s t) ∧ erase t = p) ↔ ReadStep language ty (erase s) p := by
  constructor
  · rintro ⟨t, holds, rfl⟩
    exact holds_sound premiseFree covered holds
  · rintro ⟨n, read, step⟩
    obtain ⟨t, concluded, erased⟩ := concludes_complete (Option.some_get read).symm (premiseFree n read)
      (covered n read) (inhabited n read) canonical step
    exact ⟨t, (holds_iff_concludes premiseFree s t).mpr ⟨n, read, concluded⟩, erased⟩

/-- **Adequacy at canonical targets, for rules that keep objects canonical.** When, moreover, each rule that
reads at the type instantiates its right side to a canonical object wherever it instantiates its left side to
one, a claim between canonical objects holds exactly when it is a root step between their erasures. -/
theorem holds_iff_of_canonicalOutputs
    (premiseFree : ∀ n : Fin language.rewrites.length, (Authored.read language n ty).isSome = true →
      (language.rewrites.get n).premises = [])
    (covered : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      covers ((Authored.read language n ty).get read) = true)
    (inhabited : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      Nonempty (Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)))
    (keepsCanonical : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true)
      (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)),
      CanonicalObject (Mettapedia.OSLF.Binding.instantiate σ
          ((Authored.read language n ty).get read).left.compiled.term) →
        CanonicalObject (Mettapedia.OSLF.Binding.instantiate σ
          (outputTerm ((Authored.read language n ty).get read).left ((Authored.read language n ty).get read).right)))
    {s t : Term (signatureOf language) [] ty} (canonicalSource : CanonicalObject s)
    (canonicalTarget : CanonicalObject t) :
    (presentation language).Holds (objectClaim s t) ↔ ReadStep language ty (erase s) (erase t) := by
  refine ⟨holds_sound premiseFree covered, fun ⟨n, read, step⟩ => ?_⟩
  exact (holds_iff_concludes premiseFree s t).mpr ⟨n, read,
    (concludes_iff_of_keepsCanonical (Option.some_get read).symm (premiseFree n read) (covered n read)
      (inhabited n read) (keepsCanonical n read) canonicalSource canonicalTarget).mpr step⟩

/-! ### The reference step and the engine's least contextual step -/

/-- **The reference step of a premise-free language is a root step of one of its rules.** -/
theorem referenceStep_iff_of_premiseFree {relEnv : Engine.RelationEnv}
    (premiseFree : ∀ rule ∈ language.rewrites, rule.premises = []) {source target : Pattern} :
    ReferenceStep.Fixed.Step relEnv language source target ↔
      ∃ n : Fin language.rewrites.length, ∃ bindings ∈ ReferenceStep.matchRule (language.rewrites.get n) source,
        ReferenceStep.ruleReduct? (language.rewrites.get n) bindings = some target := by
  constructor
  · rintro ⟨witness, valid⟩
    cases valid with
    | @rule _ _ index rule initial final witnesses found matched premises reduced =>
        obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
        rw [premiseFree rule (List.mem_of_getElem? found)] at premises
        cases premises
        refine ⟨⟨index, inside⟩, initial, ?_, ?_⟩
        · simpa [same] using matched
        · simpa [same] using reduced
  · rintro ⟨n, bindings, matched, reduced⟩
    refine ⟨.rule n bindings [], .rule (by simp) matched ?_ reduced⟩
    rw [premiseFree _ (List.get_mem _ _)]
    exact .nil bindings

/-- **On a rule both relations read alike, the root step is the engine's**: its reference match is the plain
match and its reduct the scope-correct applier's. -/
theorem ruleStep_iff_engine (language : LanguageDef.Source) {rule : RewriteRule}
    (aligned : ReferenceStep.ruleAligned rule = true) (source target : Pattern) :
    RuleStep rule source target ↔
      ∃ bindings ∈ ReflectiveCanonical.matchPatternForRule language rule source,
        (ReflectiveSubstitution.applyBindingsForRule language rule bindings).eraseBinderMetadata = target := by
  have right : ∀ bindings, ReferenceStep.ruleReduct? rule bindings =
      some (ReflectiveSubstitution.applyBindingsForRule language rule bindings) := fun bindings =>
    (ReferenceStep.ruleReduct?_of_readsByCapture (ReferenceStep.ruleAligned_parts aligned).1 bindings).trans
      (congrArg some (ReferenceStep.instantiate_right language bindings aligned))
  unfold RuleStep
  rw [ReferenceStep.matchRule_eq_matchPatternForRule language aligned source]
  simp only [right, Option.map_some, Option.some.injEq]

/-- **Adequacy against the reference step.** On a premise-free language, from a canonical object `s` whose
matching rules read at its type, the closed claims that hold are, through erasure, exactly the reference steps
from the erasure of `s`, up to binder labels. -/
theorem holds_adequate_referenceStep {relEnv : Engine.RelationEnv}
    (premiseFree : ∀ rule ∈ language.rewrites, rule.premises = [])
    (covered : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      covers ((Authored.read language n ty).get read) = true)
    (inhabited : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      Nonempty (Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)))
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s)
    (reads : ∀ n : Fin language.rewrites.length,
      ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] →
        (Authored.read language n ty).isSome = true)
    (p : Pattern) :
    (∃ t, (presentation language).Holds (objectClaim s t) ∧ erase t = p) ↔
      ∃ target, ReferenceStep.Fixed.Step relEnv language (erase s) target ∧ target.eraseBinderMetadata = p := by
  rw [holds_adequate (fun n _ => premiseFree _ (List.get_mem _ _)) covered inhabited canonical p]
  constructor
  · rintro ⟨n, -, bindings, matched, reduced⟩
    obtain ⟨target, ruleReduced, erased⟩ := Option.map_eq_some_iff.mp reduced
    exact ⟨target, (referenceStep_iff_of_premiseFree premiseFree).mpr ⟨n, bindings, matched, ruleReduced⟩,
      erased⟩
  · rintro ⟨target, step, erased⟩
    obtain ⟨n, bindings, matched, ruleReduced⟩ := (referenceStep_iff_of_premiseFree premiseFree).mp step
    exact ⟨n, reads n (List.ne_nil_of_mem matched), bindings, matched, by rw [ruleReduced, Option.map_some, erased]⟩

/-- **Adequacy against the engine's least contextual step**, on an aligned premise-free language, from a
canonical object whose matching rules read at its type. -/
theorem holds_adequate_contextualStep {relEnv : Engine.RelationEnv}
    (profile : ReferenceStep.ReferenceProfile language)
    (premiseFree : ∀ rule ∈ language.rewrites, rule.premises = [])
    (covered : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      covers ((Authored.read language n ty).get read) = true)
    (inhabited : ∀ (n : Fin language.rewrites.length) (read : (Authored.read language n ty).isSome = true),
      Nonempty (Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)))
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s)
    (reads : ∀ n : Fin language.rewrites.length,
      ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] →
        (Authored.read language n ty).isSome = true)
    (p : Pattern) :
    (∃ t, (presentation language).Holds (objectClaim s t) ∧ erase t = p) ↔
      ∃ target, ContextualStep.Step (ContextualStep.engineBasePremises relEnv) language (erase s) target ∧
        target.eraseBinderMetadata = p := by
  rw [holds_adequate_referenceStep (relEnv := relEnv) premiseFree covered inhabited canonical reads p]
  simp only [ReferenceStep.contextualStep_iff_step relEnv language profile]

end Adequacy

/-! ## Controls -/

namespace Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TermParam TypeDecl)

/-- The one sort. -/
def T : TypeExpr := .base "T"

def zeroRule : GrammarRule := { label := "Z", category := "T", params := [], syntaxPattern := [.terminal "Z"] }

def lamRule : GrammarRule :=
  { label := "Lam", category := "T", params := [.abstraction "body" (.arrow T T)],
    syntaxPattern := [.terminal "lam", .nonTerminal "body"] }

def apRule : GrammarRule :=
  { label := "Ap", category := "T", params := [.simple "fn" T], syntaxPattern := [.terminal "ap", .nonTerminal "fn"] }

/-- `M` depends on one `T`: the binder above its occurrence on the left, and `Z` on the right. -/
def betaSpec : RuleBindingSpec where
  dependencies := [("M", [T])]
  occurrences := [
    { name := "M", site := .left, path := [0, 0, 0], arguments := [.bvar 0] },
    { name := "M", site := .right, path := [], arguments := [.apply "Z" []] }]

/-- `Ap(Lam(x. M)) ⟶ M[Z/x]`, premise-free, with a binder. -/
def betaRule : RewriteRule where
  name := "BetaZ"
  typeContext := [("M", T)]
  premises := []
  left := .apply "Ap" [.apply "Lam" [.lambda none (.fvar "M")]]
  right := .fvar "M"
  bindings := some betaSpec

def betaLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "BetaZ" [TypeDecl.plain "T"] [zeroRule, lamRule, apRule] [] [betaRule]

theorem beta_reads : (Authored.read betaLanguage ⟨0, by decide⟩ T).isSome = true := by decide +kernel

/-- The rule as the compilation reads it. -/
def betaSite : Authored betaLanguage ⟨0, by decide⟩ T :=
  (Authored.read betaLanguage ⟨0, by decide⟩ T).get beta_reads

theorem beta_covers : covers betaSite = true := by decide +kernel

theorem beta_only (n : Fin betaLanguage.rewrites.length) : n = ⟨0, by decide⟩ :=
  Fin.ext (by
    have bound : n.val < 1 := n.isLt
    show n.val = 0
    omega)

theorem beta_premiseFree : ∀ n : Fin betaLanguage.rewrites.length, (Authored.read betaLanguage n T).isSome = true →
    (betaLanguage.rewrites.get n).premises = [] := by
  intro n _
  rw [beta_only n]
  rfl

theorem beta_covered :
    ∀ (n : Fin betaLanguage.rewrites.length) (read : (Authored.read betaLanguage n T).isSome = true),
    covers ((Authored.read betaLanguage n T).get read) = true := by
  intro n read
  obtain rfl := beta_only n
  exact beta_covers

theorem beta_arities (spec : RuleBindingSpec)
    (attached : (betaLanguage.rewrites.get ⟨0, by decide⟩).bindings = some spec)
    (j : Fin (metaArities (language := betaLanguage) (betaLanguage.rewrites.get ⟨0, by decide⟩) spec).length) :
    (metaArities (language := betaLanguage) (betaLanguage.rewrites.get ⟨0, by decide⟩) spec).get j = ([T], T) := by
  obtain rfl : betaSpec = spec := Option.some.inj attached
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, bound⟩ => exact absurd (show k + 1 < 1 from bound) (by omega)

theorem beta_inhabited :
    ∀ (n : Fin betaLanguage.rewrites.length) (read : (Authored.read betaLanguage n T).isSome = true),
    Nonempty (Bodies (signatureOf betaLanguage) (metaArities (language := betaLanguage) (betaLanguage.rewrites.get n)
      ((Authored.read betaLanguage n T).get read).left.spec)) := by
  intro n read
  obtain rfl := beta_only n
  refine ⟨fun j => ?_⟩
  rw [beta_arities _ ((Authored.read betaLanguage ⟨0, by decide⟩ T).get read).left.attached j]
  exact .var .zero

open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification
  (CanonicalObject reifiedObject? reifiedObject?_sound)

/-- `Ap(Lam(x. Ap(x)))`. -/
def redexPattern : Pattern := .apply "Ap" [.apply "Lam" [.lambda none (.apply "Ap" [.bvar 0])]]

theorem redex_reified : (reifiedObject? betaLanguage betaRule betaSpec [] redexPattern T).isSome = true := by
  decide +kernel

/-- The object term `Ap(Lam(x. Ap(x)))`. -/
def redex : Term (signatureOf betaLanguage) [] T :=
  (reifiedObject? betaLanguage betaRule betaSpec [] redexPattern T).get redex_reified

theorem redex_canonical : CanonicalObject redex ∧ erase redex = redexPattern :=
  reifiedObject?_sound (Option.some_get redex_reified).symm

/-- The reference match reads `M` at its binding occurrence: `Ap(#0)`, its binder the declared dependency. -/
theorem redex_matched : ReferenceStep.matchRule betaRule redexPattern = [[("M", .apply "Ap" [.bvar 0])]] := by
  decide +kernel

/-- The reference reduct instantiates the dependency by `Z`. -/
theorem redex_reduct :
    ReferenceStep.ruleReduct? betaRule [("M", .apply "Ap" [.bvar 0])] = some (.apply "Ap" [.apply "Z" []]) := by
  decide +kernel

/-- `Ap(Z)`. -/
def stuckPattern : Pattern := .apply "Ap" [.apply "Z" []]

theorem stuck_reified : (reifiedObject? betaLanguage betaRule betaSpec [] stuckPattern T).isSome = true := by
  decide +kernel

/-- The object term `Ap(Z)`. -/
def stuck : Term (signatureOf betaLanguage) [] T :=
  (reifiedObject? betaLanguage betaRule betaSpec [] stuckPattern T).get stuck_reified

theorem stuck_canonical : CanonicalObject stuck ∧ erase stuck = stuckPattern :=
  reifiedObject?_sound (Option.some_get stuck_reified).symm

/-- `Ap(#0)`, under one binder of sort `T`. -/
def bodyPattern : Pattern := .apply "Ap" [.bvar 0]

theorem body_reified : (reifiedObject? betaLanguage betaRule betaSpec [T] bodyPattern T).isSome = true := by
  decide +kernel

/-- The body `Ap(x)` of `M`, open in its dependency `x`. -/
def body : Term (signatureOf betaLanguage) [T] T :=
  (reifiedObject? betaLanguage betaRule betaSpec [T] bodyPattern T).get body_reified

theorem beta_spec : betaSite.left.spec = betaSpec := Option.some.inj betaSite.left.attached.symm

/-- `M` is `x. Ap(x)`. -/
def betaBodies : Bodies (signatureOf betaLanguage) (metaArities (language := betaLanguage)
    (betaLanguage.rewrites.get ⟨0, by decide⟩) betaSite.left.spec) :=
  beta_spec ▸ fun j => match j with
    | ⟨0, _⟩ => body
    | ⟨k + 1, bound⟩ => absurd (show k + 1 < 1 from bound) (by omega)

theorem beta_left : CanonicalObject (Mettapedia.OSLF.Binding.instantiate betaBodies betaSite.left.compiled.term) ∧
    erase (Mettapedia.OSLF.Binding.instantiate betaBodies betaSite.left.compiled.term) = redexPattern := by
  decide +kernel

theorem beta_right :
    CanonicalObject (Mettapedia.OSLF.Binding.instantiate betaBodies (outputTerm betaSite.left betaSite.right)) ∧
      erase (Mettapedia.OSLF.Binding.instantiate betaBodies (outputTerm betaSite.left betaSite.right)) =
        stuckPattern := by
  decide +kernel

/-- **The rule's inference concludes `Ap(Lam(x. Ap(x))) ⟶ Ap(Z)`**, at `M := x. Ap(x)`. -/
theorem beta_concludes : Concludes betaSite redex stuck :=
  (conclusion_instance_iff betaSite redex stuck).mpr ⟨betaBodies,
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      betaRule betaSpec beta_left.1 redex_canonical.1 (beta_left.2.trans redex_canonical.2.symm),
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      betaRule betaSpec beta_right.1 stuck_canonical.1 (beta_right.2.trans stuck_canonical.2.symm)⟩

/-- **A step on both sides**, each checked on its own. `Ap(Lam(x. Ap(x))) ⟶ Ap(Z)` is a pattern-level step of
the language, by computation of the reference match and reduct, and the compiled core derives the claim that
the object term `Ap(Lam(x. Ap(x)))` steps to the object term `Ap(Z)`, from an explicit instance of the rule's
inference. -/
theorem beta_step :
    ReadStep betaLanguage T (erase redex) (erase stuck) ∧
      (presentation betaLanguage).Holds (objectClaim redex stuck) := by
  refine ⟨⟨⟨0, by decide⟩, beta_reads, [("M", .apply "Ap" [.bvar 0])], ?_, ?_⟩,
    (holds_iff_concludes beta_premiseFree _ _).mpr ⟨⟨0, by decide⟩, beta_reads, beta_concludes⟩⟩
  · rw [redex_canonical.2]
    change _ ∈ ReferenceStep.matchRule betaRule redexPattern
    rw [redex_matched]
    exact List.mem_singleton_self _
  · rw [stuck_canonical.2]
    change (ReferenceStep.ruleReduct? betaRule [("M", .apply "Ap" [.bvar 0])]).map Pattern.eraseBinderMetadata = _
    rw [redex_reduct]
    rfl

/-- The completeness direction of the theorem finds that claim from the pattern-level step alone. -/
theorem beta_step_complete :
    ∃ t, (presentation betaLanguage).Holds (objectClaim redex t) ∧ erase t = erase stuck :=
  (holds_adequate beta_premiseFree beta_covered beta_inhabited redex_canonical.1 _).mpr beta_step.1

/-- **A non-step on both sides.** `Ap(Lam(x. Ap(x)))` does not step to `Ap(Ap(Z))`: the language has no such
pattern-level step, and the compiled core derives no claim that `Ap(Lam(x. Ap(x)))` steps to an object term
erasing to `Ap(Ap(Z))`. -/
theorem beta_nonstep :
    ¬ ReadStep betaLanguage T (erase redex) (.apply "Ap" [.apply "Ap" [.apply "Z" []]]) ∧
      ∀ t, erase t = .apply "Ap" [.apply "Ap" [.apply "Z" []]] →
        ¬ (presentation betaLanguage).Holds (objectClaim redex t) := by
  have refused : ¬ ReadStep betaLanguage T (erase redex) (.apply "Ap" [.apply "Ap" [.apply "Z" []]]) := by
    rintro ⟨n, -, bindings, member, reduced⟩
    obtain rfl := beta_only n
    rw [redex_canonical.2] at member
    change bindings ∈ ReferenceStep.matchRule betaRule redexPattern at member
    rw [redex_matched, List.mem_singleton] at member
    subst member
    change (ReferenceStep.ruleReduct? betaRule [("M", .apply "Ap" [.bvar 0])]).map Pattern.eraseBinderMetadata = _
      at reduced
    rw [redex_reduct] at reduced
    simp [Pattern.eraseBinderMetadata] at reduced
  exact ⟨refused, fun t erased holds => refused (erased ▸ holds_sound beta_premiseFree beta_covered holds)⟩

theorem stuck_unmatched : ReferenceStep.matchRule betaRule stuckPattern = [] := by decide +kernel

/-- **An object that does not step, on both sides**: `Ap(Z)` has no pattern-level step and no derived claim. -/
theorem stuck_irreducible :
    (∀ p, ¬ ReadStep betaLanguage T (erase stuck) p) ∧
      ∀ t, ¬ (presentation betaLanguage).Holds (objectClaim stuck t) := by
  have refused : ∀ p, ¬ ReadStep betaLanguage T (erase stuck) p := by
    rintro p ⟨n, -, bindings, member, -⟩
    obtain rfl := beta_only n
    rw [stuck_canonical.2] at member
    change bindings ∈ ReferenceStep.matchRule betaRule stuckPattern at member
    rw [stuck_unmatched] at member
    cases member
  exact ⟨refused, fun t holds => refused _ (holds_sound beta_premiseFree beta_covered holds)⟩

/-! ### The right side must use only what the left side captures -/

/-- `N` depends on nothing. -/
def leakSpec : RuleBindingSpec where
  dependencies := [("N", [])]

/-- `Ap(Z) ⟶ N`: the right side uses a metavariable the left side does not capture. -/
def leakRule : RewriteRule where
  name := "Leak"
  typeContext := [("N", T)]
  premises := []
  left := stuckPattern
  right := .fvar "N"
  bindings := some leakSpec

def leakLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Leak" [TypeDecl.plain "T"] [zeroRule, lamRule, apRule] [] [leakRule]

theorem leak_reads : (Authored.read leakLanguage ⟨0, by decide⟩ T).isSome = true := by decide +kernel

/-- The uncovered rule as the compilation reads it. -/
def leakSite : Authored leakLanguage ⟨0, by decide⟩ T :=
  (Authored.read leakLanguage ⟨0, by decide⟩ T).get leak_reads

theorem leak_uncovered : covers leakSite = false := by decide +kernel

theorem leak_spec : leakSite.left.spec = leakSpec := Option.some.inj leakSite.left.attached.symm

theorem leak_stuck_reified : (reifiedObject? leakLanguage leakRule leakSpec [] stuckPattern T).isSome = true := by
  decide +kernel

/-- The object term `Ap(Z)` of the second language. -/
def leakStuck : Term (signatureOf leakLanguage) [] T :=
  (reifiedObject? leakLanguage leakRule leakSpec [] stuckPattern T).get leak_stuck_reified

theorem leakStuck_canonical : CanonicalObject leakStuck ∧ erase leakStuck = stuckPattern :=
  reifiedObject?_sound (Option.some_get leak_stuck_reified).symm

/-- `N` is `Ap(Z)`. -/
def leakBodies : Bodies (signatureOf leakLanguage) (metaArities (language := leakLanguage)
    (leakLanguage.rewrites.get ⟨0, by decide⟩) leakSite.left.spec) :=
  leak_spec ▸ fun j => match j with
    | ⟨0, _⟩ => leakStuck
    | ⟨k + 1, bound⟩ => absurd (show k + 1 < 1 from bound) (by omega)

theorem leak_left : CanonicalObject (Mettapedia.OSLF.Binding.instantiate leakBodies leakSite.left.compiled.term) ∧
    erase (Mettapedia.OSLF.Binding.instantiate leakBodies leakSite.left.compiled.term) = stuckPattern := by
  decide +kernel

theorem leak_right :
    CanonicalObject (Mettapedia.OSLF.Binding.instantiate leakBodies (outputTerm leakSite.left leakSite.right)) ∧
      erase (Mettapedia.OSLF.Binding.instantiate leakBodies (outputTerm leakSite.left leakSite.right)) =
        stuckPattern := by
  decide +kernel

theorem leak_concludes : Concludes leakSite leakStuck leakStuck :=
  (conclusion_instance_iff leakSite leakStuck leakStuck).mpr ⟨leakBodies,
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      leakRule leakSpec leak_left.1 leakStuck_canonical.1
      (leak_left.2.trans leakStuck_canonical.2.symm),
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      leakRule leakSpec leak_right.1 leakStuck_canonical.1
      (leak_right.2.trans leakStuck_canonical.2.symm)⟩

theorem leak_only (n : Fin leakLanguage.rewrites.length) : n = ⟨0, by decide⟩ :=
  Fin.ext (by
    have bound : n.val < 1 := n.isLt
    show n.val = 0
    omega)

theorem leak_premiseFree : ∀ n : Fin leakLanguage.rewrites.length, (Authored.read leakLanguage n T).isSome = true →
    (leakLanguage.rewrites.get n).premises = [] := by
  intro n _
  rw [leak_only n]
  rfl

theorem leak_matched : ReferenceStep.matchRule leakRule stuckPattern = [[]] := by decide +kernel

theorem leak_no_reduct : ReferenceStep.ruleReduct? leakRule [] = none := by decide +kernel

/-- **Coverage is needed for soundness.** `Ap(Z) ⟶ N` reads, but its right side uses `N`, which its left side
does not capture. Its inference concludes `Ap(Z) ⟶ t` for every closed `t`, so the compiled core derives
`Ap(Z) ⟶ Ap(Z)`, while the language has no step from `Ap(Z)`: the match captures nothing for `N`, and the
reduct has no value for it. -/
theorem leak_unsound :
    covers leakSite = false ∧ (presentation leakLanguage).Holds (objectClaim leakStuck leakStuck) ∧
      ∀ p, ¬ ReadStep leakLanguage T (erase leakStuck) p := by
  refine ⟨leak_uncovered,
    (holds_iff_concludes leak_premiseFree _ _).mpr ⟨⟨0, by decide⟩, leak_reads, leak_concludes⟩, ?_⟩
  rintro p ⟨n, -, bindings, member, reduced⟩
  obtain rfl := leak_only n
  rw [leakStuck_canonical.2] at member
  change bindings ∈ ReferenceStep.matchRule leakRule stuckPattern at member
  rw [leak_matched, List.mem_singleton] at member
  subst member
  change (ReferenceStep.ruleReduct? leakRule []).map Pattern.eraseBinderMetadata = _ at reduced
  rw [leak_no_reduct] at reduced
  cases reduced

/-- **The engine is not the declared semantics here.** It ignores the declaration: it matches `M` to the raw
subterm `Ap(#0)` and copies it, stepping the redex to the open pattern `Ap(#0)`, which erases no closed object;
the declaration instead gives `M` its dependency on the binder, instantiated by `Z`. -/
theorem engine_ignores_declaration :
    ReflectiveCanonical.matchPatternForRule betaLanguage betaRule redexPattern = [[("M", .apply "Ap" [.bvar 0])]] ∧
      ReflectiveSubstitution.applyBindingsForRule betaLanguage betaRule [("M", .apply "Ap" [.bvar 0])] =
        .apply "Ap" [.bvar 0] := by
  decide +kernel

end Controls

#print axioms conclusion_instance_iff
#print axioms instance_iff_raw
#print axioms ruleReduct?_eq_of_reduct?
#print axioms reference_of_scoped
#print axioms concludes_adequate
#print axioms concludes_iff_of_keepsCanonical
#print axioms holds_iff_concludes
#print axioms holds_sound
#print axioms holds_adequate
#print axioms holds_iff_of_canonicalOutputs
#print axioms referenceStep_iff_of_premiseFree
#print axioms ruleStep_iff_engine
#print axioms holds_adequate_referenceStep
#print axioms holds_adequate_contextualStep
#print axioms Controls.beta_step
#print axioms Controls.beta_step_complete
#print axioms Controls.beta_nonstep
#print axioms Controls.stuck_irreducible
#print axioms Controls.engine_ignores_declaration
#print axioms Controls.leak_unsound

end Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
