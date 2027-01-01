module

public import Mettapedia.GSLT.Compilation.Correctness.CoreRewritesAdequacy

/-!
# Adequacy of the core's congruence rules

The core compiles each rewrite rule that reads at a result type to one inference over step judgments at every
ambient object context (`presentation`), with one premise claim per step premise. For rules whose premises step a metavariable to a
metavariable, the claims derived between closed object terms, premises and all, are through erasure exactly the
reference steps (`ReferenceStep.Fixed.Step`), whose witnesses carry the evidence of the premise steps.

**The congruence class** (`congruenceRule`, decided per rule). Every premise is a step premise without local
binders, `M ⟶ M'`, from a metavariable `M` that the left side reads outside every binder to a metavariable `M'`
that the left side does not contain; both have no dependencies and are read without arguments at the premise.
The targets are distinct, the right side uses only metavariables the left side reads and the targets, and it
carries no binder label. Premise-free rules whose right side uses only what the left side reads and carries no
binder label are members; `App(M, N) ⟶ App(M', N)` if `M ⟶ M'` is the typical rule with a premise.

**Why the class is the boundary.** A source read outside every binder is stepped in place at depth zero
(`ReferenceStep.stepDepth`), where its reference value is the erasure of its closed body (`source_value`); a
target that the left side does not contain is bound by the premise alone (`mergeBindings`), to the erasure of the
derived target, and is read back at depth zero by the reduct. At a positive step depth (a source under a binder,
or a premise with local binders) the target is captured under that many binders, which a target without
dependencies does not meet, and a premise with local binders claims a step between open terms. A compound source
asks the declared instantiation of the premise and the capture convention of `ReferenceStep.applyBindingsMoved?`
to agree; a compound target asks for an input reading of premise targets, which the core elaborates as outputs
only.

**The proof.** A bare metavariable endpoint instantiates to the body of its metavariable (`endpointInstance_heq`,
through `output_term_of_fvar` and `instantiate_occurrence_heq`), at the sort the metavariable declares
(`endpoint_sort`). Soundness at a rule (`step_of_premises`) builds the reference witness: the reference match of
the left side from the scoped one (`raw_match_of_instance`), the premises from the premise steps
(`premisesValid_congruence`), and the reduct at the final bindings (`ruleReduct?_congruence`); induction on
derivations of closed claims (`holds_closed_induction`) gives `holds_sound_congruence`. Completeness reads a witness back: its premises
(`premisesValid_congruence_inv`), the left side by its unique canonical typed match (`left_of_raw`), and each
premise target by induction on the size of the witness, placed as the body of its metavariable
(`holds_of_stepValid`, `holds_complete_congruence`).

**Adequacy** (`holds_adequate_congruence`). When every rule that reads is in the class and its metavariables have
closed bodies, then from a canonical object `s` whose matching rules read at its sort, a pattern is the erasure of
a `t` with `s ⟶ t` derived exactly when it is a reference step from the erasure of `s`. Soundness needs neither
canonicity nor closed bodies.

**Controls.** `A ⟶ B`, and `App(M, N) ⟶ App(M', N)` if `M ⟶ M'`: `App(A, C) ⟶ App(B, C)` holds on both sides,
each checked on its own (`CongruenceControls.ac_step`), and completeness finds the claim from the reference step
(`CongruenceControls.ac_complete`); `App(C, A)`, whose argument steps, steps on neither side
(`CongruenceControls.ca_irreducible`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoreRewrites

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment Judgment)
open Mettapedia.OSLF.Binding.ContextualFamily.Rigid (includeTerm includeArgs)
open Mettapedia.GSLT.Compilation.EvaluationScopedSchemaTerms (Bodies toFamily)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source TypeExpr Pattern RewriteRule RuleBindingSpec Premise
  ScopedStepPremise RulePatternSite CollType)
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth captureDepthList OccurrenceReading matchPatternReading
  matchArgsReading matchBagReading readBinding mergeBindings mergeBindingsWith)
open Mettapedia.GSLT.LanguageDef.BindingSyntax (signatureOf erase)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (metaArities metaIndex contextualValue
  metaArities_get)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (SchemaSignature
  outputInstantiation CapturesOutputs outputName outputIndex OutputEvidence)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (AmbientBodies)
open Mettapedia.GSLT.Compilation.ScopedStepInference (Authored Claims claim ruleFrame premiseOperand)
open Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule (outputTerm alignBodies)

/-! ## Names bound by a reference match -/

section MatchNames

/-- Merging adds only the names of the two sides. -/
theorem keys_of_mergeBindingsWith {equivalent : Pattern → Pattern → Bool} :
    ∀ {left right merged : Bindings}, mergeBindingsWith equivalent left right = some merged →
      ∀ entry ∈ merged, entry.1 ∈ left.map Prod.fst ∨ entry.1 ∈ right.map Prod.fst
  | left, [], merged, mergedEq, entry, member => by
      simp only [mergeBindingsWith, List.foldlM_nil, Option.pure_def, Option.some.injEq] at mergedEq
      subst mergedEq
      exact .inl (List.mem_map_of_mem member)
  | left, (key, value) :: right, merged, mergedEq, entry, member => by
      simp only [mergeBindingsWith, List.foldlM_cons] at mergedEq
      cases found : left.find? (fun entry => entry.1 == key) with
      | none =>
          rw [found] at mergedEq
          rcases keys_of_mergeBindingsWith (left := (key, value) :: left) mergedEq entry member with inLeft | inRight
          · simp only [List.map_cons, List.mem_cons] at inLeft
            rcases inLeft with same | inLeft
            · exact .inr (by simp [same])
            · exact .inl inLeft
          · exact .inr (List.mem_cons_of_mem _ inRight)
      | some prior =>
          rw [found] at mergedEq
          obtain ⟨priorKey, existing⟩ := prior
          by_cases agree : equivalent existing value = true
          · simp only [agree, ite_true, Option.bind_eq_bind, Option.bind_some] at mergedEq
            rcases keys_of_mergeBindingsWith (left := left) mergedEq entry member with inLeft | inRight
            · exact .inl inLeft
            · exact .inr (List.mem_cons_of_mem _ inRight)
          · simp [agree] at mergedEq

mutual
/-- **A reference match binds only names of the matched pattern.** -/
theorem keys_of_mem_matchPatternReading (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (pattern term : Pattern) (path : List Nat) (depth : Nat) (bindings : Bindings),
      bindings ∈ matchPatternReading equivalent reading path depth pattern term →
      ∀ entry ∈ bindings, entry.1 ∈ pattern.freeFvarNames
  | .fvar name, term, path, depth, bindings, matched, entry, member => by
      simp only [matchPatternReading, readBinding] at matched
      cases reads : reading name path depth term with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          simp only [List.mem_singleton] at member
          subst member
          simp [Pattern.freeFvarNames]
  | .bvar _, term, _, _, bindings, matched, entry, member => by
      cases term
      case bvar actual =>
        simp only [matchPatternReading] at matched
        split at matched
        · simp only [List.mem_singleton] at matched
          subst matched
          cases member
        · simp at matched
      all_goals simp [matchPatternReading] at matched
  | .apply _ patterns, term, path, depth, bindings, matched, entry, member => by
      cases term
      case apply actualLabel targets =>
        simp only [matchPatternReading] at matched
        split at matched
        · have inside := keys_of_mem_matchArgsReading equivalent reading patterns targets path depth 0 bindings
            matched entry member
          simpa [Pattern.freeFvarNames] using inside
        · simp at matched
      all_goals simp [matchPatternReading] at matched
  | .lambda _ body, term, path, depth, bindings, matched, entry, member => by
      cases term
      case lambda _ targetBody =>
        simp only [matchPatternReading] at matched
        simpa [Pattern.freeFvarNames] using
          keys_of_mem_matchPatternReading equivalent reading body targetBody _ _ bindings matched entry member
      all_goals simp [matchPatternReading] at matched
  | .multiLambda _ _ body, term, path, depth, bindings, matched, entry, member => by
      cases term
      case multiLambda _ _ targetBody =>
        simp only [matchPatternReading] at matched
        split at matched
        · simpa [Pattern.freeFvarNames] using
            keys_of_mem_matchPatternReading equivalent reading body targetBody _ _ bindings matched entry member
        · simp at matched
      all_goals simp [matchPatternReading] at matched
  | .subst body replacement, term, path, depth, bindings, matched, entry, member => by
      cases term
      case subst targetBody targetReplacement =>
        simp only [matchPatternReading, List.mem_flatMap, List.mem_filterMap] at matched
        obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
        simp only [Pattern.freeFvarNames, List.mem_append]
        rcases keys_of_mergeBindingsWith merged entry member with inFirst | inSecond
        · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inFirst
          exact .inl (same ▸ keys_of_mem_matchPatternReading equivalent reading body targetBody _ _ first
            firstMatched other otherMember)
        · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inSecond
          exact .inr (same ▸ keys_of_mem_matchPatternReading equivalent reading replacement targetReplacement _ _
            second secondMatched other otherMember)
      all_goals simp [matchPatternReading] at matched
  | .collection kind patterns rest, term, path, depth, bindings, matched, entry, member => by
      cases term
      case collection actualKind targets actualRest =>
        simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_append]
        by_cases sameKind : kind = actualKind
        · subst sameKind
          by_cases vector : kind = .vec
          · subst vector
            cases rest with
            | none =>
                simp only [matchPatternReading, beq_self_eq_true, ite_true] at matched
                have inside := keys_of_mem_matchArgsReading equivalent reading patterns targets path depth 0
                  bindings matched entry member
                exact .inl inside
            | some name =>
                simp only [matchPatternReading, beq_self_eq_true, ite_true, List.mem_filterMap] at matched
                obtain ⟨first, firstMatched, restRead⟩ := matched
                obtain ⟨read, -, merged⟩ := Option.bind_eq_some_iff.mp restRead
                rcases keys_of_mergeBindingsWith merged entry member with inFirst | inRest
                · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inFirst
                  have inside := keys_of_mem_matchArgsReading equivalent reading patterns _ path depth 0 first
                    firstMatched other otherMember
                  exact .inl (same ▸ inside)
                · simp only [List.map_cons, List.map_nil, List.mem_singleton] at inRest
                  exact .inr (by simp [inRest])
          · have bag : bindings ∈ matchBagReading equivalent reading path depth 0 patterns rest kind targets := by
              cases rest <;> simpa [matchPatternReading, vector] using matched
            rcases keys_of_mem_matchBagReading equivalent reading patterns rest kind targets path depth 0 bindings bag
              entry member with inElements | inRest
            · exact .inl (by simpa using inElements)
            · exact .inr inRest
        · simp [matchPatternReading, sameKind] at matched
      all_goals simp [matchPatternReading] at matched
termination_by pattern => sizeOf pattern
decreasing_by all_goals sizeOf_pattern_dec

/-- A reference match of a row binds only names of the row. -/
theorem keys_of_mem_matchArgsReading (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (patterns terms : List Pattern) (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchArgsReading equivalent reading path depth index patterns terms →
      ∀ entry ∈ bindings, entry.1 ∈ patterns.flatMap Pattern.freeFvarNames
  | [], [], _, _, _, bindings, matched, entry, member => by
      simp only [matchArgsReading, List.mem_singleton] at matched
      subst matched
      cases member
  | [], _ :: _, _, _, _, _, matched, _, _ => by simp [matchArgsReading] at matched
  | _ :: _, [], _, _, _, _, matched, _, _ => by simp [matchArgsReading] at matched
  | pattern :: patterns, term :: terms, path, depth, index, bindings, matched, entry, member => by
      simp only [matchArgsReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨first, firstMatched, second, secondMatched, merged⟩ := matched
      simp only [List.flatMap_cons, List.mem_append]
      rcases keys_of_mergeBindingsWith merged entry member with inFirst | inSecond
      · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inFirst
        exact .inl (same ▸ keys_of_mem_matchPatternReading equivalent reading pattern term _ _ first firstMatched
          other otherMember)
      · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inSecond
        exact .inr (same ▸ keys_of_mem_matchArgsReading equivalent reading patterns terms path depth (index + 1)
          second secondMatched other otherMember)
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec

/-- A reference match of a bag binds only names of its elements and its rest. -/
theorem keys_of_mem_matchBagReading (equivalent : Pattern → Pattern → Bool) (reading : OccurrenceReading) :
    ∀ (patterns : List Pattern) (rest : Option String) (kind : CollType) (terms : List Pattern)
      (path : List Nat) (depth index : Nat) (bindings : Bindings),
      bindings ∈ matchBagReading equivalent reading path depth index patterns rest kind terms →
      ∀ entry ∈ bindings, entry.1 ∈ patterns.flatMap Pattern.freeFvarNames ∨ entry.1 ∈ rest.toList
  | [], none, _, terms, _, _, _, bindings, matched, entry, member => by
      simp only [matchBagReading] at matched
      split at matched
      · simp only [List.mem_singleton] at matched
        subst matched
        cases member
      · simp at matched
  | [], some name, kind, terms, path, depth, index, bindings, matched, entry, member => by
      simp only [matchBagReading, readBinding] at matched
      cases reads : reading name (path ++ [index]) depth (.collection kind terms none) with
      | none => simp [reads] at matched
      | some read =>
          simp only [reads, Option.map_some, Option.toList_some, List.mem_singleton] at matched
          subst matched
          simp only [List.mem_singleton] at member
          subst member
          exact .inr (by simp)
  | pattern :: patterns, rest, kind, terms, path, depth, index, bindings, matched, entry, member => by
      simp only [matchBagReading, List.mem_flatMap, List.mem_filterMap] at matched
      obtain ⟨⟨term, selected⟩, -, first, firstMatched, second, secondMatched, merged⟩ := matched
      simp only [List.flatMap_cons, List.mem_append]
      rcases keys_of_mergeBindingsWith merged entry member with inFirst | inSecond
      · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inFirst
        exact .inl (.inl (same ▸ keys_of_mem_matchPatternReading equivalent reading pattern term _ _ first
          firstMatched other otherMember))
      · obtain ⟨other, otherMember, same⟩ := List.mem_map.mp inSecond
        rcases keys_of_mem_matchBagReading equivalent reading patterns rest kind _ path depth (index + 1) second
          secondMatched other otherMember with inElements | inRest
        · exact .inl (.inr (same ▸ inElements))
        · exact .inr (same ▸ inRest)
termination_by patterns => sizeOf patterns
decreasing_by all_goals sizeOf_pattern_dec
end

/-- A reference match of a rule leaves every name outside its left side unbound. -/
theorem lookup_eq_none_of_mem_matchRule {rule : RewriteRule} {source : Pattern} {bindings : Bindings}
    (matched : bindings ∈ ReferenceStep.matchRule rule source) {name : String}
    (absent : name ∉ rule.left.freeFvarNames) : bindings.lookup name = none := by
  simp only [Bindings.lookup, Option.map_eq_none_iff, List.find?_eq_none]
  intro entry member same
  exact absent ((beq_iff_eq.mp same) ▸
    keys_of_mem_matchPatternReading _ _ rule.left source [] 0 bindings matched entry member)

end MatchNames

/-! ## The assignment of every metavariable -/

section Total

variable {language : LanguageDef.Source}

/-- An assignment binding each name once reads each entry. -/
theorem lookup_eq_of_mem : ∀ {assignment : ScopedRuleMatching.Assignment}, (assignment.map Prod.fst).Nodup →
    ∀ {name : String} {value : RuleBinding.ContextualValue}, (name, value) ∈ assignment →
      ScopedRuleMatching.lookup assignment name = some value
  | [], _, _, _, member => absurd member List.not_mem_nil
  | (key, other) :: rest, distinct, name, value, member => by
      rw [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp member with same | later
      · simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same
        simp [ScopedRuleMatching.lookup]
      · have differ : key ≠ name := fun same => distinct.1 (by
          rw [same]
          exact List.mem_map.mpr ⟨(name, value), later, rfl⟩)
        have differs : (key == name) = false := by simpa using differ
        have inner := lookup_eq_of_mem distinct.2 later
        simp only [ScopedRuleMatching.lookup, List.find?_cons, differs] at inner ⊢
        exact inner

/-- **The assignment of every metavariable of a rule** to the contextual value of its body. -/
def totalAssignment (rule : RewriteRule) (spec : RuleBindingSpec) {Γ : List TypeExpr}
    (bodies : AmbientBodies language rule spec Γ) : ScopedRuleMatching.Assignment :=
  (List.finRange rule.typeContext.length).map fun k =>
    ((rule.typeContext.get k).1, contextualValue (bodies (metaIndex rule spec k)))

theorem lookup_totalAssignment {rule : RewriteRule} {spec : RuleBindingSpec} {Γ : List TypeExpr}
    (bodies : AmbientBodies language rule spec Γ) (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (k : Fin rule.typeContext.length) :
    ScopedRuleMatching.lookup (totalAssignment rule spec bodies) (rule.typeContext.get k).1 =
      some (contextualValue (bodies (metaIndex rule spec k))) := by
  apply lookup_eq_of_mem
  · unfold totalAssignment
    rw [List.map_map]
    refine List.Nodup.map (fun first second same => ?_) (List.nodup_finRange _)
    have injective := List.nodup_iff_injective_get.mp distinct
    have equal := @injective ⟨first.val, by simp⟩ ⟨second.val, by simp⟩ (by simpa using same)
    exact Fin.ext (by simpa using congrArg Fin.val equal)
  · exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩

/-- The assignment of every metavariable does not depend on which equal declaration reads it. -/
theorem totalAssignment_align {rule : RewriteRule} {s t : RuleBindingSpec} {Γ : List TypeExpr} (same : s = t)
    (bodies : AmbientBodies language rule s Γ) :
    totalAssignment rule t (alignBodies same bodies) = totalAssignment rule s bodies := by
  subst same
  rfl

/-- **The assignment of every metavariable captures every output occurrence.** -/
theorem capturesOutputs_total {rule : RewriteRule} {spec : RuleBindingSpec} {Γ : List TypeExpr}
    (bodies : AmbientBodies language rule spec Γ) (distinct : (rule.typeContext.map Prod.fst).Nodup)
    (occurrences : List (OutputEvidence language rule spec)) :
    CapturesOutputs occurrences (totalAssignment rule spec bodies) bodies := by
  intro occurrence _
  obtain ⟨site, locals, path, name, sort, compiled⟩ := occurrence
  change ScopedRuleMatching.lookup _ name = some (contextualValue (bodies (metaIndex rule spec compiled.index)))
  have found := lookup_totalAssignment bodies distinct compiled.index
  rw [compiled.named] at found
  exact found

end Total

/-! ## Premise endpoints at closed bodies -/

section Endpoints

open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (AuthoredSchema
  AuthoredOutputSchema)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- A premise endpoint, as the compilation reads it, is the endpoint's schema moved to the rule's declaration and
the premise's binders. -/
theorem premiseOperand_heq (left : AuthoredSchema language n .left ty) {i : Nat} {step : ScopedStepPremise}
    (found : (language.rewrites.get n).premises[i]? = some (.scopedStep step)) {endpoint : Nat}
    (valid : endpoint < 2) (operand : AuthoredOutputSchema language n (.premise i 0 endpoint) step.resultType) :
    ∃ term : Term (SchemaSignature language (language.rewrites.get n) left.spec) step.binders step.resultType,
      premiseOperand left found valid operand = toFamily term ∧ HEq term operand.compiled.term := by
  refine ⟨_, rfl, ?_⟩
  simp only [eq_mp_eq_cast]
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- **At closed bodies, an endpoint moved to the rule's declaration and to the empty context is instantiated as
its output.** -/
theorem erase_instantiate_of_heq {r : RewriteRule} {s t : RuleBindingSpec} {loc Γ : List TypeExpr}
    {ρ : TypeExpr} (same : s = t) (moved : loc = Γ) (empty : Γ = [])
    {term : Term (SchemaSignature language r s) loc ρ} {other : Term (SchemaSignature language r t) Γ ρ}
    (heq : HEq other term) (σ : Bodies (signatureOf language) (metaArities (language := language) r t)) :
    erase (Mettapedia.OSLF.Binding.instantiate σ other) =
      erase (outputInstantiation (alignBodies same.symm (ContextualAssignment.ofClosed σ [])) term) := by
  subst same moved empty
  obtain rfl := eq_of_heq heq
  have substitution : (fun k (v : Var [] k) =>
      Term.var (S := signatureOf language) (injPrefix (S := signatureOf language) (Γ := []) [] v)) =
      (fun _ v => Term.var v) := by
    funext k v
    exact nomatch v
  change _ = erase (ContextualAssignment.instantiate (ContextualAssignment.ofClosed σ []) _ _ other)
  rw [ContextualAssignment.instantiate_ofClosed, substitution, bind_id]

/-- A closed value without dependencies is its own instance at an occurrence without arguments outside binders. -/
theorem instantiateValue?_closed {body : Pattern} (closed : body.isWellScopedAt 0 = true) :
    RuleBinding.instantiateValue? ⟨[], 0, body⟩ 0 0 [] = some body := by
  have same : ContextSubstitution.substitute (RuleBinding.occurrenceAssignment 0 0 []) body = body :=
    (ContextSubstitution.substitute_congr_of_isWellScopedAt (second := Pattern.bvar)
      (fun index below => absurd below (Nat.not_lt_zero _)) closed).trans (ContextSubstitution.substitute_id body)
  unfold RuleBinding.instantiateValue?
  simp [same, closed]

/-- A metavariable without dependencies, held closed, is instantiated by its value at an occurrence without
arguments outside binders. -/
theorem instantiateAt?_fvar_closed {rule : RewriteRule} {spec : RuleBindingSpec} {site : RulePatternSite}
    {path : List Nat} {assignment : ScopedRuleMatching.Assignment} {name : String} {body : Pattern}
    (held : ScopedRuleMatching.lookup assignment name = some ⟨[], 0, body⟩)
    (noArguments : RuleBinding.arguments? rule spec name site path = some [])
    (closed : body.isWellScopedAt 0 = true) :
    ScopedRuleMatching.instantiateAt? rule spec 0 site path 0 assignment (.fvar name) = some body := by
  simp only [ScopedRuleMatching.instantiateAt?, ScopedRuleMatching.instantiateWith?, held, noArguments,
    Option.bind_eq_bind, Option.bind_some]
  exact instantiateValue?_closed closed

/-- The closed instance, at closed bodies, of an endpoint of a rule's premise. -/
def endpointInstance (source : Authored language n ty) (k : Fin (language.rewrites.get n).premises.length)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType) :
    Term (signatureOf language) (source.premises k).step.binders (source.premises k).step.resultType :=
  strip (ContextualFamily.instantiate (fun identity => includeTerm (noMetas (signatureOf language)) (σ identity))
    (premiseOperand source.left (source.premises k).found valid operand))

/-- **A premise of a rule's inference, at closed bodies**, is the claim between the closed instances of its
endpoints. -/
theorem premise_instance (source : Authored language n ty) (k : Fin (language.rewrites.get n).premises.length)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) :
    ((source.premises k).toClaim source.left).instantiate
        (fun identity => includeTerm (noMetas (signatureOf language)) (σ identity)) =
      claim (F := objectFrame (signatureOf language))
        (includeTerm (noMetas (signatureOf language)) (endpointInstance source k σ (by decide)
          (source.premises k).source))
        (includeTerm (noMetas (signatureOf language)) (endpointInstance source k σ (by decide)
          (source.premises k).target)) := by
  simp only [endpointInstance, include_strip]
  rfl

/-- **A premise endpoint that is a metavariable without dependencies erases to its body**, at closed bodies,
when the premise has no local binders and reads it without arguments. -/
theorem erase_endpointInstance {source : Authored language n ty}
    {k : Fin (language.rewrites.get n).premises.length}
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType)
    {name : String}
    (named : (if endpoint = 0 then (source.premises k).step.source else (source.premises k).step.target) =
      .fvar name)
    (empty : (source.premises k).step.binders = [])
    (noDependencies : RuleBinding.dependencies? source.left.spec name = some [])
    (noArguments : RuleBinding.arguments? (language.rewrites.get n) source.left.spec name
      (.premise k.val 0 endpoint) [] = some [])
    (index : Fin (language.rewrites.get n).typeContext.length)
    (indexed : ((language.rewrites.get n).typeContext.get index).1 = name) :
    erase (endpointInstance source k σ valid operand) =
      erase (σ (metaIndex (language.rewrites.get n) source.left.spec index)) := by
  obtain ⟨term, operandIs, heq⟩ := premiseOperand_heq source.left (source.premises k).found valid operand
  have same : operand.spec = source.left.spec := Option.some.inj (operand.attached.symm.trans source.left.attached)
  have moved : operand.locals = (source.premises k).step.binders := by
    have context := operand.atBinders
    rw [RuleBinding.siteBinders?_scopedStep _ k.val (source.premises k).step (source.premises k).found endpoint
      valid] at context
    exact (Option.some.inj context).symm
  have distinct : ((language.rewrites.get n).typeContext.map Prod.fst).Nodup := by
    have admitted := source.left.admitted
    simp only [RuleBinding.admittedFor, Bool.and_eq_true, decide_eq_true_eq] at admitted
    exact admitted.1.1.1.1.1
  have arity : (metaArities (language := language) (language.rewrites.get n) source.left.spec).get
      (metaIndex (language.rewrites.get n) source.left.spec index) = ([], ((language.rewrites.get n).typeContext.get
        index).2) := by
    rw [metaArities_get, indexed, noDependencies]
    rfl
  have bodyClosed := Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_wellScoped
    (σ (metaIndex (language.rewrites.get n) source.left.spec index))
  have noBinders : ((metaArities (language := language) (language.rewrites.get n) source.left.spec).get
      (metaIndex (language.rewrites.get n) source.left.spec index)).1.length = 0 := by
    rw [arity]
    rfl
  rw [noBinders] at bodyClosed
  have held : ScopedRuleMatching.lookup (totalAssignment (language.rewrites.get n) source.left.spec
      (ContextualAssignment.ofClosed σ [])) name =
        some ⟨[], 0, erase (σ (metaIndex (language.rewrites.get n) source.left.spec index))⟩ := by
    have found := lookup_totalAssignment (ContextualAssignment.ofClosed σ []) distinct index
    rw [indexed] at found
    rw [found, ContextualAssignment.ofClosed,
      Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence.contextualValue_ofClosed_empty]
    simp only [Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching.bodyValue, arity]
  have read := operand.premise_endpoint (source.premises k).found valid
    (totalAssignment (language.rewrites.get n) operand.spec
      (alignBodies same.symm (ContextualAssignment.ofClosed σ [])))
    (alignBodies same.symm (ContextualAssignment.ofClosed σ [])) (capturesOutputs_total _ distinct _)
  rw [named, empty, totalAssignment_align] at read
  rw [← same] at noArguments
  have computed := instantiateAt?_fvar_closed held noArguments bodyClosed
  simp only [List.length_nil, Pattern.eraseBinderMetadata] at read
  unfold endpointInstance
  rw [operandIs, instantiate_includeBodies, strip_include, erase_instantiate_of_heq same moved empty heq σ]
  exact Option.some.inj (read.symm.trans computed)

end Endpoints

/-! ## The congruence class -/

section Class

open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- **The endpoints of a congruence premise**: a step premise without local binders, from a metavariable to a
metavariable. -/
def congruenceEndpoints : Premise → Option (String × String)
  | .scopedStep ⟨[], _, .fvar source, .fvar target⟩ => some (source, target)
  | _ => none

theorem congruenceEndpoints_eq_some {premise : Premise} {x y : String} :
    congruenceEndpoints premise = some (x, y) ↔ ∃ ρ, premise = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ := by
  constructor
  · intro found
    unfold congruenceEndpoints at found
    split at found
    · simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨_, rfl⟩
    · cases found
  · rintro ⟨ρ, rfl⟩
    rfl

/-- The targets of a rule's congruence premises, in order. -/
def congruenceTargets (rule : RewriteRule) : List String :=
  rule.premises.filterMap fun premise => (congruenceEndpoints premise).map Prod.snd

/-- Whether the left side of a rule that reads reads a metavariable. -/
def leftReads (source : Authored language n ty) (name : String) : Bool :=
  source.left.compiled.inputOccurrences.any fun input => inputName input == name

/-- **A congruence premise of a rule that reads**: a step without local binders from a metavariable the left side
reads outside binders to a fresh metavariable, both without dependencies and read without arguments there. -/
def congruencePremise (source : Authored language n ty) (k : Fin (language.rewrites.get n).premises.length) :
    Bool :=
  match congruenceEndpoints ((language.rewrites.get n).premises.get k) with
  | some (x, y) =>
      leftReads source x && captureDepth x 0 (language.rewrites.get n).left == some 0 &&
        RuleBinding.dependencies? source.left.spec x == some [] &&
        RuleBinding.dependencies? source.left.spec y == some [] &&
        RuleBinding.arguments? (language.rewrites.get n) source.left.spec x (.premise k.val 0 0) [] == some [] &&
        RuleBinding.arguments? (language.rewrites.get n) source.left.spec y (.premise k.val 0 1) [] == some [] &&
        !((language.rewrites.get n).left.freeFvarNames.contains y) && !(leftReads source y) &&
        ((language.rewrites.get n).typeContext.map Prod.fst).contains y
  | none => false

/-- **A rule of the congruence class**: every premise is a congruence premise, the targets are distinct, the right
side uses only metavariables the left side reads and the targets, and carries no binder label. -/
def congruenceRule (source : Authored language n ty) : Bool :=
  (List.finRange (language.rewrites.get n).premises.length).all (congruencePremise source) &&
    decide (congruenceTargets (language.rewrites.get n)).Nodup &&
    (language.rewrites.get n).right.freeFvarNames.all (fun name =>
      leftReads source name || (congruenceTargets (language.rewrites.get n)).contains name) &&
    (language.rewrites.get n).right.hasCanonicalBinderMetadata

/-- What a congruence premise provides. -/
theorem congruencePremise_spec {source : Authored language n ty}
    {k : Fin (language.rewrites.get n).premises.length} (checked : congruencePremise source k = true) :
    ∃ x y ρ, (language.rewrites.get n).premises.get k = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ ∧
      leftReads source x = true ∧ captureDepth x 0 (language.rewrites.get n).left = some 0 ∧
      RuleBinding.dependencies? source.left.spec x = some [] ∧
      RuleBinding.dependencies? source.left.spec y = some [] ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec x (.premise k.val 0 0) [] = some [] ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec y (.premise k.val 0 1) [] = some [] ∧
      y ∉ (language.rewrites.get n).left.freeFvarNames ∧ leftReads source y = false ∧
      y ∈ (language.rewrites.get n).typeContext.map Prod.fst := by
  unfold congruencePremise at checked
  cases found : congruenceEndpoints ((language.rewrites.get n).premises.get k) with
  | none =>
      rw [found] at checked
      cases checked
  | some pair =>
      obtain ⟨x, y⟩ := pair
      rw [found] at checked
      obtain ⟨ρ, shape⟩ := congruenceEndpoints_eq_some.mp found
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_any_beq,
        List.any_eq_true, List.any_eq_false] at checked
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨reads, captured⟩, sourceFree⟩, targetFree⟩, sourceArguments⟩, targetArguments⟩, fresh⟩,
        unread⟩, declared⟩ := checked
      refine ⟨x, y, ρ, shape, reads, captured, sourceFree, targetFree, sourceArguments, targetArguments, ?_, unread,
        ?_⟩
      · intro inside
        exact fresh y inside (by simp)
      · obtain ⟨other, member, same⟩ := declared
        exact same ▸ member

end Class

/-! ## Contextual values of metavariables without dependencies, outside binders -/

section Values

/-- A metavariable without dependencies, captured outside binders, has its value as the body of its contextual
value. -/
theorem contextualValue?_eq_of_root {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {ambient : Nat} {name : String} {value : Pattern} {contextual : RuleBinding.ContextualValue}
    (noDependencies : RuleBinding.dependencies? spec name = some [])
    (atRoot : (captureDepth name 0 sites).getD 0 = 0)
    (read : DeclaredInstantiation.contextualValue? rule spec sites ambient name value = some contextual) :
    contextual = ⟨[], ambient, value⟩ := by
  obtain ⟨dependencies, binding, declared, -, recovered⟩ :=
    DeclaredInstantiation.recoverValue?_of_contextualValue? read
  rw [noDependencies] at declared
  obtain rfl := Option.some.inj declared
  rw [atRoot] at recovered
  obtain ⟨shape, -, -, forward⟩ := RuleBinding.recoverValue?_instance recovered
  have identity : RuleBinding.occurrenceAssignment 0 0 binding = Pattern.bvar := by
    funext index
    simp [RuleBinding.occurrenceAssignment]
  simp only [List.length_nil] at forward
  rw [identity, ContextSubstitution.substitute_id] at forward
  rw [shape, forward]

/-- A closed value of a metavariable without dependencies, captured outside binders and read without arguments at
its binding occurrence, is its own contextual value in the empty ambient context. -/
theorem contextualValue?_of_closed {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern}
    {name : String} {value : Pattern} (noDependencies : RuleBinding.dependencies? spec name = some [])
    (atRoot : (captureDepth name 0 sites).getD 0 = 0)
    (bound : DeclaredInstantiation.bindingArguments? rule spec 0 name = some [])
    (closed : value.isWellScopedAt 0 = true) :
    DeclaredInstantiation.contextualValue? rule spec sites 0 name value = some ⟨[], 0, value⟩ := by
  have reach : value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ 0 := by
    have := (Pattern.isWellScopedAt_iff_looseBVarRange_le 0 value).mp closed
    omega
  rw [DeclaredInstantiation.contextualValue?_eq_recoverValue? reach, noDependencies, atRoot]
  simp only [Option.bind_some, bound]
  have same : ContextSubstitution.substitute (RuleBinding.recoveryAssignment 0 0 0 []) value = value :=
    (ContextSubstitution.substitute_congr_of_isWellScopedAt (second := Pattern.bvar)
      (fun index below => absurd below (Nat.not_lt_zero _)) closed).trans (ContextSubstitution.substitute_id value)
  unfold RuleBinding.recoverValue?
  simp [closed, RuleBinding.variableSpine?, same, instantiateValue?_closed closed]

mutual
/-- A metavariable that does not occur in a pattern has no first occurrence there. -/
theorem firstOccurrence?_eq_none {name : String} :
    ∀ (pattern : Pattern), name ∉ pattern.freeFvarNames → DeclaredInstantiation.firstOccurrence? name pattern = none
  | .bvar _, _ => rfl
  | .fvar other, absent => by
      simp only [Pattern.freeFvarNames, List.mem_singleton] at absent
      have differ : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => absent same.symm
      rw [DeclaredInstantiation.firstOccurrence?, differ]
      rfl
  | .apply _ arguments, absent => by
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at absent
      simp only [DeclaredInstantiation.firstOccurrence?]
      exact firstOccurrenceList?_eq_none 0 arguments absent
  | .lambda _ body, absent => by
      simp only [Pattern.freeFvarNames] at absent
      simp [DeclaredInstantiation.firstOccurrence?, firstOccurrence?_eq_none body absent]
  | .multiLambda _ _ body, absent => by
      simp only [Pattern.freeFvarNames] at absent
      simp [DeclaredInstantiation.firstOccurrence?, firstOccurrence?_eq_none body absent]
  | .subst body replacement, absent => by
      simp only [Pattern.freeFvarNames, List.mem_append, not_or] at absent
      simp [DeclaredInstantiation.firstOccurrence?, firstOccurrence?_eq_none body absent.1,
        firstOccurrence?_eq_none replacement absent.2]
  | .collection _ elements rest, absent => by
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_append, not_or] at absent
      simp only [DeclaredInstantiation.firstOccurrence?, firstOccurrenceList?_eq_none 0 elements absent.1]
      cases rest with
      | none => rfl
      | some other =>
          have outside : ¬name = other := by simpa using absent.2
          have differ : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => outside same.symm
          simp [differ]

/-- A metavariable that occurs in no pattern of a list has no first occurrence there. -/
theorem firstOccurrenceList?_eq_none {name : String} :
    ∀ (index : Nat) (patterns : List Pattern), name ∉ patterns.flatMap Pattern.freeFvarNames →
      DeclaredInstantiation.firstOccurrenceList? name index patterns = none
  | _, [], _ => rfl
  | index, pattern :: patterns, absent => by
      simp only [List.flatMap_cons, List.mem_append, not_or] at absent
      simp [DeclaredInstantiation.firstOccurrenceList?, firstOccurrence?_eq_none pattern absent.1,
        firstOccurrenceList?_eq_none (index + 1) patterns absent.2]
end

/-- A metavariable outside the left side receives no argument at its binding occurrence outside binders. -/
theorem bindingArguments?_of_not_mem {rule : RewriteRule} {spec : RuleBindingSpec} {name : String}
    (absent : name ∉ rule.left.freeFvarNames) :
    DeclaredInstantiation.bindingArguments? rule spec 0 name = some [] := by
  simp [DeclaredInstantiation.bindingArguments?, firstOccurrence?_eq_none rule.left absent,
    CaptureBindingSpec.captureSpine]

end Values

/-! ## The reference step of a congruence rule -/

section Reference

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct?)

/-- A rule binds a metavariable of its left side where the left side does. -/
theorem captureDepth_captureSites_of_left {rule : RewriteRule} {name : String} {depth : Nat}
    (found : captureDepth name 0 rule.left = some depth) :
    captureDepth name 0 (ReferenceStep.captureSites rule) = some depth := by
  obtain ⟨rest, same⟩ := ReferenceStep.captureSitesOf_head rule.left rule.premises
  rw [ReferenceStep.captureSites, same, ReferenceStep.captureDepth_sites, found]
  rfl

/-- Sites binding targets outside binders bind nothing deeper. -/
theorem captureDepthList_roots : ∀ (extra : List Pattern), (∀ site ∈ extra, ∃ y, site = .multiLambda 0 [] (.fvar y)) →
    ∀ name, (captureDepthList name 0 extra).getD 0 = 0
  | [], _, _ => rfl
  | site :: extra, roots, name => by
      obtain ⟨y, rfl⟩ := roots site List.mem_cons_self
      have later := captureDepthList_roots extra (fun other member => roots other (List.mem_cons_of_mem _ member)) name
      by_cases same : y = name
      · subst same
        simp [captureDepthList, captureDepth]
      · have differ : (y == name) = false := beq_eq_false_iff_ne.mpr same
        simpa [captureDepthList, captureDepth, differ] using later

/-- **Congruence premises bind their targets outside binders**, when their sources are bound there. -/
theorem foldl_premiseSites_congruence {matched : Pattern} :
    ∀ (premises : List Premise) (sites : List Pattern),
      (∀ premise ∈ premises, ∃ x y ρ, premise = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ ∧
        captureDepth x 0 matched = some 0) →
      (∀ site ∈ sites, ∃ y, site = .multiLambda 0 [] (.fvar y)) →
      ∃ extra : List Pattern, (∀ site ∈ extra, ∃ y, site = .multiLambda 0 [] (.fvar y)) ∧
        premises.foldl (fun acc premise => acc ++ ReferenceStep.premiseSites acc premise) (matched :: sites) =
          matched :: extra
  | [], sites, _, roots => ⟨sites, roots, rfl⟩
  | premise :: premises, sites, congruence, roots => by
      obtain ⟨x, y, ρ, rfl, captured⟩ := congruence _ List.mem_cons_self
      have depth : ReferenceStep.stepDepth (.apply "" (matched :: sites))
          (.scopedStep ⟨[], ρ, .fvar x, .fvar y⟩) = 0 := by
        simp [ReferenceStep.stepDepth, ReferenceStep.inPlaceDepth, ReferenceStep.captureDepth_sites, captured]
      have later := foldl_premiseSites_congruence premises (sites ++ [.multiLambda 0 [] (.fvar y)])
        (fun other member => congruence other (List.mem_cons_of_mem _ member)) (by
          intro site member
          rcases List.mem_append.mp member with old | new
          · exact roots site old
          · exact ⟨y, by simpa using new⟩)
      simp only [List.foldl_cons, ReferenceStep.premiseSites, depth, List.cons_append]
      exact later

/-- **At a congruence rule, the binding sites read a metavariable's capture as its left side does.** -/
theorem captureDepth_captureSites_congruence {rule : RewriteRule}
    (congruence : ∀ premise ∈ rule.premises, ∃ x y ρ, premise = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ ∧
      captureDepth x 0 rule.left = some 0) (name : String) :
    (captureDepth name 0 (ReferenceStep.captureSites rule)).getD 0 = (captureDepth name 0 rule.left).getD 0 := by
  obtain ⟨extra, roots, sites⟩ := foldl_premiseSites_congruence rule.premises [] congruence (by simp)
  simp only [ReferenceStep.captureSites, ReferenceStep.captureSitesOf, sites, ReferenceStep.captureDepth_sites]
  cases captureDepth name 0 rule.left with
  | some depth => rfl
  | none => simpa using captureDepthList_roots extra roots name

/-- At a congruence rule, contextual values are read at the binding sites as at the left side. -/
theorem contextualValue?_captureSites_congruence {rule : RewriteRule} (spec : RuleBindingSpec)
    (congruence : ∀ premise ∈ rule.premises, ∃ x y ρ, premise = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ ∧
      captureDepth x 0 rule.left = some 0) :
    DeclaredInstantiation.contextualValue? rule spec (ReferenceStep.captureSites rule) =
      DeclaredInstantiation.contextualValue? rule spec rule.left := by
  funext ambient name value
  simp only [DeclaredInstantiation.contextualValue?, captureDepth_captureSites_congruence congruence]

/-- Bindings whose values all have contextual values in the empty ambient context have empty support. -/
theorem support_eq_zero_of_fits {rule : RewriteRule} {spec : RuleBindingSpec} {sites : Pattern} :
    ∀ {bindings : Bindings},
      (∀ entry ∈ bindings, (DeclaredInstantiation.contextualValue? rule spec sites 0 entry.1 entry.2).isSome) →
      DeclaredInstantiation.support sites bindings = 0
  | [], _ => rfl
  | entry :: rest, fits => by
      have here : entry.2.looseBVarRange - (captureDepth entry.1 0 sites).getD 0 = 0 := by
        obtain ⟨contextual, read⟩ := Option.isSome_iff_exists.mp (fits entry List.mem_cons_self)
        exact reach_eq_zero_of_contextualValue? read
      have later := support_eq_zero_of_fits fun other member => fits other (List.mem_cons_of_mem _ member)
      change max _ (DeclaredInstantiation.support _ rest) = 0
      rw [here, later]
      rfl

/-- **The reference reduct is the scoped reduct**, at any rule with a declaration whose right side carries no
collection rest: bindings of a closed term, whose contextual values at the binding sites an assignment holds at
the right side's metavariables, give the reduct the scoped reading gives there, whenever it has one. -/
theorem ruleReduct?_eq_of_reduct?_at {rule : RewriteRule} {spec : RuleBindingSpec}
    (declared : rule.bindings = some spec) (restFree : rule.right.restFree = true) {bindings : Bindings}
    (fits : ∀ entry ∈ bindings, (DeclaredInstantiation.contextualValue? rule spec (ReferenceStep.captureSites rule) 0
      entry.1 entry.2).isSome)
    {raw : ScopedRuleMatching.Assignment}
    (agree : ∀ name ∈ rule.right.freeFvarNames, ScopedRuleMatching.lookup raw name =
      (bindings.lookup name).bind
        (DeclaredInstantiation.contextualValue? rule spec (ReferenceStep.captureSites rule) 0 name))
    {result : Pattern} (reduced : reduct? rule spec 0 raw = some result) :
    ReferenceStep.ruleReduct? rule bindings = some result := by
  have atZero : DeclaredInstantiation.declaredReduct? rule spec (ReferenceStep.captureSites rule) 0 bindings =
      reduct? rule spec 0 raw := by
    unfold DeclaredInstantiation.declaredReduct? reduct?
    refine ScopedRuleMatching.instantiateAt?_congr rule spec 0 .right [] 0 _ _ rule.right fun name inside => ?_
    rw [DeclaredInstantiation.lookup_assignment, agree name inside]
    simp only [Bindings.lookup]
    cases bindings.find? (·.1 == name) <;> rfl
  have atSupport : DeclaredInstantiation.declaredReduct? rule spec (ReferenceStep.captureSites rule)
      (DeclaredInstantiation.support (ReferenceStep.captureSites rule) bindings) bindings = some result := by
    rw [support_eq_zero_of_fits fits, atZero, reduced]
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

/-- A binding list reads the value of an entry its lookup finds. -/
theorem find?_of_lookup {bindings : Bindings} {name : String} {value : Pattern}
    (found : bindings.lookup name = some value) : ∃ key, bindings.find? (·.1 == name) = some (key, value) := by
  unfold Bindings.lookup at found
  obtain ⟨entry, entryFound, valueIs⟩ := Option.map_eq_some_iff.mp found
  exact ⟨entry.1, by rw [entryFound, ← valueIs]⟩

/-- **The premises of a congruence rule hold** from bindings holding each source's value and no target, when each
source steps to its target's value: each premise binds its target to that value. -/
theorem premisesValid_congruence {relEnv : Engine.RelationEnv} {language : LanguageDef.Source} {sites : Pattern} :
    ∀ (premises : List Premise) (steps : List (String × Pattern × String × Pattern)) (bindings : Bindings),
      List.Forall₂ (fun premise (step : String × Pattern × String × Pattern) =>
          (∃ ρ, premise = .scopedStep ⟨[], ρ, .fvar step.1, .fvar step.2.2.1⟩) ∧
            captureDepth step.1 0 sites = some 0 ∧
            ReferenceStep.Fixed.Step relEnv language step.2.1 step.2.2.2) premises steps →
      (∀ step ∈ steps, bindings.lookup step.1 = some step.2.1) →
      (∀ step ∈ steps, bindings.lookup step.2.2.1 = none) →
      (steps.map fun step => step.2.2.1).Nodup →
      (∀ step ∈ steps, ∀ other ∈ steps, step.1 ≠ other.2.2.1) →
      ∃ witnesses, ReferenceStep.Fixed.PremisesValid relEnv language sites bindings premises witnesses
        ((steps.map fun step => (step.2.2.1, step.2.2.2)).reverse ++ bindings)
  | _, _, bindings, .nil, _, _, _, _ => ⟨[], by simpa using ReferenceStep.Inputs.PremisesValid.nil (input := .literal) bindings⟩
  | premise :: premises, (x, value, y, candidate) :: steps, bindings, .cons ⟨⟨ρ, shape⟩, captured, ⟨witness, valid⟩⟩
        rest, sources, targets, distinct, apart => by
      subst shape
      have sourceFound := find?_of_lookup (sources _ List.mem_cons_self)
      obtain ⟨key, keyFound⟩ := sourceFound
      have moved : ReferenceStep.applyBindingsMoved? sites bindings
          (ReferenceStep.stepDepth sites (.scopedStep ⟨[], ρ, .fvar x, .fvar y⟩)) (.fvar x) = some value := by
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
        ⟨premisesValid_congruence premises steps ((y, candidate) :: bindings) rest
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

end Reference

/-! ## The two sides at closed bodies -/

section Sides

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct? matchAt)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (AuthoredSchema
  AuthoredOutputSchema)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (scopedInstantiation
  ContextualCapturesInputs scopedInstantiation_ofClosed_empty)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientMatching (elaborateAuthoredSchema?_matching
  contextualAgreesInputs_empty)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- The names of a rule's metavariables are distinct, for a rule that reads. -/
theorem typeContext_nodup (source : Authored language n ty) :
    ((language.rewrites.get n).typeContext.map Prod.fst).Nodup := by
  have admitted := source.left.admitted
  simp only [RuleBinding.admittedFor, Bool.and_eq_true, decide_eq_true_eq] at admitted
  exact admitted.1.1.1.1.1

/-- **A closed typed instance of the left side is matched by the scoped matcher**, which captures the typed
bodies at every input occurrence. -/
theorem raw_match_of_instance {source : Authored language n ty} (read : Authored.read language n ty = some source)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) :
    ∃ raw ∈ matchRuleAt (language.rewrites.get n) source.left.spec 0
        (erase (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term)),
      ContextualCapturesInputs source.left.compiled.inputOccurrences raw (ContextualAssignment.ofClosed σ []) := by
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
  exact ⟨raw, (hits raw).mpr hit, observed.captures raw hit⟩

/-- The right side, as the compilation reads it, is its output schema moved to the left side's declaration. -/
theorem outputTerm_heq (left : AuthoredSchema language n .left ty) (right : AuthoredOutputSchema language n .right ty) :
    HEq (outputTerm left right) right.compiled.term := by
  unfold outputTerm
  simp only [eq_mp_eq_cast]
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- **The scoped reduct at the assignment of every metavariable is the erasure of the typed right side**, for a rule
that reads with a right side without binder labels. -/
theorem reduct?_totalAssignment {source : Authored language n ty}
    (canonical : (language.rewrites.get n).right.hasCanonicalBinderMetadata = true)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) :
    reduct? (language.rewrites.get n) source.left.spec 0
        (totalAssignment (language.rewrites.get n) source.left.spec (ContextualAssignment.ofClosed σ [])) =
      some (erase (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right))) := by
  have same : source.right.spec = source.left.spec :=
    Option.some.inj (source.right.attached.symm.trans source.left.attached)
  have reduced := source.right.reduct canonical
    (totalAssignment (language.rewrites.get n) source.right.spec
      (alignBodies same.symm (ContextualAssignment.ofClosed σ [])))
    (alignBodies same.symm (ContextualAssignment.ofClosed σ [])) (capturesOutputs_total _ (typeContext_nodup source) _)
  rw [totalAssignment_align, ← erase_instantiate_of_heq same (Option.some.inj source.right.atBinders.symm) rfl
    (outputTerm_heq source.left source.right) σ] at reduced
  rw [same] at reduced
  simpa only [List.length_nil] using reduced

end Sides

/-! ## Lists by index -/

section Lists

/-- Two lists given by functions on one index are related pointwise when their entries are. -/
theorem forall₂_ofFn {α β : Type} {R : α → β → Prop} {k : Nat} {f : Fin k → α} {g : Fin k → β}
    (related : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i hi _ => ?_⟩
  simpa using related ⟨i, by simpa using hi⟩

/-- Filtering a list by a function defined at each entry maps it. -/
theorem filterMap_eq_map_of_defined {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, defined => by
      simp [defined a List.mem_cons_self,
        filterMap_eq_map_of_defined fun b member => defined b (List.mem_cons_of_mem _ member)]

mutual
/-- A metavariable that does not occur in a pattern is captured nowhere in it. -/
theorem captureDepth_eq_none_of_not_mem {name : String} :
    ∀ (depth : Nat) (pattern : Pattern), name ∉ pattern.freeFvarNames → captureDepth name depth pattern = none
  | _, .bvar _, _ => rfl
  | depth, .fvar other, absent => by
      simp only [Pattern.freeFvarNames, List.mem_singleton] at absent
      have differ : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => absent same.symm
      simp [captureDepth, differ]
  | depth, .apply _ arguments, absent => by
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap] at absent
      simp only [captureDepth]
      exact captureDepthList_eq_none_of_not_mem depth arguments absent
  | depth, .lambda _ body, absent => by
      simp only [Pattern.freeFvarNames] at absent
      simp only [captureDepth]
      exact captureDepth_eq_none_of_not_mem (depth + 1) body absent
  | depth, .multiLambda arity _ body, absent => by
      simp only [Pattern.freeFvarNames] at absent
      simp only [captureDepth]
      exact captureDepth_eq_none_of_not_mem (depth + arity) body absent
  | depth, .subst body replacement, absent => by
      simp only [Pattern.freeFvarNames, List.mem_append, not_or] at absent
      simp [captureDepth, captureDepth_eq_none_of_not_mem (depth + 1) body absent.1,
        captureDepth_eq_none_of_not_mem depth replacement absent.2]
  | depth, .collection _ elements rest, absent => by
      simp only [Pattern.freeFvarNames, Pattern.freeFvarNamesList_eq_flatMap, List.mem_append, not_or] at absent
      simp only [captureDepth, captureDepthList_eq_none_of_not_mem depth elements absent.1]
      cases rest with
      | none => rfl
      | some other =>
          have outside : ¬name = other := by simpa using absent.2
          have differ : (other == name) = false := beq_eq_false_iff_ne.mpr fun same => outside same.symm
          simp [differ]

/-- A metavariable that occurs in no pattern of a list is captured nowhere in it. -/
theorem captureDepthList_eq_none_of_not_mem {name : String} :
    ∀ (depth : Nat) (patterns : List Pattern), name ∉ patterns.flatMap Pattern.freeFvarNames →
      captureDepthList name depth patterns = none
  | _, [], _ => rfl
  | depth, pattern :: patterns, absent => by
      simp only [List.flatMap_cons, List.mem_append, not_or] at absent
      simp [captureDepthList, captureDepth_eq_none_of_not_mem depth pattern absent.1,
        captureDepthList_eq_none_of_not_mem depth patterns absent.2]
end

end Lists

/-! ## Soundness at a rule -/

section Soundness

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct?)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (ContextualCapturesInputs
  contextualValue_ofClosed_empty)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching (bodyValue)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- What a congruence premise of a rule that reads provides at its endpoints. -/
theorem premise_endpoints {source : Authored language n ty} {k : Fin (language.rewrites.get n).premises.length}
    (checked : congruencePremise source k = true) :
    ∃ (x y : String) (ρ : TypeExpr) (ix iy : Fin (language.rewrites.get n).typeContext.length),
      (language.rewrites.get n).premises.get k = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ ∧
      (source.premises k).step = ⟨[], ρ, .fvar x, .fvar y⟩ ∧
      ((language.rewrites.get n).typeContext.get ix).1 = x ∧
      ((language.rewrites.get n).typeContext.get iy).1 = y ∧
      (∃ input ∈ source.left.compiled.inputOccurrences, inputName input = x ∧
        inputIndex input = metaIndex (language.rewrites.get n) source.left.spec ix) ∧
      captureDepth x 0 (language.rewrites.get n).left = some 0 ∧
      RuleBinding.dependencies? source.left.spec x = some [] ∧
      RuleBinding.dependencies? source.left.spec y = some [] ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec x (.premise k.val 0 0) [] = some [] ∧
      RuleBinding.arguments? (language.rewrites.get n) source.left.spec y (.premise k.val 0 1) [] = some [] ∧
      y ∉ (language.rewrites.get n).left.freeFvarNames ∧ leftReads source x = true ∧
      leftReads source y = false := by
  obtain ⟨x, y, ρ, shape, reads, captured, sourceFree, targetFree, sourceArguments, targetArguments, fresh, unread,
    declared⟩ := congruencePremise_spec checked
  have stepIs : (source.premises k).step = ⟨[], ρ, .fvar x, .fvar y⟩ := by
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
  exact ⟨x, y, ρ, compiled.compiled.index, iy, shape, stepIs, xNamed, iyNamed,
    ⟨⟨site, locals, path, name, sort, compiled⟩, member, named, rfl⟩, captured, sourceFree, targetFree,
    sourceArguments, targetArguments, fresh, reads, unread⟩

/-- At closed bodies, a metavariable without dependencies has a closed body and holds its erasure. -/
theorem closed_body (source : Authored language n ty)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) (j : Fin (language.rewrites.get n).typeContext.length) {name : String}
    (named : ((language.rewrites.get n).typeContext.get j).1 = name)
    (free : RuleBinding.dependencies? source.left.spec name = some []) :
    (erase (σ (metaIndex (language.rewrites.get n) source.left.spec j))).isWellScopedAt 0 = true ∧
      contextualValue (ContextualAssignment.ofClosed σ [] (metaIndex (language.rewrites.get n) source.left.spec j)) =
        ⟨[], 0, erase (σ (metaIndex (language.rewrites.get n) source.left.spec j))⟩ := by
  have arity : (metaArities (language := language) (language.rewrites.get n) source.left.spec).get
      (metaIndex (language.rewrites.get n) source.left.spec j) =
        ([], ((language.rewrites.get n).typeContext.get j).2) := by
    rw [metaArities_get, named, free]
    rfl
  have bodyScoped := Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_wellScoped
    (σ (metaIndex (language.rewrites.get n) source.left.spec j))
  have noBinders : ((metaArities (language := language) (language.rewrites.get n) source.left.spec).get
      (metaIndex (language.rewrites.get n) source.left.spec j)).1.length = 0 := by
    rw [arity]
    rfl
  rw [noBinders] at bodyScoped
  refine ⟨bodyScoped, ?_⟩
  rw [ContextualAssignment.ofClosed, contextualValue_ofClosed_empty]
  simp only [bodyValue, arity]

/-- A metavariable the left side reads holds, in a reference match that agrees with a scoped match capturing
closed bodies, a value whose contextual value is that of its body. -/
theorem left_holds {source : Authored language n ty}
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) {raw : ScopedRuleMatching.Assignment} {initial : Bindings}
    (agree : ∀ name, ScopedRuleMatching.lookup raw name =
      (initial.lookup name).bind (DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
        (language.rewrites.get n).left 0 name))
    (rawCaptures : ContextualCapturesInputs source.left.compiled.inputOccurrences raw
      (ContextualAssignment.ofClosed σ [])) :
    ∀ input ∈ source.left.compiled.inputOccurrences, ∃ value,
      initial.lookup (inputName input) = some value ∧
        DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
          (language.rewrites.get n).left 0 (inputName input) value =
          some (contextualValue (ContextualAssignment.ofClosed σ [] (inputIndex input))) := by
  intro input member
  have held := (agree (inputName input)).symm.trans (rawCaptures input member)
  cases bound : initial.lookup (inputName input) with
  | none => rw [bound] at held; cases held
  | some value =>
      rw [bound, Option.bind_some] at held
      exact ⟨value, rfl, held⟩

/-- A metavariable without dependencies that the left side reads at its root scope holds, in such a reference
match, the erasure of its body. -/
theorem source_value {source : Authored language n ty}
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) {raw : ScopedRuleMatching.Assignment} {initial : Bindings}
    (agree : ∀ name, ScopedRuleMatching.lookup raw name =
      (initial.lookup name).bind (DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
        (language.rewrites.get n).left 0 name))
    (rawCaptures : ContextualCapturesInputs source.left.compiled.inputOccurrences raw
      (ContextualAssignment.ofClosed σ []))
    {x : String} {ix : Fin (language.rewrites.get n).typeContext.length}
    (reads : ∃ input ∈ source.left.compiled.inputOccurrences, inputName input = x ∧
      inputIndex input = metaIndex (language.rewrites.get n) source.left.spec ix)
    (named : ((language.rewrites.get n).typeContext.get ix).1 = x)
    (captured : captureDepth x 0 (language.rewrites.get n).left = some 0)
    (free : RuleBinding.dependencies? source.left.spec x = some []) :
    initial.lookup x = some (erase (σ (metaIndex (language.rewrites.get n) source.left.spec ix))) := by
  obtain ⟨input, member, inputNamed, indexed⟩ := reads
  obtain ⟨value, bound, read⟩ := left_holds σ agree rawCaptures input member
  rw [inputNamed] at bound read
  rw [indexed, (closed_body source σ ix named free).2] at read
  have atRoot : (captureDepth x 0 (language.rewrites.get n).left).getD 0 = 0 := by rw [captured]; rfl
  have same := contextualValue?_eq_of_root free atRoot read
  simp only [RuleBinding.ContextualValue.mk.injEq, true_and] at same
  rw [bound, same]

/-- The targets of a rule whose premises have the congruence shape, in their order. -/
theorem congruenceTargets_eq_ofFn {rule : RewriteRule} {x y : Fin rule.premises.length → String}
    {ρ : Fin rule.premises.length → TypeExpr}
    (shape : ∀ k, rule.premises.get k = .scopedStep ⟨[], ρ k, .fvar (x k), .fvar (y k)⟩) :
    congruenceTargets rule = List.ofFn y := by
  have endpointsAre : ∀ k, congruenceEndpoints (rule.premises.get k) = some (x k, y k) :=
    fun k => congruenceEndpoints_eq_some.mpr ⟨ρ k, shape k⟩
  unfold congruenceTargets
  rw [filterMap_eq_map_of_defined (g := fun premise => ((congruenceEndpoints premise).getD ("", "")).2)]
  · conv_lhs => rw [← List.ofFn_getElem (xs := rule.premises)]
    rw [List.map_ofFn]
    congr 1
    funext k
    show ((congruenceEndpoints (rule.premises.get k)).getD ("", "")).2 = y k
    rw [endpointsAre k]
    rfl
  · intro premise member
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp member
    rw [endpointsAre k]
    rfl

/-- **The reference reduct of a congruence rule.** The reference match of the left side's instance, after each
premise target is bound to the erasure of its body, reduces to the erasure of the instance of the right side, when
the reference match agrees with a scoped match that captures the bodies. -/
theorem ruleReduct?_congruence {source : Authored language n ty} (congruence : congruenceRule source = true)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec))
    {x y : Fin (language.rewrites.get n).premises.length → String}
    {ρ : Fin (language.rewrites.get n).premises.length → TypeExpr}
    {iy : Fin (language.rewrites.get n).premises.length → Fin (language.rewrites.get n).typeContext.length}
    (shape : ∀ k, (language.rewrites.get n).premises.get k = .scopedStep ⟨[], ρ k, .fvar (x k), .fvar (y k)⟩)
    (captured : ∀ k, captureDepth (x k) 0 (language.rewrites.get n).left = some 0)
    (yNamed : ∀ k, ((language.rewrites.get n).typeContext.get (iy k)).1 = y k)
    (targetFree : ∀ k, RuleBinding.dependencies? source.left.spec (y k) = some [])
    (fresh : ∀ k, y k ∉ (language.rewrites.get n).left.freeFvarNames)
    {raw : ScopedRuleMatching.Assignment} {initial : Bindings}
    (initialMatched : initial ∈ ReferenceStep.matchRule (language.rewrites.get n)
      (erase (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term)))
    (agree : ∀ name, ScopedRuleMatching.lookup raw name =
      (initial.lookup name).bind (DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
        (language.rewrites.get n).left 0 name))
    (rawCaptures : ContextualCapturesInputs source.left.compiled.inputOccurrences raw
      (ContextualAssignment.ofClosed σ [])) :
    ReferenceStep.ruleReduct? (language.rewrites.get n)
        ((List.ofFn fun k => (y k, erase (σ (metaIndex (language.rewrites.get n) source.left.spec (iy k))))).reverse ++
          initial) =
      some (erase (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right))) := by
  have congruent := congruence
  simp only [congruenceRule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at congruent
  obtain ⟨⟨⟨_, targetsDistinct⟩, rightCovered⟩, canonical⟩ := congruent
  have distinct := typeContext_nodup source
  have premiseShape : ∀ premise ∈ (language.rewrites.get n).premises, ∃ x y ρ,
      premise = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ ∧ captureDepth x 0 (language.rewrites.get n).left = some 0 := by
    intro premise member
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp member
    exact ⟨x k, y k, ρ k, shape k, captured k⟩
  have sitesEq := contextualValue?_captureSites_congruence source.left.spec premiseShape
  have sourceClosed := Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_wellScoped
    (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term)
  rw [congruenceTargets_eq_ofFn shape] at targetsDistinct rightCovered
  let front : Bindings :=
    List.ofFn fun k => (y k, erase (σ (metaIndex (language.rewrites.get n) source.left.spec (iy k))))
  have frontKeys : front.map Prod.fst = List.ofFn y := by
    simp only [front, List.map_ofFn]
    rfl
  have initialKeys : ∀ entry ∈ initial, entry.1 ∈ (language.rewrites.get n).left.freeFvarNames :=
    fun entry member => keys_of_mem_matchPatternReading _ _ _ _ [] 0 initial initialMatched entry member
  have finalDistinct : ((front.reverse ++ initial).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_reverse, frontKeys, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr targetsDistinct,
      nodup_of_mem_matchPatternReading _ _ _ _ [] 0 initial initialMatched, ?_⟩
    intro a inFront b inInitial same
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp inFront)
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inInitial
    exact fresh k (same ▸ initialKeys entry member)
  have finalTarget : ∀ k, Bindings.lookup (front.reverse ++ initial) (y k) =
      some (erase (σ (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) := fun k =>
    lookup_of_nodup finalDistinct (entry := (y k, erase (σ (metaIndex (language.rewrites.get n)
      source.left.spec (iy k))))) (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩)))
  have finalLeft : ∀ name value, initial.lookup name = some value →
      Bindings.lookup (front.reverse ++ initial) name = some value := by
    intro name value bound
    obtain ⟨key, keyFound⟩ := find?_of_lookup bound
    have named : key = name := by simpa using List.find?_some keyFound
    exact lookup_of_nodup finalDistinct (entry := (name, value))
      (List.mem_append_right _ (named ▸ List.mem_of_find?_eq_some keyFound))
  have targetRoot : ∀ k,
      (captureDepth (y k) 0 (ReferenceStep.captureSites (language.rewrites.get n))).getD 0 = 0 := by
    intro k
    rw [captureDepth_captureSites_congruence premiseShape, captureDepth_eq_none_of_not_mem 0 _ (fresh k)]
    rfl
  have targetValue : ∀ k, DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
      (ReferenceStep.captureSites (language.rewrites.get n)) 0 (y k)
        (erase (σ (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) =
      some (contextualValue (ContextualAssignment.ofClosed σ [] (metaIndex (language.rewrites.get n)
        source.left.spec (iy k)))) := by
    intro k
    rw [(closed_body source σ (iy k) (yNamed k) (targetFree k)).2]
    exact contextualValue?_of_closed (targetFree k) (targetRoot k) (bindingArguments?_of_not_mem (fresh k))
      (closed_body source σ (iy k) (yNamed k) (targetFree k)).1
  have fits : ∀ entry ∈ front.reverse ++ initial, (DeclaredInstantiation.contextualValue? (language.rewrites.get n)
      source.left.spec (ReferenceStep.captureSites (language.rewrites.get n)) 0 entry.1 entry.2).isSome := by
    intro entry member
    rcases List.mem_append.mp member with inFront | inInitial
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp inFront)
      simp only [targetValue k, Option.isSome_some]
    · rw [sitesEq]
      exact fits_of_mem_matchRule source.left.attached initialMatched sourceClosed entry inInitial
  have agreeRight : ∀ name ∈ (language.rewrites.get n).right.freeFvarNames,
      ScopedRuleMatching.lookup (totalAssignment (language.rewrites.get n) source.left.spec
        (ContextualAssignment.ofClosed σ [])) name =
      (Bindings.lookup (front.reverse ++ initial) name).bind
        (DeclaredInstantiation.contextualValue? (language.rewrites.get n) source.left.spec
          (ReferenceStep.captureSites (language.rewrites.get n)) 0 name) := by
    intro name inside
    have covered := rightCovered name inside
    simp only [Bool.or_eq_true] at covered
    rcases covered with reads | isTarget
    · obtain ⟨input, member, named⟩ : ∃ input ∈ source.left.compiled.inputOccurrences, inputName input = name := by
        simpa [leftReads] using reads
      obtain ⟨value, bound, read⟩ := left_holds σ agree rawCaptures input member
      rw [named] at bound read
      rw [finalLeft name value bound, Option.bind_some, sitesEq, read]
      obtain ⟨site, locals, path, other, sort, compiled⟩ := input
      have indexName : ((language.rewrites.get n).typeContext.get compiled.compiled.index).1 = name :=
        named ▸ compiled.compiled.named
      have found := lookup_totalAssignment (ContextualAssignment.ofClosed σ []) distinct compiled.compiled.index
      rw [indexName] at found
      exact found
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.contains_iff_mem.mp isTarget)
      rw [finalTarget k, Option.bind_some, targetValue k]
      have found := lookup_totalAssignment (ContextualAssignment.ofClosed σ []) distinct (iy k)
      rw [yNamed k] at found
      exact found
  exact ruleReduct?_eq_of_reduct?_at source.left.attached (right_restFree source) fits agreeRight
    (reduct?_totalAssignment canonical σ)

/-- **Soundness at a rule of the congruence class.** When each premise's source instance steps to its target
instance, the instance of the left side steps to the instance of the right side, by the reference step at that
rule. -/
theorem step_of_premises {relEnv : Engine.RelationEnv} {source : Authored language n ty}
    (read : Authored.read language n ty = some source) (congruence : congruenceRule source = true)
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec))
    (premises : ∀ k : Fin (language.rewrites.get n).premises.length,
      ReferenceStep.Fixed.Step relEnv language (erase (endpointInstance source k σ (by decide) (source.premises k).source))
        (erase (endpointInstance source k σ (by decide) (source.premises k).target))) :
    ReferenceStep.Fixed.Step relEnv language (erase (Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term))
      (erase (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right))) := by
  have congruent := congruence
  simp only [congruenceRule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at congruent
  obtain ⟨⟨⟨allPremises, targetsDistinct⟩, _⟩, _⟩ := congruent
  choose x y ρ ix iy shape stepIs xNamed yNamed xInput captured sourceFree targetFree sourceArguments
    targetArguments fresh sourceReads targetUnread using
    fun k => premise_endpoints (source := source) (allPremises k (List.mem_finRange k))
  rw [congruenceTargets_eq_ofFn shape] at targetsDistinct
  obtain ⟨raw, matched, rawCaptures⟩ := raw_match_of_instance read σ
  obtain ⟨initial, initialMatched, agree⟩ := DeclaredInstantiation.matchRule_of_matchRuleAt source.left.attached matched
  -- The premise steps, at the bodies of their endpoints.
  have premiseSteps : ∀ k, ReferenceStep.Fixed.Step relEnv language
      (erase (σ (metaIndex (language.rewrites.get n) source.left.spec (ix k))))
      (erase (σ (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) := by
    intro k
    have stepped := premises k
    rw [erase_endpointInstance σ (by decide) (source.premises k).source (by rw [stepIs k]; rfl)
        (by rw [stepIs k]) (sourceFree k) (sourceArguments k) (ix k) (xNamed k),
      erase_endpointInstance σ (by decide) (source.premises k).target (by rw [stepIs k]; rfl)
        (by rw [stepIs k]) (targetFree k) (targetArguments k) (iy k) (yNamed k)] at stepped
    exact stepped
  -- The premises hold, binding each target to the erasure of its body.
  let steps : List (String × Pattern × String × Pattern) := List.ofFn fun k =>
    (x k, erase (σ (metaIndex (language.rewrites.get n) source.left.spec (ix k))), y k,
      erase (σ (metaIndex (language.rewrites.get n) source.left.spec (iy k))))
  have stepsTargets : (steps.map fun step => step.2.2.1) = List.ofFn y := by
    simp only [steps, List.map_ofFn]
    rfl
  obtain ⟨witnesses, premisesHold⟩ := premisesValid_congruence (relEnv := relEnv) (language := language)
    (sites := ReferenceStep.captureSites (language.rewrites.get n)) (language.rewrites.get n).premises steps initial
    (by
      conv_lhs => rw [← List.ofFn_getElem (xs := (language.rewrites.get n).premises)]
      refine forall₂_ofFn fun k => ⟨⟨ρ k, by rw [← List.get_eq_getElem]; exact shape k⟩,
        captureDepth_captureSites_of_left (captured k), premiseSteps k⟩)
    (by
      intro step member
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      exact source_value σ agree rawCaptures (xInput k) (xNamed k) (captured k) (sourceFree k))
    (by
      intro step member
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      exact lookup_eq_none_of_mem_matchRule initialMatched (fresh k))
    (by rw [stepsTargets]; exact targetsDistinct)
    (by
      intro step member other otherMember same
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp member
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp otherMember
      have reads := sourceReads k
      simp only at same
      rw [same, targetUnread j] at reads
      cases reads)
  have finalIs : (steps.map fun step => (step.2.2.1, step.2.2.2)) =
      List.ofFn fun k => (y k, erase (σ (metaIndex (language.rewrites.get n) source.left.spec (iy k)))) := by
    simp only [steps, List.map_ofFn]
    rfl
  rw [finalIs] at premisesHold
  exact ⟨.rule n initial witnesses, .rule (by simp) initialMatched premisesHold
    (ruleReduct?_congruence congruence σ shape captured yNamed targetFree fresh initialMatched agree rawCaptures)⟩

/-- **Soundness of the presentation for the congruence class.** When every rule that reads, at every result type,
is in the congruence class, a closed claim that holds is a reference step between the erasures, premises and all:
each derivation tree of the presentation is a reference derivation. -/
theorem holds_sound_congruence {relEnv : Engine.RelationEnv}
    (congruence : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      congruenceRule ((Authored.read language n ty).get read) = true)
    {s t : Term (signatureOf language) [] ty} (holds : (presentation language).Holds (objectClaim s t)) :
    ReferenceStep.Fixed.Step relEnv language (erase s) (erase t) := by
  suffices key : ∀ (judgment : Claims (signatureOf language) (objectFrame (signatureOf language))),
      (presentation language).Holds judgment → judgment.context = [] →
        ∀ (Γ : List TypeExpr) (ρ : TypeExpr) (a b : Term (signatureOf language) Γ ρ),
          judgment = claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) a)
            (includeTerm (noMetas (signatureOf language)) b) →
          Γ = [] → ReferenceStep.Fixed.Step relEnv language (erase a) (erase b) from
    key _ holds rfl [] ty s t rfl rfl
  intro judgment holds closed
  refine holds_closed_induction (motive := fun judgment => ∀ (Γ : List TypeExpr) (ρ : TypeExpr)
      (a b : Term (signatureOf language) Γ ρ),
      judgment = claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) a)
        (includeTerm (noMetas (signatureOf language)) b) →
      Γ = [] → ReferenceStep.Fixed.Step relEnv language (erase a) (erase b)) ?_ holds closed
  intro site assignment ih Γ ρ a b concluded empty
  subst empty
  obtain ⟨⟨k, sort⟩, read⟩ := site
  have sorted : sort = ρ := congrArg Judgment.head concluded
  subst sorted
  let source := (Authored.read language k _).get read
  let σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get k)
      source.left.spec) := fun identity => strip (assignment identity)
  have restored : assignment = fun identity => includeTerm (noMetas (signatureOf language)) (σ identity) :=
    funext fun identity => (include_strip (assignment identity)).symm
  have conclusion : source.conclusion.instantiate assignment =
      claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) a)
        (includeTerm (noMetas (signatureOf language)) b) := concluded
  rw [restored] at conclusion
  obtain ⟨left, right⟩ := claim_injective conclusion
  have leftIs : Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term = a :=
    includeTerm_injective ((instantiate_includeBodies _ σ source.left.compiled.term).symm.trans left)
  have rightIs : Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right) = b :=
    includeTerm_injective ((instantiate_includeBodies _ σ (outputTerm source.left source.right)).symm.trans right)
  rw [← leftIs, ← rightIs]
  have congruent := congruence k _ read
  refine step_of_premises (Option.some_get read).symm congruent σ fun j => ?_
  have member : (source.premises j).toClaim source.left ∈ source.inference.premises := List.mem_ofFn.mpr ⟨j, rfl⟩
  simp only [congruenceRule, Bool.and_eq_true, List.all_eq_true] at congruent
  obtain ⟨_, _, _, _, _, _, stepIs, _⟩ := premise_endpoints (source := source)
    (congruent.1.1.1 j (List.mem_finRange j))
  have emptyBinders : (source.premises j).step.binders = [] := by rw [stepIs]
  have stepped := (ih _ member).2 emptyBinders (source.premises j).step.binders
    (source.premises j).step.resultType
    (endpointInstance source j σ (by decide) (source.premises j).source)
    (endpointInstance source j σ (by decide) (source.premises j).target)
    (by rw [restored]; exact premise_instance source j σ)
  exact stepped emptyBinders

end Soundness

/-! ## Bare metavariable endpoints, typed -/

section TypedEndpoints

universe u v

open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration (CompiledOccurrence)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (OutputSchema outputAssembly
  sourceHeight elaborateOutputOccurrence? AuthoredOutputSchema)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject)

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- A cast along an equality of indices is heterogeneously equal to what it casts. -/
theorem heq_of_cast_index {α : Sort u} (β : α → Sort v) {a b : α} (same : a = b) (x : β a) :
    HEq (same ▸ x : β b) x := by
  subst same
  rfl

/-- Two declarations with the same name in a context of distinct names are the same declaration. -/
theorem index_eq_of_name {rule : RewriteRule} (distinct : (rule.typeContext.map Prod.fst).Nodup)
    {first second : Fin rule.typeContext.length}
    (same : (rule.typeContext.get first).1 = (rule.typeContext.get second).1) : first = second := by
  have injective := List.nodup_iff_injective_get.mp distinct
  have equal := @injective ⟨first.val, by simp⟩ ⟨second.val, by simp⟩ (by simpa using same)
  exact Fin.ext (by simpa using congrArg Fin.val equal)

/-- In a list with distinct keys, every entry is what its key looks up. -/
theorem lookup_of_nodup_keys {β : Type} : ∀ {entries : List (String × β)}, (entries.map Prod.fst).Nodup →
    ∀ {entry : String × β}, entry ∈ entries → entries.lookup entry.1 = some entry.2
  | [], _, _, member => absurd member List.not_mem_nil
  | (key, value) :: rest, distinct, entry, member => by
      rw [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp member with same | later
      · subst same
        simp [List.lookup]
      · have differ : (entry.1 == key) = false := beq_eq_false_iff_ne.mpr fun same => distinct.1 (by
          rw [← same]
          exact List.mem_map.mpr ⟨entry, later, rfl⟩)
        simp only [List.lookup, differ]
        exact lookup_of_nodup_keys distinct.2 later

/-- Two members of a list with at most one element are equal. -/
theorem eq_of_mem_of_length_le_one {α : Type} : ∀ {entries : List α}, entries.length ≤ 1 →
    ∀ {first second : α}, first ∈ entries → second ∈ entries → first = second
  | [], _, _, _, member, _ => absurd member List.not_mem_nil
  | [_], _, _, _, first, second => (List.mem_singleton.mp first).trans (List.mem_singleton.mp second).symm
  | _ :: _ :: _, short, _, _, _, _ => absurd short (by simp)

/-- Instantiation respects heterogeneous equality of schema terms of equal sorts. -/
theorem instantiate_heq {rule : RewriteRule} {spec : RuleBindingSpec}
    (σ : Bodies (signatureOf language) (metaArities (language := language) rule spec))
    {Γ : List TypeExpr} {s s' : TypeExpr} (same : s = s')
    {t : Term (SchemaSignature language rule spec) Γ s} {t' : Term (SchemaSignature language rule spec) Γ s'}
    (related : HEq t t') :
    HEq (Mettapedia.OSLF.Binding.instantiate σ t) (Mettapedia.OSLF.Binding.instantiate σ t') := by
  subst same
  rw [eq_of_heq related]

/-- A substitution out of the empty context, into the empty context, changes nothing. -/
theorem bind_empty_heq {Γ Δ : List TypeExpr} (emptySource : Γ = []) (emptyTarget : Δ = []) {s : TypeExpr}
    (substitution : Mettapedia.OSLF.Binding.Sub (signatureOf language) Γ Δ)
    (t : Term (signatureOf language) Γ s) : HEq (Mettapedia.OSLF.Binding.bind substitution t) t := by
  subst emptySource
  subst emptyTarget
  have trivial : substitution = fun _ position => .var position :=
    funext fun _ => funext fun position => nomatch position
  rw [trivial, Mettapedia.OSLF.Binding.bind_id]

/-- **A bare metavariable without dependencies, instantiated in the empty context, is its body.** -/
theorem instantiate_occurrence_heq {rule : RewriteRule} {spec : RuleBindingSpec} {bound : List TypeExpr}
    {site : RulePatternSite} {path : List Nat} {name : String} {sort : TypeExpr}
    (occurrence : CompiledOccurrence language rule spec bound site path name sort)
    (σ : Bodies (signatureOf language) (metaArities (language := language) rule spec))
    (empty : bound = []) (noDependencies : RuleBinding.dependencies? spec name = some []) :
    HEq (Mettapedia.OSLF.Binding.instantiate σ occurrence.term) (σ (metaIndex rule spec occurrence.index)) := by
  have dependencyFree : ((metaArities (language := language) rule spec).get
      (metaIndex rule spec occurrence.index)).1 = [] :=
    Option.some.inj (occurrence.declared.symm.trans noDependencies)
  refine (instantiate_heq σ occurrence.result_sort.symm (heq_of_cast_index
    (fun z => Term (Mettapedia.OSLF.Binding.withMetas (signatureOf language)
      (metaArities (language := language) rule spec)) bound z)
    occurrence.result_sort occurrence.schemaTerm)).trans ?_
  exact bind_empty_heq dependencyFree empty _ _

/-- **The output schema of a bare metavariable is its compiled occurrence.** -/
theorem output_term_of_fvar {rule : RewriteRule} {spec : RuleBindingSpec} {site : RulePatternSite}
    {locals : List TypeExpr} {sort : TypeExpr} {source : Pattern}
    {compiled : OutputSchema language rule spec locals source sort} {name : String} (named : source = .fvar name)
    (found : (outputAssembly language rule spec site).walk (sourceHeight source) locals [] source sort =
      some compiled) :
    ∃ occurrence : CompiledOccurrence language rule spec locals site [] name sort,
      compiled.term = occurrence.term := by
  subst named
  change (elaborateOutputOccurrence? language rule spec locals site [] name sort).bind
    (fun occurrence => some (OutputSchema.ofOccurrence occurrence)) = some compiled at found
  cases elaborated : elaborateOutputOccurrence? language rule spec locals site [] name sort with
  | none => rw [elaborated] at found; cases found
  | some occurrence =>
      rw [elaborated, Option.bind_some] at found
      exact ⟨occurrence, by rw [← Option.some.inj found]; rfl⟩

/-- **A bare metavariable output, instantiated at closed bodies in the empty context, is the body of its
metavariable**, read through an equal declaration and an equal context. -/
theorem instantiate_output_fvar_heq {rule : RewriteRule} {spec other : RuleBindingSpec} (same : other = spec)
    {site : RulePatternSite} {locals Γ : List TypeExpr} {sort : TypeExpr} {source : Pattern}
    {compiled : OutputSchema language rule other locals source sort}
    (found : (outputAssembly language rule other site).walk (sourceHeight source) locals [] source sort =
      some compiled)
    {name : String} (named : source = .fvar name)
    {term : Term (SchemaSignature language rule spec) Γ sort} (related : HEq term compiled.term)
    (moved : locals = Γ) (empty : Γ = [])
    (σ : Bodies (signatureOf language) (metaArities (language := language) rule spec))
    (distinct : (rule.typeContext.map Prod.fst).Nodup)
    {index : Fin rule.typeContext.length} (indexed : (rule.typeContext.get index).1 = name)
    (noDependencies : RuleBinding.dependencies? spec name = some []) :
    HEq (Mettapedia.OSLF.Binding.instantiate σ term) (σ (metaIndex rule spec index)) := by
  subst same
  subst moved
  obtain ⟨occurrence, termIs⟩ := output_term_of_fvar named found
  rw [eq_of_heq related, termIs]
  have indexIs : occurrence.index = index := index_eq_of_name distinct (occurrence.named.trans indexed.symm)
  subst indexIs
  exact instantiate_occurrence_heq occurrence σ empty noDependencies

/-- The pattern an endpoint of a step premise elaborates. -/
theorem operand_source {source : Authored language n ty} {k : Fin (language.rewrites.get n).premises.length}
    {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType)
    {name : String}
    (named : (if endpoint = 0 then (source.premises k).step.source else (source.premises k).step.target) =
      .fvar name) :
    operand.source.eraseBinderMetadata = .fvar name := by
  have actualSite : RuleBinding.sitePattern? (language.rewrites.get n) (.premise k.val 0 endpoint) =
      some (if endpoint = 0 then (source.premises k).step.source else (source.premises k).step.target) := by
    have found := (source.premises k).found
    have cases : endpoint = 0 ∨ endpoint = 1 := by omega
    rcases cases with rfl | rfl
    · dsimp only [RuleBinding.sitePattern?]; rw [found]; rfl
    · dsimp only [RuleBinding.sitePattern?]; rw [found]; rfl
  rw [operand.source_eq actualSite, named]
  rfl

/-- **The closed instance of a bare metavariable endpoint is the body of its metavariable.** -/
theorem endpointInstance_heq {source : Authored language n ty} {k : Fin (language.rewrites.get n).premises.length}
    (σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
      source.left.spec)) {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType)
    {name : String}
    (named : (if endpoint = 0 then (source.premises k).step.source else (source.premises k).step.target) =
      .fvar name)
    (empty : (source.premises k).step.binders = [])
    (noDependencies : RuleBinding.dependencies? source.left.spec name = some [])
    {index : Fin (language.rewrites.get n).typeContext.length}
    (indexed : ((language.rewrites.get n).typeContext.get index).1 = name) :
    HEq (endpointInstance source k σ valid operand)
      (σ (metaIndex (language.rewrites.get n) source.left.spec index)) := by
  obtain ⟨term, operandIs, related⟩ := premiseOperand_heq source.left (source.premises k).found valid operand
  have reduced : endpointInstance source k σ valid operand = Mettapedia.OSLF.Binding.instantiate σ term := by
    unfold endpointInstance
    rw [operandIs, instantiate_includeBodies, strip_include]
  rw [reduced]
  have localsIs : operand.locals = (source.premises k).step.binders := by
    have context := operand.atBinders
    rw [RuleBinding.siteBinders?_scopedStep _ k.val (source.premises k).step (source.premises k).found endpoint
      valid] at context
    exact (Option.some.inj context).symm
  exact instantiate_output_fvar_heq (Option.some.inj (operand.attached.symm.trans source.left.attached))
    operand.compiled_from (operand_source valid operand named) related localsIs empty σ (typeContext_nodup source)
    indexed noDependencies

/-- **The sort of a bare metavariable endpoint is the declared sort of its metavariable.** -/
theorem endpoint_sort {source : Authored language n ty} {k : Fin (language.rewrites.get n).premises.length}
    {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise k.val 0 endpoint) (source.premises k).step.resultType)
    {name : String}
    (named : (if endpoint = 0 then (source.premises k).step.source else (source.premises k).step.target) =
      .fvar name)
    {index : Fin (language.rewrites.get n).typeContext.length}
    (indexed : ((language.rewrites.get n).typeContext.get index).1 = name) :
    ((language.rewrites.get n).typeContext.get index).2 = (source.premises k).step.resultType := by
  have typed := operand.source_typed.eraseBinderMetadata
  rw [operand_source valid operand named] at typed
  cases typed with
  | fvar declared =>
      rw [Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext.ofList_lookup] at declared
      have entry := lookup_of_nodup_keys (typeContext_nodup source)
        (List.get_mem (language.rewrites.get n).typeContext index)
      rw [indexed] at entry
      exact Option.some.inj (entry.symm.trans declared)

/-- Canonicity transfers along heterogeneous equality at equal contexts and sorts. -/
theorem canonical_of_heq {Γ Γ' : List TypeExpr} {ρ ρ' : TypeExpr} (sameContext : Γ = Γ') (sameSort : ρ = ρ')
    {a : Term (signatureOf language) Γ ρ} {b : Term (signatureOf language) Γ' ρ'} (related : HEq a b)
    (canonical : CanonicalObject b) : CanonicalObject a := by
  subst sameContext
  subst sameSort
  rw [eq_of_heq related]
  exact canonical

/-- Erasure respects heterogeneous equality at equal contexts and sorts. -/
theorem erase_eq_of_heq {Γ Γ' : List TypeExpr} {ρ ρ' : TypeExpr} (sameContext : Γ = Γ') (sameSort : ρ = ρ')
    {a : Term (signatureOf language) Γ ρ} {b : Term (signatureOf language) Γ' ρ'} (related : HEq a b) :
    erase a = erase b := by
  subst sameContext
  subst sameSort
  rw [eq_of_heq related]

/-- Claims between heterogeneously equal terms at equal contexts and sorts are equal. -/
theorem claim_eq_of_heq {Γ Γ' : List TypeExpr} {ρ ρ' : TypeExpr} (sameContext : Γ = Γ') (sameSort : ρ = ρ')
    {a b : Term (signatureOf language) Γ ρ} {a' b' : Term (signatureOf language) Γ' ρ'}
    (left : HEq a a') (right : HEq b b') :
    claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) a)
        (includeTerm (noMetas (signatureOf language)) b) =
      claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) a')
        (includeTerm (noMetas (signatureOf language)) b') := by
  subst sameContext
  subst sameSort
  rw [eq_of_heq left, eq_of_heq right]

/-- Canonical objects with the same erasure, at equal contexts and sorts, are heterogeneously equal. -/
theorem heq_of_canonical (rule : RewriteRule) (spec : RuleBindingSpec) {Γ Γ' : List TypeExpr} {ρ ρ' : TypeExpr}
    (sameContext : Γ = Γ') (sameSort : ρ = ρ') {a : Term (signatureOf language) Γ ρ}
    {b : Term (signatureOf language) Γ' ρ'} (canonicalLeft : CanonicalObject a) (canonicalRight : CanonicalObject b)
    (same : erase a = erase b) : HEq a b := by
  subst sameContext
  subst sameSort
  exact heq_of_eq
    (Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      rule spec canonicalLeft canonicalRight same)

end TypedEndpoints

/-! ## Completeness -/

section Completeness

open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct?)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawInstantiation (inputName inputIndex)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.AmbientCorrespondence (ContextualCapturesInputs)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.RawMatching (bodyValue TypedAccumulator
  AccCorresponds authored_left_match)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification (CanonicalObject
  reifyTarget?_canonical_iff)

/-- A relation that implies another on the members of the left list carries over pointwise. -/
theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {first : List α} {second : List β}, (∀ a ∈ first, ∀ b, R a b → S a b) → List.Forall₂ R first second →
      List.Forall₂ S first second
  | _, _, _, .nil => .nil
  | a :: _, _, implies, .cons head tail => .cons (implies a List.mem_cons_self _ head)
      (forall₂_imp_mem (fun a' member b related => implies a' (List.mem_cons_of_mem _ member) b related) tail)

/-- **The premises of a congruence rule, read back from their witnesses.** Valid witnesses for premises of the
congruence shape, from bindings holding each source and no target, step each source's value to a candidate by a
smaller witness, and bind each target to its candidate, in order. -/
theorem premisesValid_congruence_inv {relEnv : Engine.RelationEnv} {language : LanguageDef.Source} {sites : Pattern} :
    ∀ (premises : List Premise) (witnesses : List ReferenceStep.Witness) (bindings final : Bindings),
      ReferenceStep.Fixed.PremisesValid relEnv language sites bindings premises witnesses final →
      (∀ premise ∈ premises, ∃ x y ρ, premise = .scopedStep ⟨[], ρ, .fvar x, .fvar y⟩ ∧
        captureDepth x 0 sites = some 0 ∧ (bindings.lookup x).isSome = true ∧ bindings.lookup y = none) →
      (premises.filterMap fun premise => (congruenceEndpoints premise).map Prod.snd).Nodup →
      ∃ steps : List (String × Pattern × String × Pattern),
        List.Forall₂ (fun premise (step : String × Pattern × String × Pattern) =>
          (∃ ρ, premise = .scopedStep ⟨[], ρ, .fvar step.1, .fvar step.2.2.1⟩) ∧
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
          obtain ⟨x, y, ρ, rfl, captured, bound, unbound⟩ := shaped _ List.mem_cons_self
          cases head with
          | base isBase _ => simp [ReferenceStep.isBase] at isBase
          | @step _ _ matchedBindings result _ src tgt instantiated candidate subWitness endpoints moved stepped
              matched merged =>
              simp only [ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
              obtain ⟨rfl, rfl⟩ := endpoints
              obtain ⟨value, valueFound⟩ := Option.isSome_iff_exists.mp bound
              obtain ⟨key, keyFound⟩ := find?_of_lookup valueFound
              have computed : ReferenceStep.applyBindingsMoved? sites bindings
                  (ReferenceStep.stepDepth sites (.scopedStep ⟨[], ρ, .fvar x, .fvar y⟩)) (.fvar x) = some value := by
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
              simp only [congruenceEndpoints, Option.map_some, List.filterMap_cons, List.nodup_cons] at distinct
              obtain ⟨steps, related, finalIs⟩ := premisesValid_congruence_inv premises tailWitnesses
                ((y, candidate) :: bindings) final rest
                (fun premise' member => by
                  obtain ⟨x', y', ρ', shape', captured', bound', unbound'⟩ :=
                    shaped premise' (List.mem_cons_of_mem _ member)
                  refine ⟨x', y', ρ', shape', captured', ?_, ?_⟩
                  · rw [DeclaredInstantiation.bindings_lookup_cons]
                    split
                    · rfl
                    · exact bound'
                  · rw [DeclaredInstantiation.bindings_lookup_cons, ite_eq_right_iff.mpr (fun same => absurd
                      (List.mem_filterMap.mpr ⟨premise', member, by subst shape'; rw [same]; rfl⟩) distinct.1)]
                    exact unbound')
                distinct.2
              refine ⟨(x, value, y, candidate) :: steps, .cons ⟨⟨ρ, rfl⟩, valueFound, subWitness, ?_, stepped⟩ ?_, ?_⟩
              · simp only [List.cons.sizeOf_spec, ReferenceStep.Witness.premiseStep.sizeOf_spec]
                omega
              · refine forall₂_imp_mem (fun premise' member step related' => ?_) related
                obtain ⟨⟨ρ', shape'⟩, found', witness', small', valid'⟩ := related'
                obtain ⟨x', y', ρ'', shape'', -, bound', -⟩ := shaped premise' (List.mem_cons_of_mem _ member)
                have sourceIs : step.1 = x' := by
                  rw [shape''] at shape'
                  simp only [Premise.scopedStep.injEq, ScopedStepPremise.mk.injEq, Pattern.fvar.injEq] at shape'
                  exact shape'.2.2.1.symm
                have differ : y ≠ step.1 := fun same => by
                  rw [sourceIs] at same
                  rw [← same, unbound] at bound'
                  simp at bound'
                refine ⟨⟨ρ', shape'⟩, ?_, witness', ?_, valid'⟩
                · rw [DeclaredInstantiation.bindings_lookup_cons, ite_eq_right differ] at found'
                  exact found'
                · simp only [List.cons.sizeOf_spec]
                  omega
              · rw [finalIs]
                simp

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

/-- **The typed reading of a scoped match of a canonical object.** A scoped match of the erasure of a canonical
object is the only one; it corresponds to a typed match of the left side, and any closed bodies extending that
typed match instantiate the left side to the object. -/
theorem left_of_raw {source : Authored language n ty} (read : Authored.read language n ty = some source)
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) {raw : ScopedRuleMatching.Assignment}
    (matched : raw ∈ matchRuleAt (language.rewrites.get n) source.left.spec 0 (erase s)) :
    ∃ a : TypedAccumulator language (language.rewrites.get n) source.left.spec,
      AccCorresponds raw a ∧ (matchRuleAt (language.rewrites.get n) source.left.spec 0 (erase s)).length ≤ 1 ∧
      ∀ σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
          source.left.spec),
        (∀ j body, a.metas j = some body → σ j = body) →
          Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term = s := by
  classical
  obtain ⟨z, _⟩ := Option.isSome_iff_exists.mp
    ((reifyTarget?_canonical_iff language (language.rewrites.get n) source.left.spec [] (erase s) ty).mpr
      ⟨s, canonical, rfl⟩)
  have same : z.term = s :=
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      (language.rewrites.get n) source.left.spec z.canonical canonical z.readback
  have table := authored_left_match source.left (read_sides read).1 z
  obtain ⟨a, yes, related⟩ := table.raw_sound raw matched
  refine ⟨a, related, table.cardinality, fun σ extending => ?_⟩
  have extend : MExtends (fun _ position => Term.var position) σ a :=
    ⟨(fun _ position => nomatch position), extending⟩
  have equal := smatchT_sound emptyMAcc a source.left.compiled.term z.term yes _ σ extend
  simpa only [Mettapedia.OSLF.Binding.bind_id, same] using equal

/-- **Completeness for the congruence class, by the size of the reference witness.** From a canonical object
whose matching rules read at its sort, a reference step by a witness is the erasure of the target of a claim the
presentation derives, when every rule that reads is in the congruence class and has closed bodies. -/
theorem holds_of_stepValid {relEnv : Engine.RelationEnv}
    (congruence : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      congruenceRule ((Authored.read language n ty).get read) = true)
    (inhabited : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      Nonempty (Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)))
    (reads : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (s : Term (signatureOf language) [] ty),
      CanonicalObject s → ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] →
        (Authored.read language n ty).isSome = true) :
    ∀ (size : Nat) (witness : ReferenceStep.Witness), sizeOf witness < size →
      ∀ (Γ : List TypeExpr) (ρ : TypeExpr) (s : Term (signatureOf language) Γ ρ), Γ = [] → CanonicalObject s →
        ∀ p, ReferenceStep.Fixed.StepValid relEnv language (erase s) witness p →
          ∃ t : Term (signatureOf language) Γ ρ,
            (presentation language).Holds (claim (F := objectFrame (signatureOf language))
              (includeTerm (noMetas (signatureOf language)) s) (includeTerm (noMetas (signatureOf language)) t)) ∧
            erase t = p
  | 0, _, small, _, _, _, _, _, _, _ => absurd small (Nat.not_lt_zero _)
  | size + 1, _, small, Γ, ρ, s, empty, canonical, p, valid => by
      subst empty
      cases valid with
      | @rule _ _ index rule initial final witnesses found matched premisesValid reduced =>
          obtain ⟨inside, ruleIs⟩ := List.getElem?_eq_some_iff.mp found
          obtain ⟨k, rfl⟩ : ∃ k : Fin language.rewrites.length, k.val = index := ⟨⟨index, inside⟩, rfl⟩
          have ruleEq : language.rewrites.get k = rule := by rw [List.get_eq_getElem]; exact ruleIs
          subst ruleEq
          have readable := reads k ρ s canonical (List.ne_nil_of_mem matched)
          let source := (Authored.read language k ρ).get readable
          have read : Authored.read language k ρ = some source := (Option.some_get readable).symm
          have congruent := congruence k ρ readable
          obtain ⟨defaults⟩ := inhabited k ρ readable
          have facts := congruent
          simp only [congruenceRule, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at facts
          obtain ⟨⟨⟨allPremises, targetsDistinct⟩, _⟩, _⟩ := facts
          choose x y ρs ix iy shape stepIs xNamed yNamed xInput captured sourceFree targetFree sourceArguments
            targetArguments fresh sourceReads targetUnread using
            fun j => premise_endpoints (source := source) (allPremises j (List.mem_finRange j))
          have targetsOfFn : (List.ofFn y).Nodup := congruenceTargets_eq_ofFn shape ▸ targetsDistinct
          -- The scoped match of the left side and its typed reading.
          obtain ⟨raw, rawMatched, agree⟩ := DeclaredInstantiation.matchRuleAt_of_matchRule source.left.attached
            matched (erase_restFree s) (Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_wellScoped s)
          obtain ⟨a, related, unique, extending⟩ := left_of_raw read canonical rawMatched
          have onlyMatch : ∀ σ : Bodies (signatureOf language) (metaArities (language := language)
              (language.rewrites.get k) source.left.spec),
              Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term = s →
                ContextualCapturesInputs source.left.compiled.inputOccurrences raw
                  (ContextualAssignment.ofClosed σ []) := by
            intro σ leftIs
            obtain ⟨other, member, captures⟩ := raw_match_of_instance read σ
            rw [leftIs] at member
            rw [eq_of_mem_of_length_le_one unique member rawMatched] at captures
            exact captures
          let σ0 : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get k)
              source.left.spec) := fun j => (a.metas j).getD (defaults j)
          have leftIs0 : Mettapedia.OSLF.Binding.instantiate σ0 source.left.compiled.term = s :=
            extending σ0 fun j body found => by simp [σ0, found]
          have captures0 := onlyMatch σ0 leftIs0
          -- Each source is a canonical body of the typed match.
          have sourceFound : ∀ j, ∃ body, a.metas (metaIndex (language.rewrites.get k) source.left.spec (ix j)) =
              some body ∧ CanonicalObject body := by
            intro j
            obtain ⟨input, member, inputNamed, indexed⟩ := xInput j
            have capturedValue := captures0 input member
            rw [inputNamed, indexed] at capturedValue
            have looked := related.lookups (metaIndex (language.rewrites.get k) source.left.spec (ix j))
            have nameIs : Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.metaName
                (language := language) (language.rewrites.get k) source.left.spec
                (metaIndex (language.rewrites.get k) source.left.spec (ix j)) = x j := xNamed j
            rw [nameIs, capturedValue] at looked
            obtain ⟨body, found, -⟩ := Option.map_eq_some_iff.mp looked.symm
            exact ⟨body, found, related.canonical _ body found⟩
          have sourceHolds : ∀ j, initial.lookup (x j) =
              some (erase (σ0 (metaIndex (language.rewrites.get k) source.left.spec (ix j)))) := fun j =>
            source_value σ0 agree captures0 (xInput j) (xNamed j) (captured j) (sourceFree j)
          have emptyBinders : ∀ j, (source.premises j).step.binders = [] := fun j => by rw [stepIs j]
          have sourceArity : ∀ j, (metaArities (language := language) (language.rewrites.get k) source.left.spec).get
              (metaIndex (language.rewrites.get k) source.left.spec (ix j)) =
                ([], (source.premises j).step.resultType) := by
            intro j
            rw [metaArities_get, xNamed j, sourceFree j, endpoint_sort (by decide) (source.premises j).source
              (by rw [stepIs j]; rfl) (xNamed j)]
            rfl
          have targetArity : ∀ j, (metaArities (language := language) (language.rewrites.get k) source.left.spec).get
              (metaIndex (language.rewrites.get k) source.left.spec (iy j)) =
                ([], (source.premises j).step.resultType) := by
            intro j
            rw [metaArities_get, yNamed j, targetFree j, endpoint_sort (by decide) (source.premises j).target
              (by rw [stepIs j]; rfl) (yNamed j)]
            rfl
          have sourceRelated : ∀ j, HEq (endpointInstance source j σ0 (by decide) (source.premises j).source)
              (σ0 (metaIndex (language.rewrites.get k) source.left.spec (ix j))) := fun j =>
            endpointInstance_heq σ0 (by decide) (source.premises j).source (by rw [stepIs j]; rfl) (emptyBinders j)
              (sourceFree j) (xNamed j)
          have sourceCanonical : ∀ j,
              CanonicalObject (endpointInstance source j σ0 (by decide) (source.premises j).source) := by
            intro j
            obtain ⟨body, found, bodyCanonical⟩ := sourceFound j
            have bodyIs : σ0 (metaIndex (language.rewrites.get k) source.left.spec (ix j)) = body := by
              show (a.metas _).getD _ = body
              rw [found]
              rfl
            refine canonical_of_heq ((emptyBinders j).trans (congrArg Prod.fst (sourceArity j)).symm)
              (congrArg Prod.snd (sourceArity j)).symm (sourceRelated j) ?_
            rw [bodyIs]
            exact bodyCanonical
          -- The premise witnesses, read back.
          obtain ⟨steps, stepsRelated, finalIs⟩ := premisesValid_congruence_inv (relEnv := relEnv)
            (language := language) (language.rewrites.get k).premises witnesses initial final premisesValid
            (fun premise member => by
              obtain ⟨j, rfl⟩ := List.mem_iff_get.mp member
              exact ⟨x j, y j, ρs j, shape j, captureDepth_captureSites_of_left (captured j),
                by rw [sourceHolds j]; rfl, lookup_eq_none_of_mem_matchRule matched (fresh j)⟩)
            targetsDistinct
          obtain ⟨lengthEq, pointwise⟩ := List.forall₂_iff_get.mp stepsRelated
          have stepFacts : ∀ j : Fin (language.rewrites.get k).premises.length,
              (steps.get ⟨j, lengthEq ▸ j.isLt⟩).1 = x j ∧ (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.2.1 = y j ∧
              initial.lookup (x j) = some (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.1 ∧
              ∃ witness, sizeOf witness < sizeOf witnesses ∧ ReferenceStep.Fixed.StepValid relEnv language
                (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.1 witness (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.2.2 := by
            intro j
            obtain ⟨⟨ρ', shape'⟩, found', rest'⟩ := pointwise j.val j.isLt (lengthEq ▸ j.isLt)
            have both := (shape j).symm.trans shape'
            simp only [Premise.scopedStep.injEq, ScopedStepPremise.mk.injEq, Pattern.fvar.injEq] at both
            obtain ⟨-, -, sourceEq, targetEq⟩ := both
            exact ⟨sourceEq.symm, targetEq.symm, by rw [sourceEq]; exact found', rest'⟩
          -- The premises, by induction.
          have premiseClaims : ∀ j : Fin (language.rewrites.get k).premises.length,
              ∃ target : Term (signatureOf language) (source.premises j).step.binders
                  (source.premises j).step.resultType,
                (presentation language).Holds (claim (F := objectFrame (signatureOf language))
                  (includeTerm (noMetas (signatureOf language))
                    (endpointInstance source j σ0 (by decide) (source.premises j).source))
                  (includeTerm (noMetas (signatureOf language)) target)) ∧
                erase target = (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.2.2 := by
            intro j
            obtain ⟨-, -, found', witness', small', valid'⟩ := stepFacts j
            have valueIs : (steps.get ⟨j, lengthEq ▸ j.isLt⟩).2.1 =
                erase (endpointInstance source j σ0 (by decide) (source.premises j).source) := by
              rw [sourceHolds j] at found'
              rw [← Option.some.inj found']
              exact (erase_eq_of_heq ((emptyBinders j).trans (congrArg Prod.fst (sourceArity j)).symm)
                (congrArg Prod.snd (sourceArity j)).symm (sourceRelated j)).symm
            rw [valueIs] at valid'
            have bound : sizeOf witnesses < sizeOf (ReferenceStep.Witness.rule k.val initial witnesses) := by
              simp only [ReferenceStep.Witness.rule.sizeOf_spec]
              omega
            exact holds_of_stepValid congruence inhabited reads size witness' (by omega) _ _ _ (emptyBinders j)
              (sourceCanonical j) _ valid'
          choose targets targetHolds targetErased using premiseClaims
          -- The bodies: the typed match, and each premise target's derived target.
          let values : ∀ j : Fin (language.rewrites.get k).premises.length,
              Term (signatureOf language)
                ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                  (metaIndex (language.rewrites.get k) source.left.spec (iy j))).1
                ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get
                  (metaIndex (language.rewrites.get k) source.left.spec (iy j))).2 := fun j =>
            cast (congrArg₂ (Term (signatureOf language))
              ((emptyBinders j).trans (congrArg Prod.fst (targetArity j)).symm)
              (congrArg Prod.snd (targetArity j)).symm) (targets j)
          let defaults' : Bodies (signatureOf language) (metaArities (language := language)
              (language.rewrites.get k) source.left.spec) := fun i =>
            if h : ∃ j, metaIndex (language.rewrites.get k) source.left.spec (iy j) = i then
              h.choose_spec ▸ values h.choose
            else defaults i
          let σ : Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get k)
              source.left.spec) := fun i => (a.metas i).getD (defaults' i)
          have leftIs : Mettapedia.OSLF.Binding.instantiate σ source.left.compiled.term = s :=
            extending σ fun j body found => by simp [σ, found]
          have captures := onlyMatch σ leftIs
          have targetEmpty : ∀ j, a.metas (metaIndex (language.rewrites.get k) source.left.spec (iy j)) = none := by
            intro j
            have looked := related.lookups (metaIndex (language.rewrites.get k) source.left.spec (iy j))
            have nameIs : Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.metaName
                (language := language) (language.rewrites.get k) source.left.spec
                (metaIndex (language.rewrites.get k) source.left.spec (iy j)) = y j := yNamed j
            rw [nameIs, agree, lookup_eq_none_of_mem_matchRule matched (fresh j), Option.bind_none] at looked
            exact Option.map_eq_none_iff.mp looked.symm
          have targetRelated : ∀ j,
              HEq (σ (metaIndex (language.rewrites.get k) source.left.spec (iy j))) (targets j) := by
            intro j
            have notRead : σ (metaIndex (language.rewrites.get k) source.left.spec (iy j)) =
                defaults' (metaIndex (language.rewrites.get k) source.left.spec (iy j)) := by
              show (a.metas _).getD _ = _
              rw [targetEmpty j]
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
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get z).1
              ((metaArities (language := language) (language.rewrites.get k) source.left.spec).get z).2)
              present.choose_spec (values present.choose)).trans ?_
            rw [chosen]
            exact cast_heq _ _
          have sourceInstance : ∀ j, endpointInstance source j σ (by decide) (source.premises j).source =
              endpointInstance source j σ0 (by decide) (source.premises j).source := by
            intro j
            apply eq_of_heq
            refine (endpointInstance_heq σ (by decide) (source.premises j).source (by rw [stepIs j]; rfl)
              (emptyBinders j) (sourceFree j) (xNamed j)).trans ?_
            obtain ⟨body, found, -⟩ := sourceFound j
            have same : σ (metaIndex (language.rewrites.get k) source.left.spec (ix j)) =
                σ0 (metaIndex (language.rewrites.get k) source.left.spec (ix j)) := by
              show (a.metas _).getD _ = (a.metas _).getD _
              rw [found]
              rfl
            rw [same]
            exact (sourceRelated j).symm
          have targetInstance : ∀ j, endpointInstance source j σ (by decide) (source.premises j).target =
              targets j := by
            intro j
            apply eq_of_heq
            exact (endpointInstance_heq σ (by decide) (source.premises j).target (by rw [stepIs j]; rfl)
              (emptyBinders j) (targetFree j) (yNamed j)).trans (targetRelated j)
          -- The rule's inference at these bodies.
          have conclusion : source.conclusion.instantiate
              (fun i => includeTerm (noMetas (signatureOf language)) (σ i)) =
              claim (F := objectFrame (signatureOf language)) (includeTerm (noMetas (signatureOf language)) s)
                (includeTerm (noMetas (signatureOf language))
                  (Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right))) :=
            congrArg₂ (claim (F := objectFrame (signatureOf language)))
              ((instantiate_includeBodies _ σ source.left.compiled.term).trans (congrArg _ leftIs))
              (instantiate_includeBodies _ σ (outputTerm source.left source.right))
          have holds := holds_closed (language := language) ⟨(k, ρ), readable⟩ (fun i => includeTerm (noMetas (signatureOf language)) (σ i))
            (fun premise member => by
              have inside : premise ∈ source.inference.premises := member
              obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
              have instanceEq := premise_instance source j σ
              rw [sourceInstance j, targetInstance j] at instanceEq
              exact (congrArg (fun judgment => (presentation language).Holds judgment) instanceEq).mpr
                (targetHolds j))
          refine ⟨Mettapedia.OSLF.Binding.instantiate σ (outputTerm source.left source.right), conclusion ▸ holds, ?_⟩
          -- Its target is the reference reduct.
          have candidatesAre : (steps.map fun step => (step.2.2.1, step.2.2.2)) =
              List.ofFn fun j => (y j, erase (σ (metaIndex (language.rewrites.get k) source.left.spec (iy j)))) := by
            refine List.ext_get (by rw [List.length_map, List.length_ofFn]; exact lengthEq.symm)
              fun i first second => ?_
            have bound : i < (language.rewrites.get k).premises.length := by simpa using second
            obtain ⟨-, targetEq, -, -⟩ := stepFacts ⟨i, bound⟩
            have erased := targetErased ⟨i, bound⟩
            simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
            simp only [List.get_eq_getElem] at targetEq erased
            rw [targetEq, ← erased]
            congr 1
            exact erase_eq_of_heq ((emptyBinders _).trans (congrArg Prod.fst (targetArity _)).symm)
              (congrArg Prod.snd (targetArity _)).symm (targetRelated ⟨i, bound⟩).symm
          rw [candidatesAre] at finalIs
          subst finalIs
          have computed := ruleReduct?_congruence congruent σ shape captured yNamed targetFree fresh
            (by rw [leftIs]; exact matched) agree captures
          exact Option.some.inj (computed.symm.trans reduced)

/-- **Completeness of the presentation for the congruence class.** From a canonical object whose matching rules
read at its sort, each reference step is the erasure of a claim the presentation derives, when every rule that
reads is in the congruence class and its metavariables have closed bodies. -/
theorem holds_complete_congruence {relEnv : Engine.RelationEnv}
    (congruence : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      congruenceRule ((Authored.read language n ty).get read) = true)
    (inhabited : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      Nonempty (Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)))
    (reads : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (s : Term (signatureOf language) [] ty),
      CanonicalObject s → ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] →
        (Authored.read language n ty).isSome = true)
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) {p : Pattern}
    (step : ReferenceStep.Fixed.Step relEnv language (erase s) p) :
    ∃ t, (presentation language).Holds (objectClaim s t) ∧ erase t = p := by
  obtain ⟨witness, valid⟩ := step
  exact holds_of_stepValid congruence inhabited reads _ witness (Nat.lt_succ_self _) [] ty s rfl canonical p valid

/-- **Adequacy of the presentation for the congruence class.** When every rule that reads is in the congruence
class and its metavariables have closed bodies, then from a canonical object `s` whose matching rules read at its
sort, a pattern is the erasure of a `t` with `s ⟶ t` derived, premises and all, exactly when it is a reference
step from the erasure of `s`. -/
theorem holds_adequate_congruence {relEnv : Engine.RelationEnv}
    (congruence : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      congruenceRule ((Authored.read language n ty).get read) = true)
    (inhabited : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr)
      (read : (Authored.read language n ty).isSome = true),
      Nonempty (Bodies (signatureOf language) (metaArities (language := language) (language.rewrites.get n)
        ((Authored.read language n ty).get read).left.spec)))
    (reads : ∀ (n : Fin language.rewrites.length) (ty : TypeExpr) (s : Term (signatureOf language) [] ty),
      CanonicalObject s → ReferenceStep.matchRule (language.rewrites.get n) (erase s) ≠ [] →
        (Authored.read language n ty).isSome = true)
    {s : Term (signatureOf language) [] ty} (canonical : CanonicalObject s) (p : Pattern) :
    (∃ t, (presentation language).Holds (objectClaim s t) ∧ erase t = p) ↔
      ReferenceStep.Fixed.Step relEnv language (erase s) p :=
  ⟨fun ⟨_, holds, erased⟩ => erased ▸ holds_sound_congruence congruence holds,
    holds_complete_congruence congruence inhabited reads canonical⟩

end Completeness

/-! ## Controls -/

namespace CongruenceControls

open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TermParam TypeDecl)
open Controls (T)
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification
  (CanonicalObject reifiedObject? reifiedObject?_sound)

def aRule : GrammarRule := { label := "A", category := "T", params := [], syntaxPattern := [.terminal "A"] }

def bRule : GrammarRule := { label := "B", category := "T", params := [], syntaxPattern := [.terminal "B"] }

def cRule : GrammarRule := { label := "C", category := "T", params := [], syntaxPattern := [.terminal "C"] }

def appRule : GrammarRule :=
  { label := "App", category := "T", params := [.simple "fn" T, .simple "arg" T],
    syntaxPattern := [.terminal "app", .nonTerminal "fn", .nonTerminal "arg"] }

/-- `A ⟶ B`, premise-free. -/
def baseRule : RewriteRule where
  name := "AB"
  typeContext := []
  premises := []
  left := .apply "A" []
  right := .apply "B" []
  bindings := some { dependencies := [], occurrences := [] }

/-- `M`, `N` and `M'` have no dependencies. -/
def congSpec : RuleBindingSpec where
  dependencies := [("M", []), ("N", []), ("M'", [])]
  occurrences := []

/-- `App(M, N) ⟶ App(M', N)` if `M ⟶ M'`: a step in the function position. -/
def congRule : RewriteRule where
  name := "AppL"
  typeContext := [("M", T), ("N", T), ("M'", T)]
  premises := [.scopedStep ⟨[], T, .fvar "M", .fvar "M'"⟩]
  left := .apply "App" [.fvar "M", .fvar "N"]
  right := .apply "App" [.fvar "M'", .fvar "N"]
  bindings := some congSpec

def congLanguage : LanguageDef.Source :=
  LanguageDef.Source.ofRows "AppL" [TypeDecl.plain "T"] [aRule, bRule, cRule, appRule] [] [baseRule, congRule]

theorem base_reads : (Authored.read congLanguage ⟨0, by decide⟩ T).isSome = true := by decide +kernel

theorem cong_reads : (Authored.read congLanguage ⟨1, by decide⟩ T).isSome = true := by decide +kernel

/-- The base rule as the compilation reads it. -/
def baseSite : Authored congLanguage ⟨0, by decide⟩ T :=
  (Authored.read congLanguage ⟨0, by decide⟩ T).get base_reads

/-- The congruence rule as the compilation reads it. -/
def congSite : Authored congLanguage ⟨1, by decide⟩ T :=
  (Authored.read congLanguage ⟨1, by decide⟩ T).get cong_reads

/-- Both rules are in the congruence class: the base rule has no premise, and the congruence rule steps a
metavariable its left side reads at the root to a fresh one. -/
theorem base_congruence : congruenceRule baseSite = true := by decide +kernel

theorem cong_congruence : congruenceRule congSite = true := by decide +kernel

/-- A pattern headed by a constructor has only that constructor's sort. -/
theorem sort_of_apply {language : LanguageDef.Source} {free : Mettapedia.GSLT.LanguageDef.WellSorted.FreeTypeContext}
    {bound : List TypeExpr} {label : String} {arguments : List Pattern} {sort : TypeExpr}
    (typed : Mettapedia.GSLT.LanguageDef.WellSorted.HasType language free bound (.apply label arguments) sort) :
    ∃ declaration ∈ language.terms, sort = .base declaration.category := by
  generalize same : Pattern.apply label arguments = pattern at typed
  cases typed
  all_goals first
    | (cases same; done)
    | exact ⟨_, ‹_›, rfl⟩

/-- Every constructor of the language has the sort `T`. -/
theorem cong_categories : ∀ declaration ∈ congLanguage.terms, declaration.category = "T" := by
  intro declaration member
  simp only [congLanguage, LanguageDef.Source.ofRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

/-- The rules read only at `T`. -/
theorem cong_sorts (n : Fin congLanguage.rewrites.length) (ty : TypeExpr)
    (read : (Authored.read congLanguage n ty).isSome = true) : ty = T := by
  obtain ⟨source, -⟩ := Option.isSome_iff_exists.mp read
  have typed := source.right.source_typed.eraseBinderMetadata
  have rightIs := source.right.comparison_eq (authored := (congLanguage.rewrites.get n).right) rfl
  obtain ⟨label, arguments, isApply⟩ : ∃ label arguments,
      (congLanguage.rewrites.get n).right.eraseBinderMetadata = .apply label arguments := by
    obtain ⟨m, bound⟩ := n
    match m, bound with
    | 0, _ => exact ⟨_, _, rfl⟩
    | 1, _ => exact ⟨_, _, rfl⟩
    | m + 2, bound => exact absurd (show m + 2 < 2 from bound) (by omega)
  rw [rightIs, isApply] at typed
  obtain ⟨declaration, member, rfl⟩ := sort_of_apply typed
  rw [cong_categories declaration member]
  rfl

/-- **The language is in the congruence class**, at every sort. -/
theorem cong_class : ∀ (n : Fin congLanguage.rewrites.length) (ty : TypeExpr)
    (read : (Authored.read congLanguage n ty).isSome = true),
    congruenceRule ((Authored.read congLanguage n ty).get read) = true := by
  intro n ty read
  obtain rfl := cong_sorts n ty read
  obtain ⟨m, bound⟩ := n
  match m, bound, read with
  | 0, _, _ => exact base_congruence
  | 1, _, _ => exact cong_congruence
  | m + 2, bound, _ => exact absurd (show m + 2 < 2 from bound) (by omega)

theorem cong_arities (spec : RuleBindingSpec)
    (attached : (congLanguage.rewrites.get ⟨1, by decide⟩).bindings = some spec)
    (j : Fin (metaArities (language := congLanguage) (congLanguage.rewrites.get ⟨1, by decide⟩) spec).length) :
    (metaArities (language := congLanguage) (congLanguage.rewrites.get ⟨1, by decide⟩) spec).get j = ([], T) := by
  obtain rfl : congSpec = spec := Option.some.inj attached
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨k + 3, bound⟩ => exact absurd (show k + 3 < 3 from bound) (by omega)

def aPattern : Pattern := .apply "A" []

def bPattern : Pattern := .apply "B" []

def cPattern : Pattern := .apply "C" []

/-- `App(A, C)`. -/
def acPattern : Pattern := .apply "App" [aPattern, cPattern]

/-- `App(B, C)`. -/
def bcPattern : Pattern := .apply "App" [bPattern, cPattern]

/-- `App(C, A)`. -/
def caPattern : Pattern := .apply "App" [cPattern, aPattern]

theorem a_reified : (reifiedObject? congLanguage congRule congSpec [] aPattern T).isSome = true := by
  decide +kernel

def objA : Term (signatureOf congLanguage) [] T :=
  (reifiedObject? congLanguage congRule congSpec [] aPattern T).get a_reified

theorem objA_canonical : CanonicalObject objA ∧ erase objA = aPattern :=
  reifiedObject?_sound (Option.some_get a_reified).symm

theorem b_reified : (reifiedObject? congLanguage congRule congSpec [] bPattern T).isSome = true := by
  decide +kernel

def objB : Term (signatureOf congLanguage) [] T :=
  (reifiedObject? congLanguage congRule congSpec [] bPattern T).get b_reified

theorem objB_canonical : CanonicalObject objB ∧ erase objB = bPattern :=
  reifiedObject?_sound (Option.some_get b_reified).symm

theorem c_reified : (reifiedObject? congLanguage congRule congSpec [] cPattern T).isSome = true := by
  decide +kernel

def objC : Term (signatureOf congLanguage) [] T :=
  (reifiedObject? congLanguage congRule congSpec [] cPattern T).get c_reified

theorem ac_reified : (reifiedObject? congLanguage congRule congSpec [] acPattern T).isSome = true := by
  decide +kernel

/-- The object term `App(A, C)`. -/
def appAC : Term (signatureOf congLanguage) [] T :=
  (reifiedObject? congLanguage congRule congSpec [] acPattern T).get ac_reified

theorem appAC_canonical : CanonicalObject appAC ∧ erase appAC = acPattern :=
  reifiedObject?_sound (Option.some_get ac_reified).symm

theorem bc_reified : (reifiedObject? congLanguage congRule congSpec [] bcPattern T).isSome = true := by
  decide +kernel

/-- The object term `App(B, C)`. -/
def appBC : Term (signatureOf congLanguage) [] T :=
  (reifiedObject? congLanguage congRule congSpec [] bcPattern T).get bc_reified

theorem appBC_canonical : CanonicalObject appBC ∧ erase appBC = bcPattern :=
  reifiedObject?_sound (Option.some_get bc_reified).symm

theorem ca_reified : (reifiedObject? congLanguage congRule congSpec [] caPattern T).isSome = true := by
  decide +kernel

/-- The object term `App(C, A)`. -/
def appCA : Term (signatureOf congLanguage) [] T :=
  (reifiedObject? congLanguage congRule congSpec [] caPattern T).get ca_reified

theorem appCA_canonical : CanonicalObject appCA ∧ erase appCA = caPattern :=
  reifiedObject?_sound (Option.some_get ca_reified).symm

/-! ### `App(A, C) ⟶ App(B, C)`, on both sides -/

/-- **The reference step**, by its witness: the congruence rule matches `M := A`, `N := C`, its premise steps
`A` to `B` by the base rule, and binds `M' := B`. -/
theorem ac_reference (relEnv : Engine.RelationEnv) : ReferenceStep.Fixed.Step relEnv congLanguage acPattern bcPattern := by
  have base : ReferenceStep.Fixed.StepValid relEnv congLanguage aPattern (.rule 0 [] []) bPattern :=
    .rule (rule := baseRule) (final := []) rfl (by decide +kernel) (.nil _) (by decide +kernel)
  have premise : ReferenceStep.Fixed.PremisesValid relEnv congLanguage (ReferenceStep.captureSites congRule)
      [("N", cPattern), ("M", aPattern)] congRule.premises
      [.premiseStep (.rule 0 [] []) bPattern [("M'", bPattern)] [("M'", bPattern), ("N", cPattern), ("M", aPattern)]]
      [("M'", bPattern), ("N", cPattern), ("M", aPattern)] :=
    .cons (.step (source := .fvar "M") (target := .fvar "M'") (instantiated := aPattern) rfl (by decide +kernel)
      base (by decide +kernel) (by decide +kernel)) (.nil _)
  exact ⟨.rule 1 [("N", cPattern), ("M", aPattern)]
      [.premiseStep (.rule 0 [] []) bPattern [("M'", bPattern)] [("M'", bPattern), ("N", cPattern), ("M", aPattern)]],
    .rule (rule := congRule) rfl (by decide +kernel) premise (by decide +kernel)⟩

/-- The base rule has no metavariable. -/
def baseBodies : Bodies (signatureOf congLanguage) (metaArities (language := congLanguage)
    (congLanguage.rewrites.get ⟨0, by decide⟩) baseSite.left.spec) :=
  fun j => absurd (j.isLt.trans_eq
    (Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.metaArities_length _ _)) (Nat.not_lt_zero _)

theorem base_left : CanonicalObject (Mettapedia.OSLF.Binding.instantiate baseBodies baseSite.left.compiled.term) ∧
    erase (Mettapedia.OSLF.Binding.instantiate baseBodies baseSite.left.compiled.term) = aPattern := by
  decide +kernel

theorem base_right :
    CanonicalObject (Mettapedia.OSLF.Binding.instantiate baseBodies (outputTerm baseSite.left baseSite.right)) ∧
      erase (Mettapedia.OSLF.Binding.instantiate baseBodies (outputTerm baseSite.left baseSite.right)) = bPattern := by
  decide +kernel

/-- **The base rule derives `A ⟶ B`.** -/
theorem ab_holds : (presentation congLanguage).Holds (objectClaim objA objB) := by
  obtain ⟨assignment, concluded⟩ := (conclusion_instance_iff baseSite objA objB).mpr ⟨baseBodies,
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      congRule congSpec base_left.1 objA_canonical.1 (base_left.2.trans objA_canonical.2.symm),
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      congRule congSpec base_right.1 objB_canonical.1 (base_right.2.trans objB_canonical.2.symm)⟩
  have holds := holds_closed (language := congLanguage) ⟨(⟨0, by decide⟩, T), base_reads⟩ assignment (fun premise member => by
      have inside : premise ∈ baseSite.inference.premises := member
      rw [inference_premises_eq_nil (source := baseSite) rfl] at inside
      cases inside)
  exact concluded ▸ holds

theorem cong_spec : congSite.left.spec = congSpec := Option.some.inj congSite.left.attached.symm

/-- `M := A`, `N := C`, `M' := B`. -/
def congBodies : Bodies (signatureOf congLanguage) (metaArities (language := congLanguage)
    (congLanguage.rewrites.get ⟨1, by decide⟩) congSite.left.spec) :=
  cong_spec ▸ fun j => match j with
    | ⟨0, _⟩ => objA
    | ⟨1, _⟩ => objC
    | ⟨2, _⟩ => objB
    | ⟨k + 3, bound⟩ => absurd (show k + 3 < 3 from bound) (by omega)

theorem cong_left : CanonicalObject (Mettapedia.OSLF.Binding.instantiate congBodies congSite.left.compiled.term) ∧
    erase (Mettapedia.OSLF.Binding.instantiate congBodies congSite.left.compiled.term) = acPattern := by
  decide +kernel

theorem cong_right :
    CanonicalObject (Mettapedia.OSLF.Binding.instantiate congBodies (outputTerm congSite.left congSite.right)) ∧
      erase (Mettapedia.OSLF.Binding.instantiate congBodies (outputTerm congSite.left congSite.right)) =
        bcPattern := by
  decide +kernel

theorem cong_endpoints :
    (congSite.premises ⟨0, by decide⟩).step.binders = [] ∧ (congSite.premises ⟨0, by decide⟩).step.resultType = T := by
  decide +kernel

theorem cong_source_instance :
    CanonicalObject (endpointInstance congSite ⟨0, by decide⟩ congBodies (by decide)
        (congSite.premises ⟨0, by decide⟩).source) ∧
      erase (endpointInstance congSite ⟨0, by decide⟩ congBodies (by decide)
        (congSite.premises ⟨0, by decide⟩).source) = aPattern := by
  decide +kernel

theorem cong_target_instance :
    CanonicalObject (endpointInstance congSite ⟨0, by decide⟩ congBodies (by decide)
        (congSite.premises ⟨0, by decide⟩).target) ∧
      erase (endpointInstance congSite ⟨0, by decide⟩ congBodies (by decide)
        (congSite.premises ⟨0, by decide⟩).target) = bPattern := by
  decide +kernel

/-- **The congruence rule derives `App(A, C) ⟶ App(B, C)`**, from its premise `A ⟶ B`, derived by the base rule. -/
theorem acbc_holds : (presentation congLanguage).Holds (objectClaim appAC appBC) := by
  have leftIs : Mettapedia.OSLF.Binding.instantiate congBodies congSite.left.compiled.term = appAC :=
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      congRule congSpec cong_left.1 appAC_canonical.1 (cong_left.2.trans appAC_canonical.2.symm)
  have rightIs : Mettapedia.OSLF.Binding.instantiate congBodies (outputTerm congSite.left congSite.right) = appBC :=
    Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.TargetReification.CanonicalObject.erase_injective
      congRule congSpec cong_right.1 appBC_canonical.1 (cong_right.2.trans appBC_canonical.2.symm)
  have conclusion : congSite.conclusion.instantiate
      (fun i => includeTerm (noMetas (signatureOf congLanguage)) (congBodies i)) = objectClaim appAC appBC :=
    congrArg₂ (claim (F := objectFrame (signatureOf congLanguage)))
      ((instantiate_includeBodies _ congBodies congSite.left.compiled.term).trans (congrArg _ leftIs))
      ((instantiate_includeBodies _ congBodies (outputTerm congSite.left congSite.right)).trans (congrArg _ rightIs))
  have premiseClaim : ((congSite.premises ⟨0, by decide⟩).toClaim congSite.left).instantiate
      (fun i => includeTerm (noMetas (signatureOf congLanguage)) (congBodies i)) = objectClaim objA objB := by
    rw [premise_instance congSite ⟨0, by decide⟩ congBodies]
    exact claim_eq_of_heq cong_endpoints.1 cong_endpoints.2
      (heq_of_canonical congRule congSpec cong_endpoints.1 cong_endpoints.2 cong_source_instance.1
        objA_canonical.1 (cong_source_instance.2.trans objA_canonical.2.symm))
      (heq_of_canonical congRule congSpec cong_endpoints.1 cong_endpoints.2 cong_target_instance.1
        objB_canonical.1 (cong_target_instance.2.trans objB_canonical.2.symm))
  have holds := holds_closed (language := congLanguage) ⟨(⟨1, by decide⟩, T), cong_reads⟩ (fun i => includeTerm (noMetas (signatureOf congLanguage)) (congBodies i))
    (fun premise member => by
      have inside : premise ∈ congSite.inference.premises := member
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp inside
      obtain rfl : j = ⟨0, by decide⟩ := Fin.ext (by
        have bound : j.val < 1 := j.isLt
        show j.val = 0
        omega)
      exact (congrArg (fun judgment => (presentation congLanguage).Holds judgment) premiseClaim).mpr ab_holds)
  exact conclusion ▸ holds

/-- **A step on both sides**, each checked on its own: `App(A, C) ⟶ App(B, C)` is a reference step of the
language, and the presentation derives the claim that the object term `App(A, C)` steps to `App(B, C)`. -/
theorem ac_step (relEnv : Engine.RelationEnv) :
    ReferenceStep.Fixed.Step relEnv congLanguage (erase appAC) (erase appBC) ∧
      (presentation congLanguage).Holds (objectClaim appAC appBC) := by
  rw [appAC_canonical.2, appBC_canonical.2]
  exact ⟨ac_reference relEnv, acbc_holds⟩

/-! ### The adequacy theorem applies -/

/-- A pattern headed by a constructor that a constructor-headed pattern matches is headed by it too. -/
theorem apply_of_matchPatternReading {equivalent : Pattern → Pattern → Bool} {reading : OccurrenceReading}
    {path : List Nat} {depth : Nat} {label : String} {patterns : List Pattern} {term : Pattern}
    (matched : matchPatternReading equivalent reading path depth (.apply label patterns) term ≠ []) :
    ∃ arguments, term = .apply label arguments := by
  cases term
  case apply other arguments =>
    by_cases same : label = other
    · exact ⟨arguments, by rw [same]⟩
    · simp [matchPatternReading, same] at matched
  all_goals simp [matchPatternReading] at matched

/-- A term a rule of the language matches has sort `T`. -/
theorem sort_of_matched {rule : RewriteRule} {label : String} {patterns : List Pattern}
    (left : rule.left = .apply label patterns) {ty : TypeExpr} (s : Term (signatureOf congLanguage) [] ty)
    (matched : ReferenceStep.matchRule rule (erase s) ≠ []) : ty = T := by
  unfold ReferenceStep.matchRule at matched
  rw [left] at matched
  obtain ⟨arguments, erased⟩ := apply_of_matchPatternReading matched
  have typed := Mettapedia.GSLT.LanguageDef.BindingSyntax.erase_typed s
  rw [erased] at typed
  obtain ⟨declaration, member, rfl⟩ := sort_of_apply typed
  rw [cong_categories declaration member]
  rfl

/-- Every rule that matches a term reads at its sort. -/
theorem cong_reads_all : ∀ (n : Fin congLanguage.rewrites.length) (ty : TypeExpr)
    (s : Term (signatureOf congLanguage) [] ty), CanonicalObject s →
    ReferenceStep.matchRule (congLanguage.rewrites.get n) (erase s) ≠ [] →
      (Authored.read congLanguage n ty).isSome = true := by
  intro n ty s _ matched
  obtain ⟨m, bound⟩ := n
  match m, bound, matched with
  | 0, _, matched =>
      obtain rfl := sort_of_matched rfl s matched
      exact base_reads
  | 1, _, matched =>
      obtain rfl := sort_of_matched rfl s matched
      exact cong_reads
  | m + 2, bound, _ => exact absurd (show m + 2 < 2 from bound) (by omega)

/-- Every metavariable of every rule has a closed body. -/
theorem cong_inhabited : ∀ (n : Fin congLanguage.rewrites.length) (ty : TypeExpr)
    (read : (Authored.read congLanguage n ty).isSome = true),
    Nonempty (Bodies (signatureOf congLanguage) (metaArities (language := congLanguage) (congLanguage.rewrites.get n)
      ((Authored.read congLanguage n ty).get read).left.spec)) := by
  intro n ty read
  obtain rfl := cong_sorts n ty read
  obtain ⟨m, bound⟩ := n
  match m, bound, read with
  | 0, _, _ =>
      exact ⟨fun j => absurd (j.isLt.trans_eq
        (Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.metaArities_length _ _)) (Nat.not_lt_zero _)⟩
  | 1, _, read =>
      refine ⟨fun j => ?_⟩
      rw [cong_arities _ ((Authored.read congLanguage ⟨1, by decide⟩ T).get read).left.attached j]
      exact objA
  | m + 2, bound, _ => exact absurd (show m + 2 < 2 from bound) (by omega)

/-- **The completeness direction finds the claim** from the reference step alone. -/
theorem ac_complete (relEnv : Engine.RelationEnv) :
    ∃ t, (presentation congLanguage).Holds (objectClaim appAC t) ∧ erase t = erase appBC :=
  holds_complete_congruence (relEnv := relEnv) cong_class cong_inhabited cong_reads_all appAC_canonical.1
    (by rw [appAC_canonical.2, appBC_canonical.2]; exact ac_reference relEnv)

/-! ### `App(C, A)` does not step, on both sides -/

/-- A term no rule matches does not step. -/
theorem stuck_of_unmatched {relEnv : Engine.RelationEnv} {source : Pattern}
    (unmatched : ∀ rule ∈ congLanguage.rewrites, ReferenceStep.matchRule rule source = []) :
    ∀ witness p, ¬ ReferenceStep.Fixed.StepValid relEnv congLanguage source witness p := by
  intro witness p valid
  cases valid with
  | @rule _ _ index rule initial final witnesses found matched premises reduced =>
      rw [ReferenceStep.Inputs.left_literal, unmatched rule (List.mem_of_getElem? found)] at matched
      cases matched

theorem c_unmatched : ∀ rule ∈ congLanguage.rewrites, ReferenceStep.matchRule rule cPattern = [] := by
  decide +kernel

/-- **A non-step on both sides.** `App(C, A)` has no reference step: the congruence rule steps only the function
position, and `C` does not step; the presentation derives no claim from the object term `App(C, A)`. -/
theorem ca_irreducible (relEnv : Engine.RelationEnv) :
    (∀ p, ¬ ReferenceStep.Fixed.Step relEnv congLanguage (erase appCA) p) ∧
      ∀ t, ¬ (presentation congLanguage).Holds (objectClaim appCA t) := by
  have refused : ∀ p, ¬ ReferenceStep.Fixed.Step relEnv congLanguage (erase appCA) p := by
    rw [appCA_canonical.2]
    rintro p ⟨witness, valid⟩
    cases valid with
    | @rule _ _ index rule initial final witnesses found matched premises reduced =>
        have member := List.mem_of_getElem? found
        simp only [congLanguage, LanguageDef.Source.ofRows, List.mem_cons, List.not_mem_nil, or_false] at member
        rw [ReferenceStep.Inputs.left_literal] at matched
        rcases member with rfl | rfl
        · have none : ReferenceStep.matchRule baseRule caPattern = [] := by decide +kernel
          rw [none] at matched
          cases matched
        · have only : ReferenceStep.matchRule congRule caPattern = [[("N", aPattern), ("M", cPattern)]] := by
            decide +kernel
          rw [only, List.mem_singleton] at matched
          subst matched
          cases premises with
          | cons head rest =>
              cases head with
              | base isBase _ => simp [ReferenceStep.isBase] at isBase
              | @step _ _ matched' result _ src tgt instantiated candidate subWitness endpoints moved stepped _ _ =>
                  simp only [ReferenceStep.stepEndpoints, Option.some.injEq, Prod.mk.injEq] at endpoints
                  obtain ⟨rfl, rfl⟩ := endpoints
                  have computed : ReferenceStep.applyBindingsMoved? (ReferenceStep.captureSites congRule)
                      [("N", aPattern), ("M", cPattern)]
                      (ReferenceStep.stepDepth (ReferenceStep.captureSites congRule)
                        (.scopedStep ⟨[], T, .fvar "M", .fvar "M'"⟩)) (.fvar "M") = some cPattern := by
                    decide +kernel
                  obtain rfl : cPattern = instantiated := Option.some.inj (computed.symm.trans moved)
                  exact stuck_of_unmatched c_unmatched _ _ stepped
  exact ⟨refused, fun t holds => refused _ (holds_sound_congruence cong_class holds)⟩

end CongruenceControls

#print axioms step_of_premises
#print axioms holds_sound_congruence
#print axioms ruleReduct?_congruence
#print axioms premisesValid_congruence
#print axioms premisesValid_congruence_inv
#print axioms endpointInstance_heq
#print axioms endpoint_sort
#print axioms left_of_raw
#print axioms holds_of_stepValid
#print axioms holds_complete_congruence
#print axioms holds_adequate_congruence
#print axioms CongruenceControls.cong_class
#print axioms CongruenceControls.ac_step
#print axioms CongruenceControls.ac_complete
#print axioms CongruenceControls.ca_irreducible

end Mettapedia.GSLT.Compilation.Correctness.CoreRewrites
