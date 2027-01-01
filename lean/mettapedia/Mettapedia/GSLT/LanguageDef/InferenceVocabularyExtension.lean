module

public import Mettapedia.GSLT.LanguageDef.InferenceRuntimeAdequacy
public import Mettapedia.GSLT.LanguageDef.InferenceNewJudgmentConservativity

/-!
# When extension changes the reading of a proof article

Rule lookup and classification of atoms are different dependencies.
Appending fresh constructor declarations can make an old, formerly
opaque atom structural. For an accepted article, all other structural
applications already have declarations, so this is the only loss.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.InferenceVocabularyExtension

open Mettapedia.OSLF.MeTTaIL.Syntax
open InferenceChecker hiding fixedConstructorsValid fixedConstructorListsValid
open InferenceLanguageWire

abbrev runtime (d : ValidatedCalculusLanguageDef) := RuntimeInferenceLanguage.ofDefinition d.1

variable {base : ValidatedCalculusLanguageDef} (e : ValidatedCalculusLanguageExtension base)

def bucket (d : ValidatedCalculusLanguageDef) (head : String) :=
  (runtime d).constructors.filter (fun entry => entry.head == head)

theorem bucket_length (d : ValidatedCalculusLanguageDef) (head : String) :
    (bucket d head).length ≤ 1 := by
  have valid := d.2
  simp only [CalculusLanguageDef.isValid, CalculusLanguageDef.hasValidLocalRules,
    Bool.and_eq_true] at valid
  have labels := LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil _
    (List.isEmpty_iff.mp valid.1.1.1.1.1)
  have unique : ((runtime d).constructors.map ConstructorSignature.head).Nodup := by
    simpa [runtime, RuntimeInferenceLanguage.ofDefinition, ConstructorSignature.ofGrammarRule,
      Function.comp_def] using labels
  have sub : (bucket d head).Sublist (runtime d).constructors := List.filter_sublist
  have distinct := unique.sublist (sub.map ConstructorSignature.head)
  have matchHead (x : ConstructorSignature) (mem : x ∈ bucket d head) : x.head = head :=
    eq_of_beq (List.mem_filter.mp mem).2
  cases h : bucket d head with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have ha := matchHead a (by simp [h])
      have hb := matchHead b (by simp [h])
      simp [h, ha, hb] at distinct

def Safe (h : String) : Prop :=
  ∀ r ∈ e.extension.newTerms, r.label = h → r.params = []

def extra (h : String) :=
  (e.extension.newTerms.map ConstructorSignature.ofGrammarRule).filter fun r => r.head == h

theorem bucket_append (h : String) :
    bucket e.target h = bucket base h ++ extra e h := by
  change ((base.1.terms ++ e.extension.newTerms).map ConstructorSignature.ofGrammarRule).filter _ = _
  rw [List.map_append, List.filter_append]
  rfl

theorem safe_iff (h : String) :
    Safe e h ↔ ∀ r ∈ extra e h, r.arity = 0 := by
  simp [Safe, extra, ConstructorSignature.ofGrammarRule]

/-- No additional check for positive arities. -/
theorem application_iff (h : String) (n : ℕ)
    (ok : (runtime base).constructorApplicationValid h n = true) :
    (runtime e.target).constructorApplicationValid h n = true ↔ (n = 0 → Safe e h) := by
  have bound := bucket_length e.target h
  have closed (d : ValidatedCalculusLanguageDef) :
      (runtime d).constructorApplicationValid h n =
      match bucket d h with
      | [] => n == 0
      | [a] => a.arity == n
      | _ => false := by
    unfold RuntimeInferenceLanguage.constructorApplicationValid bucket
    cases (runtime d).constructors.filter (fun entry => entry.head == h) with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl
  rw [closed] at ok ⊢
  rw [bucket_append] at bound ⊢
  rw [safe_iff]
  cases old : bucket base h with
  | nil =>
    simp [old] at ok
    subst n
    cases more : extra e h with
    | nil => simp
    | cons x rest =>
      cases rest with
      | nil => simp
      | cons => simp [old, more] at bound
  | cons x rest =>
    have empty : extra e h = [] := by
      simp only [old, List.length_append, List.length_cons] at bound
      exact List.length_eq_zero_iff.mp (by omega)
    rw [empty, List.append_nil]
    rw [old] at ok
    simp [ok]

def Clear (refs : List (String × ℕ)) : Prop :=
  ∀ h, (h,0) ∈ refs → Safe e h

theorem clear_append (xs ys : List (String × ℕ)) :
    Clear e (xs ++ ys) ↔ Clear e xs ∧ Clear e ys := by
  simp [Clear, or_imp, forall_and]

/-- Constructor references omit certain metasyntax nodes. Each such
special form has arguments, so no nullary occurrence is omitted. -/
theorem clear_apply (h : String) (ps : List Pattern) :
    Clear e (Pattern.apply h ps).constructorRefs ↔
      (ps.length = 0 → Safe e h) ∧ Clear e (Pattern.constructorRefsList ps) := by
  simp only [Pattern.constructorRefs]
  split <;> simp [Clear, or_imp, forall_and, eq_comm (a := 0)]

open RuntimeInferenceLanguage (fixedConstructorsValid fixedConstructorListsValid proofPayloadsValid
  proofPayloadListsValid)

mutual

theorem term_iff (p : Pattern) (ok : (runtime base).fixedConstructorsValid p = true) :
    (runtime e.target).fixedConstructorsValid p = true ↔ Clear e p.constructorRefs := by
  cases p with
  | bvar | fvar => simp [fixedConstructorsValid, Pattern.constructorRefs, Clear]
  | apply h ps =>
    rw [fixedConstructorsValid, Bool.and_eq_true] at ok
    rw [fixedConstructorsValid, Bool.and_eq_true, clear_apply,
      application_iff e _ _ ok.1, terms_iff _ ok.2]
  | lambda _ body | multiLambda _ _ body =>
    rw [fixedConstructorsValid] at ok
    rw [fixedConstructorsValid, Pattern.constructorRefs]
    exact term_iff body ok
  | subst body val =>
    rw [fixedConstructorsValid, Bool.and_eq_true] at ok
    rw [fixedConstructorsValid, Bool.and_eq_true, Pattern.constructorRefs, clear_append,
      term_iff body ok.1, term_iff val ok.2]
  | collection _ ps _ =>
    rw [fixedConstructorsValid] at ok
    rw [fixedConstructorsValid, Pattern.constructorRefs]
    exact terms_iff ps ok
termination_by sizeOf p

theorem terms_iff (ps : List Pattern) (ok : (runtime base).fixedConstructorListsValid ps = true) :
    (runtime e.target).fixedConstructorListsValid ps = true ↔ Clear e (Pattern.constructorRefsList ps) := by
  cases ps with
  | nil => simp [fixedConstructorListsValid, Pattern.constructorRefsList, Clear]
  | cons p ps =>
    rw [fixedConstructorListsValid, Bool.and_eq_true] at ok
    rw [fixedConstructorListsValid, Bool.and_eq_true, Pattern.constructorRefsList, clear_append,
      term_iff _ ok.1, terms_iff _ ok.2]
termination_by sizeOf ps

end

mutual

def refs : RawProof → List (String × ℕ)
  | .node inst children => Pattern.constructorRefsList inst.arguments ++ childrenRefs children
termination_by p => sizeOf p

def childrenRefs : List RawProof → List (String × ℕ)
  | [] => []
  | p :: ps => refs p ++ childrenRefs ps
termination_by ps => sizeOf ps

end

mutual

theorem article_iff (p : RawProof) (ok : (runtime base).proofPayloadsValid p = true) :
    (runtime e.target).proofPayloadsValid p = true ↔ Clear e (refs p) := by
  cases p with
  | node inst children =>
    rw [proofPayloadsValid, Bool.and_eq_true] at ok
    rw [proofPayloadsValid, Bool.and_eq_true, refs, clear_append, terms_iff e _ ok.1,
      children_iff children ok.2]
termination_by sizeOf p

theorem children_iff (ps : List RawProof) (ok : (runtime base).proofPayloadListsValid ps = true) :
    (runtime e.target).proofPayloadListsValid ps = true ↔ Clear e (childrenRefs ps) := by
  cases ps with
  | nil => simp [proofPayloadListsValid, childrenRefs, Clear]
  | cons p ps =>
    rw [proofPayloadListsValid, Bool.and_eq_true] at ok
    rw [proofPayloadListsValid, Bool.and_eq_true, childrenRefs, clear_append,
      article_iff p ok.1, children_iff ps ok.2]
termination_by sizeOf ps

end

/-- A fixed accepted proof needs only the new declarations and its
old references. No second rule lookup or proof search is required. -/
theorem replay_iff {goal : Pattern} {p : RawProof}
    (ok : (runtime base).checkRaw goal p = true) :
    (runtime e.target).checkRaw goal p = true ↔ Clear e (refs p) := by
  obtain ⟨closed, derivation, eq⟩ := (RuntimeInferenceLanguage.checkRaw_iff ..).mp ok
  have carried : ∃ d : Derivation e.target goal, d.erase = p :=
    ⟨e.transport derivation, (Derivation.erase_transport e.refines _).trans eq⟩
  rw [runtime, RuntimeInferenceLanguage.checkRaw_iff, and_iff_left carried]
  exact article_iff e p closed

def recheck (uses : List (String × ℕ)) : Bool :=
  e.extension.newTerms.all fun r => r.params.isEmpty || !uses.contains (r.label, 0)

theorem recheck_iff (uses : List (String × ℕ)) :
    recheck e uses = true ↔ Clear e uses := by
  simp [recheck, Clear, Safe]
  grind

theorem recheck_exact {goal : Pattern} {p : RawProof}
    (ok : (runtime base).checkRaw goal p = true) :
    recheck e (refs p) = (runtime e.target).checkRaw goal p := by
  rw [Bool.eq_iff_iff, recheck_iff, replay_iff e ok]

/-- With new-judgment-only additions and a previously valid payload,
generic conservativity leaves exactly the vocabulary test. -/
theorem conservative_iff
    (conservative : e.policy = .newJudgmentsOnly)
    {goal : Pattern} (shape : base.1.hasJudgmentShape goal = true)
    (p : RawProof) (closed : (runtime base).proofPayloadsValid p = true) :
    (runtime e.target).checkRaw goal p = true ↔
      (runtime base).checkRaw goal p = true ∧ Clear e (refs p) := by
  have inherited :=
    InferenceNewJudgmentConservativity.ValidatedCalculusLanguageExtension.checkRaw_iff_base_of_newJudgmentsOnly
      e conservative shape p
  simp only [runtime, RuntimeInferenceLanguage.checkRaw_iff,
    ← G2_checkRaw_iff_exists_derivation_erases_to, inherited]
  rw [article_iff e p closed, closed, eq_self, true_and, and_comm]

/-- No valid later constructor can take a name already used as a
judgment head. -/
theorem judgment_reserved {h : String} (used : h ∈ base.1.judgmentHeads) :
    Safe e h := by
  intro r hr eq
  have valid := e.target.2
  simp only [CalculusLanguageDef.isValid, CalculusLanguageDef.judgmentSignatureValid,
    Bool.and_eq_true] at valid
  have protectedName := valid.1.1.2.2
  have remains : h ∈ e.target.1.judgmentHeads := by
    change h ∈ (base.1.judgments ++ e.extension.newJudgments).map JudgmentDecl.head
    rw [List.map_append]
    exact List.mem_append_left _ used
  have clash : e.target.1.terms.any (fun d => d.label == h) = true :=
    List.any_eq_true.mpr ⟨r, List.mem_append_right _ hr, by simp [eq]⟩
  have nonclash := List.all_eq_true.mp protectedName h remains
  simp [clash] at nonclash

/-- All potential new conflicts of an old accepted article. -/
def exposed (d : ValidatedCalculusLanguageDef) (p : RawProof) : Set String :=
  {h | (h,0) ∈ refs p ∧ h ∉ d.1.judgmentHeads ∧ h ∉ d.1.terms.map GrammarRule.label}

theorem declared_safe {h : String} (used : h ∈ base.1.terms.map GrammarRule.label) :
    Safe e h := by
  intro r hr eq
  have valid := e.disjoint
  simp only [CalculusLanguageExtension.disjointFrom, Bool.and_eq_true] at valid
  have no := List.all_eq_true.mp valid.1.1.1.1.2 r hr
  obtain ⟨old, known, matchesName⟩ := List.mem_map.mp used
  have seen : base.1.terms.any (fun d => d.label == r.label) = true :=
    List.any_eq_true.mpr ⟨old, known, by simp [eq, matchesName]⟩
  simp [seen] at no

theorem clear_iff (p : RawProof) :
    Clear e (refs p) ↔ ∀ h ∈ exposed base p, Safe e h := by
  constructor
  · exact fun safe h mem => safe h mem.1
  · intro test h used
    by_cases judgment : h ∈ base.1.judgmentHeads
    · exact judgment_reserved e judgment
    by_cases declared : h ∈ base.1.terms.map GrammarRule.label
    · exact declared_safe e declared
    exact test h ⟨used, judgment, declared⟩

namespace Controls

/-- A raw proof from the existing inference corpus uses the bare
symbol A. Only the constructor vocabulary changes. -/
def addUnary (h : String) : CalculusLanguageExtension where
  newTypes := [TypeDecl.plain "Expression"]
  newTerms := [
    { label := h, category := "Expression",
      params := [.simple "body" (.base "Expression")], syntaxPattern := [.nonTerminal "body"] }]

theorem unary_valid (h : String) (free : h ∉ corpus.1.judgmentHeads) : ((addUnary h).apply corpus.1).isValid = true := by
  have validated : ((addUnary h).apply corpus.1).toSource.validate = [] := by
    apply LanguageDef.Source.validate_eq_nil_of_constructorOnly <;>
      simp [addUnary, CalculusLanguageExtension.apply, corpus, corpusDefinition,
        LanguageDef.Source.empty, LanguageDef.Source.typeNames, TypeDecl.plain, TermParam.typeExpr,
        TypeExpr.baseNames, TermParam.bodyName]
  change h ∉ ["Fact", "Edge", "Path"] at free
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at free
  unfold CalculusLanguageDef.isValid CalculusLanguageDef.hasValidLocalRules
  rw [validated]
  simp [free.1, free.2.1, free.2.2, addUnary, CalculusLanguageExtension.apply, corpus,
    corpusDefinition, LanguageDef.Source.empty,
    CalculusLanguageDef.judgmentSignatureValid, CalculusLanguageDef.judgmentHeads,
    CalculusLanguageDef.ruleIds, CalculusLanguageDef.conversionDeclarationValid,
    factRule, edgeRule, stepRule, InferenceChecker.ruleId, judgmentDecl, judgmentFact,
    judgmentEdge, judgmentPath, RuleSchema.isValidIn, CalculusLanguageDef.judgmentSchemaValid,
    CalculusLanguageDef.lookupJudgment?, InferenceChecker.fixedConstructorsValid,
    RuleSchema.isLocallyValid, RuleSchema.metavariableNames, RuleSchema.occurrences,
    RuleSchema.patterns, patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest, InferenceChecker.fixedConstructorListsValid,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  decide

def unary (h : String) (free : h ∉ corpus.1.judgmentHeads) : ValidatedCalculusLanguageExtension corpus where
  extension := addUnary h
  policy := .newJudgmentsOnly
  disjoint := rfl
  policyHolds := rfl
  valid := unary_valid h free

theorem fact_initial :
    (runtime corpus).checkRaw (judgmentFact theoryData aData) factProof = true := by
  apply RuntimeInferenceLanguage.checkRaw_complete _ _ _ corpus_fact_accepts
  simp [RuntimeInferenceLanguage.ofDefinition, corpus, corpusDefinition,
    LanguageDef.Source.empty, factProof, theoryData, aData,
    proofPayloadsValid, proofPayloadListsValid, fixedConstructorListsValid, fixedConstructorsValid,
    RuntimeInferenceLanguage.constructorApplicationValid]

theorem old_fact_now_structural :
    checkRaw (unary "A" (by decide)).target (judgmentFact theoryData aData) factProof = true ∧
    (runtime (unary "A" (by decide)).target).checkRaw (judgmentFact theoryData aData) factProof = false := by
  refine ⟨checkRaw_true_of_ruleLookupRefines (unary "A" (by decide)).refines corpus_fact_accepts, ?_⟩
  rw [← recheck_exact (unary "A" (by decide)) fact_initial]
  simp [factProof, refs, childrenRefs, theoryData, aData, Pattern.constructorRefs,
    Pattern.constructorRefsList, recheck, unary, addUnary]

theorem probe_iff (h : String) (free : h ∉ corpus.1.judgmentHeads)
    (p : RawProof) :
    Clear (unary h free) (refs p) ↔ h ∉ exposed corpus p := by
  rw [clear_iff]
  simp [Safe, unary, addUnary]
  exact ⟨fun no mem => no h mem rfl, fun no other mem eq => no (eq.symm ▸ mem)⟩

/-- Every distinct exposed-name set is separated by one validated
unary addition. The occurrences can belong to different goals and
different proof trees. -/
theorem future_iff {a b : RawProof} {x y : Pattern}
    (first : (runtime corpus).checkRaw x a = true)
    (second : (runtime corpus).checkRaw y b = true) :
    (∀ later : ValidatedCalculusLanguageExtension corpus,
      (runtime later.target).checkRaw x a = (runtime later.target).checkRaw y b) ↔
      exposed corpus a = exposed corpus b := by
  simp only [Bool.eq_iff_iff, replay_iff _ first, replay_iff _ second]
  constructor
  · intro test
    ext h
    by_cases free : h ∈ corpus.1.judgmentHeads
    · exact iff_of_false (fun mem => mem.2.1 free) (fun mem => mem.2.1 free)
    have diff := test (unary h free)
    rw [probe_iff, probe_iff] at diff
    exact not_iff_not.mp diff
  · intro eq later
    rw [clear_iff, clear_iff, eq]

end Controls

end Mettapedia.GSLT.LanguageDef.InferenceVocabularyExtension
