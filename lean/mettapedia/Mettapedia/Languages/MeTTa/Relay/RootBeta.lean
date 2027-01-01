module

public import Mettapedia.GSLT.LanguageDef.InferencePresentationWire
public import Mettapedia.GSLT.LanguageDef.InferenceConstructorSubstitution
public import Mettapedia.GSLT.LanguageDef.CalculusLanguageDef

/-!
# Checked nonempty paths of root beta contractions

The lambda guest has three ordered inference rules. Its search policy
is not part of proof checking. A proposal at any fuel cut can carry a
checked path even when another step remains possible.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RootBeta

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef
open InferenceChecker InferenceLanguageWire InferenceCettaWire

def redex (body arg : Pattern) : Pattern :=
  .apply "App" [.apply "Lam" [.lambda none body], arg]

def step (s t : Pattern) : Pattern := .apply "Step" [s,t]
def path (s t : Pattern) : Pattern := .apply "Path" [s,t]

def beta : RuleSchema where
  id := ⟨"beta"⟩
  metavariables := [("body",1),("arg",0),("out",0)]
  premises := []
  conclusion := step (redex (.fvar "body") (.fvar "arg")) (.fvar "out")
  sideConditions := [.explicitSubstitution 0 0 1 2]

def single : RuleSchema where
  id := ⟨"single"⟩
  metavariables := [("x",0),("y",0)]
  premises := [step (.fvar "x") (.fvar "y")]
  conclusion := path (.fvar "x") (.fvar "y")

def more : RuleSchema where
  id := ⟨"more"⟩
  metavariables := [("x",0),("y",0),("z",0)]
  premises := [step (.fvar "x") (.fvar "y"), path (.fvar "y") (.fvar "z")]
  conclusion := path (.fvar "x") (.fvar "z")

def op (label : String) (params : List TermParam) : GrammarRule where
  label := label
  category := "Term"
  params := params
  syntaxPattern := []

def definition : CalculusLanguageDef where
  name := "RootBeta"
  types := [TypeDecl.plain "Term"]
  terms := [op "Lam" [.abstractionWithBinder "x" "body" (.base "Term")],
    op "App" [.simple "f" (.base "Term"),.simple "x" (.base "Term")],
    op "a" [], op "b" [], op "y" []]
  equations := []
  rewrites := []
  judgments := [⟨"Step",2⟩,⟨"Path",2⟩]
  rules := [beta,single,more]

private theorem language_valid : definition.toSource.validate = [] := by
  apply LanguageDef.Source.validate_eq_nil_of_constructorOnly definition.toSource <;>
    simp [definition, op, LanguageDef.Source.typeNames, TypeDecl.plain, TermParam.typeExpr,
      TermParam.abstractionWithBinder, TypeExpr.baseNames]

set_option maxHeartbeats 1500000 in
theorem definition_valid : definition.isValid = true := by
  unfold CalculusLanguageDef.isValid CalculusLanguageDef.hasValidLocalRules
  rw [language_valid]
  simp [definition, op,
    CalculusLanguageDef.ruleIds, CalculusLanguageDef.judgmentSignatureValid,
    CalculusLanguageDef.judgmentHeads, CalculusLanguageDef.conversionDeclarationValid,
    CalculusLanguageDef.lookupJudgment?, RuleSchema.isValidIn, RuleSideCondition.isValidFor,
    RuleSchema.isLocallyValid, RuleSchema.metavariableNames, RuleSchema.occurrences,
    RuleSchema.patterns, patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    CalculusLanguageDef.judgmentSchemaValid, fixedConstructorsValid,
    fixedConstructorListsValid, languageHasConstructorArity, Pattern.isWellScoped,
    Pattern.isWellScopedAt, Pattern.isWellScopedListAt, Pattern.hasCanonicalBinderMetadata,
    Pattern.hasCanonicalBinderMetadataList, Pattern.zipHead, Pattern.mapHead, Pattern.evalHead,
    beta, single, more, step, path, redex]
  decide

def checked : ValidatedCalculusLanguageDef := ⟨definition, definition_valid⟩

def guest := definition.toGSLTOfEquationFree definition_valid rfl

def rootNode (b a t : Pattern) : RuleInstance := ⟨beta.id, [b,a,t]⟩
def oneNode (s t : Pattern) : RuleInstance := ⟨single.id, [s,t]⟩
def nextNode (s u t : Pattern) : RuleInstance := ⟨more.id, [s,u,t]⟩

theorem root_iff (b a t : Pattern) (ps : List Pattern) (g : Pattern) :
    instantiateRule? checked (rootNode b a t) = some (ps, g) ↔
      argumentValidAt 1 b = true ∧ argumentValidAt 0 a = true ∧
      argumentValidAt 0 t = true ∧ instantiateBVar a b = t ∧
      ps = [] ∧ g = step (redex b a) t := by
  simp [rootNode, instantiateRule?, CalculusLanguageDef.lookupRule?, checked, definition, beta, single, more,
    argumentsValidAt, RuleSchema.sideConditionsHold, step, path, redex, instantiateSchemas?,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemasAt?, lookupArgumentAt?, and_assoc]

  intro _ _ _ _ _
  exact eq_comm

theorem one_iff (s t : Pattern) (ps : List Pattern) (g : Pattern) :
    instantiateRule? checked (oneNode s t) = some (ps, g) ↔
      argumentValidAt 0 s = true ∧ argumentValidAt 0 t = true ∧
      [step s t] = ps ∧ path s t = g := by
  simp [oneNode, instantiateRule?, CalculusLanguageDef.lookupRule?, checked, definition, beta, single, more,
    argumentsValidAt, RuleSchema.sideConditionsHold, step, path, redex, instantiateSchemas?,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemasAt?, lookupArgumentAt?, and_assoc]

theorem next_iff (s u t : Pattern) (ps : List Pattern) (g : Pattern) :
    instantiateRule? checked (nextNode s u t) = some (ps, g) ↔
      argumentValidAt 0 s = true ∧ argumentValidAt 0 u = true ∧
      argumentValidAt 0 t = true ∧ [step s u, path u t] = ps ∧ path s t = g := by
  simp [nextNode, instantiateRule?, CalculusLanguageDef.lookupRule?, checked, definition, beta, single, more,
    argumentsValidAt, RuleSchema.sideConditionsHold, step, path, redex, instantiateSchemas?,
    instantiateSchema?, instantiateSchemaAt?, instantiateSchemasAt?, lookupArgumentAt?, and_assoc]

/-- Independently of the proposal format, contract the outer application
by opening its binder. Checks of the scopes at each end are explicit. -/
inductive Contracts : Pattern → Pattern → Prop where
  | beta {b a t : Pattern} :
    argumentValidAt 1 b = true → argumentValidAt 0 a = true →
    argumentValidAt 0 t = true → instantiateBVar a b = t →
    Contracts (redex b a) t

inductive Walk : Pattern → Pattern → Prop where
  | one {s t} : Contracts s t → Walk s t
  | more {s u t} : Contracts s u → Walk u t → Walk s t

inductive Means : Pattern → Prop where
  | step {s t} : Contracts s t → Means (RootBeta.step s t)
  | path {s t} : Walk s t → Means (RootBeta.path s t)

private theorem pair_slots (xs : List Pattern) (h : xs.length = 2) :
    ∃ a b, xs = [a,b] := by
  obtain ⟨a, ys, rfl, size⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b, zs, rfl, empty⟩ := List.length_eq_succ_iff.mp size
  have tail : zs = [] := List.length_eq_zero_iff.mp empty
  exact ⟨a, b, by rw [tail]⟩

private theorem triple_slots (xs : List Pattern) (h : xs.length = 3) :
    ∃ a b c, xs = [a,b,c] := by
  obtain ⟨a, ys, rfl, size⟩ := List.length_eq_succ_iff.mp h
  obtain ⟨b,c,rfl⟩ := pair_slots ys size
  exact ⟨a,b,c,rfl⟩

private theorem on_step {g s t} (truth : Means g) (shape : g = step s t) : Contracts s t := by
  cases truth with
  | step h =>
    simp [step] at shape
    obtain ⟨rfl,rfl⟩ := shape
    exact h
  | path h => simp [step, path] at shape

private theorem on_path {g s t} (truth : Means g) (shape : g = path s t) : Walk s t := by
  cases truth with
  | path h =>
    simp [path] at shape
    obtain ⟨rfl,rfl⟩ := shape
    exact h
  | step h => simp [step, path] at shape

theorem node_sound (r : RuleInstance) (ps : List Pattern) (g : Pattern)
    (used : RuleApplication checked r ps g) (ih : ∀ p ∈ ps, Means p) : Means g := by
  have instantiated := instantiateRule?_eq_some_iff_application.mpr used
  obtain ⟨name, args⟩ := r
  cases used with
  | intro rule lookup valid _ _ _ =>
    unfold CalculusLanguageDef.lookupRule? at lookup
    have mem : rule ∈ [beta,single,more] := List.mem_of_find?_eq_some lookup
    have found := List.find?_some lookup
    have eq : rule.id = name := of_decide_eq_true found
    have len : args.length = rule.metavariables.length := (argumentsValidAt_length valid).symm
    subst name
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · obtain ⟨b,a,t,rfl⟩ := triple_slots args len
      obtain ⟨hb, ha, ht, out, rfl, rfl⟩ := (root_iff b a t ps g).mp instantiated
      exact .step (.beta hb ha ht out)
    · obtain ⟨s,t,rfl⟩ := pair_slots args len
      obtain ⟨_,_,rfl,rfl⟩ := (one_iff s t ps g).mp instantiated
      have first := ih (step s t) (by simp)
      exact .path (.one (on_step first rfl))
    · obtain ⟨s,u,t,rfl⟩ := triple_slots args len
      obtain ⟨_,_,_,rfl,rfl⟩ := (next_iff s u t ps g).mp instantiated
      have first := ih (step s u) (by simp)
      have rest := ih (path u t) (by simp)
      exact .path (.more (on_step first rfl) (on_path rest rfl))

/-- Inversion does not assume the proof was generated by any particular
walk, or that the final result is irreducible. -/
theorem no_invention {s t : Pattern} {p : RawProof}
    (accept : checkRaw checked (path s t) p = true) : Walk s t := by
  obtain ⟨d⟩ := checkRaw_soundness accept
  have h := Derivation.sound_of_ruleApplications Means node_sound d
  exact on_path h rfl

theorem Contracts.valid {s t : Pattern} (e : Contracts s t) :
    argumentValidAt 0 s = true ∧ argumentValidAt 0 t = true := by
  cases e with
  | beta hb ha ht _ =>
    refine ⟨?_, ht⟩
    simp [argumentValidAt, redex, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList] at hb ha ⊢
    tauto

theorem Walk.valid {s t : Pattern} (w : Walk s t) :
    argumentValidAt 0 s = true ∧ argumentValidAt 0 t = true := by
  induction w with
  | one e => exact e.valid
  | more e _ ih => exact ⟨e.valid.1, ih.2⟩

open RuntimeInferenceLanguage (proofPayloadsValid
  proofPayloadListsValid fixed_instantiate)

private theorem redex_parts (d : RuntimeInferenceLanguage) {b a : Pattern}
    (ok : d.fixedConstructorsValid (redex b a) = true) :
    d.fixedConstructorsValid b = true ∧ d.fixedConstructorsValid a = true := by
  simp only [redex, RuntimeInferenceLanguage.fixedConstructorsValid, RuntimeInferenceLanguage.fixedConstructorListsValid, Bool.and_eq_true] at ok
  exact ⟨ok.2.1.2.1, ok.2.2.1⟩

theorem Contracts.fixed {s t : Pattern} (e : Contracts s t) (d : RuntimeInferenceLanguage)
    (ok : d.fixedConstructorsValid s = true) : d.fixedConstructorsValid t = true := by
  cases e with
  | beta _ _ _ eq =>
    obtain ⟨b,a⟩ := redex_parts d ok
    rw [← eq]
    exact fixed_instantiate d b a 0

theorem Walk.fixed {s t : Pattern} (w : Walk s t) (d : RuntimeInferenceLanguage)
    (ok : d.fixedConstructorsValid s = true) : d.fixedConstructorsValid t = true := by
  induction w with
  | one e => exact e.fixed d ok
  | more e _ ih => exact ih (e.fixed d ok)

theorem Contracts.proof {s t : Pattern} (e : Contracts s t) :
    ∃ p, checkRaw checked (step s t) p = true ∧
      ∀ d : RuntimeInferenceLanguage, d.fixedConstructorsValid s = true → d.proofPayloadsValid p = true := by
  cases e with
  | @beta b a t hb ha ht eq =>
    refine ⟨.node (rootNode b a t) [], ?_, ?_⟩
    · have root := (root_iff b a t [] (step (redex b a) t)).mpr ⟨hb,ha,ht,eq,rfl,rfl⟩
      simp [checkRaw, root, checkRawChildren]
    · intro d ok
      obtain ⟨fb,fa⟩ := redex_parts d ok
      have ft := Contracts.fixed (.beta hb ha ht eq) d ok
      simp [proofPayloadsValid, proofPayloadListsValid, rootNode, RuntimeInferenceLanguage.fixedConstructorListsValid,
        fb, fa, ft]

theorem Walk.proof {s t : Pattern} (w : Walk s t) :
    ∃ p, checkRaw checked (path s t) p = true ∧
      ∀ d : RuntimeInferenceLanguage, d.fixedConstructorsValid s = true → d.proofPayloadsValid p = true := by
  induction w with
  | @one s t e =>
    obtain ⟨p,hp,pv⟩ := e.proof
    refine ⟨.node (oneNode s t) [p], ?_, ?_⟩
    · have root := (one_iff s t [step s t] (path s t)).mpr ⟨e.valid.1,e.valid.2,rfl,rfl⟩
      simp [checkRaw, root, checkRawChildren, hp]
    · intro d ok
      simp [proofPayloadsValid, proofPayloadListsValid, oneNode, RuntimeInferenceLanguage.fixedConstructorListsValid,
        ok, e.fixed d ok, pv d ok]
  | @more s u t e tail ih =>
    obtain ⟨p,hp,pv⟩ := e.proof
    obtain ⟨q,hq,qv⟩ := ih
    refine ⟨.node (nextNode s u t) [p,q], ?_, ?_⟩
    · have root := (next_iff s u t [step s u, path u t] (path s t)).mpr
        ⟨e.valid.1,e.valid.2,tail.valid.2,rfl,rfl⟩
      simp [checkRaw, root, checkRawChildren, hp, hq]
    · intro d ok
      have mid := e.fixed d ok
      simp [proofPayloadsValid, proofPayloadListsValid, nextNode, RuntimeInferenceLanguage.fixedConstructorListsValid,
        ok, mid, tail.fixed d mid, pv d ok, qv d mid]

def runtime := RuntimeInferenceLanguage.ofDefinition definition

/-- Symbolic replay at the native presentation tag, not the interchange
tag. Raw article parsing and the admitted signature are both required. -/
def replay (language goal article : CettaTerm) : Option Bool := do
  let d ← InferencePresentationWire.decode language
  let g ← InferenceCettaWire.decodePattern goal
  let p ← InferenceCettaWire.decodeRawProof article
  return d.checkRaw g p

def packet (s t : Pattern) (p : RawProof) : Option Bool :=
  replay (InferencePresentationWire.encodeDefinition definition)
    (InferenceCettaWire.encodePattern (path s t)) (InferenceCettaWire.encodeRawProof p)

theorem packet_iff {s t : Pattern} {p : RawProof} :
    packet s t p = some true ↔ checkRaw checked (path s t) p = true ∧
      runtime.proofPayloadsValid p = true := by
  simp only [packet, replay, InferencePresentationWire.decode_encodeDefinition,
    InferenceCettaWire.decodePattern_encodePattern, InferenceCettaWire.decodeRawProof_encodeRawProof]
  change some (runtime.checkRaw (path s t) p) = some true ↔ _
  rw [Option.some.injEq]
  constructor
  · intro ok
    exact ⟨RuntimeInferenceLanguage.checkRaw_sound checked _ _ ok,
      RuntimeInferenceLanguage.checkRaw_closed runtime _ _ ok⟩
  · rintro ⟨ok, valid⟩
    exact RuntimeInferenceLanguage.checkRaw_complete checked _ _ ok valid

/-- Exact on the declared runtime vocabulary. The output's constructor
vocabulary need not be promised in advance. -/
theorem realizable_iff {s t : Pattern} (ok : runtime.fixedConstructorsValid s = true) :
    (∃ p, packet s t p = some true) ↔ Walk s t := by
  constructor
  · rintro ⟨p,h⟩
    exact no_invention (packet_iff.mp h).1
  · intro walk
    obtain ⟨p,valid,stable⟩ := walk.proof
    exact ⟨p, packet_iff.mpr ⟨valid, stable runtime ok⟩⟩

def lam (body : Pattern) : Pattern := .apply "Lam" [.lambda none body]
def freeY : Pattern := .apply "y" []
def source : Pattern := redex (lam (.bvar 1)) freeY

theorem avoids_capture : ∃ p, packet source (lam freeY) p = some true := by
  apply (realizable_iff (s := source) (by
    simp [runtime, source, redex, lam, freeY, RuntimeInferenceLanguage.fixedConstructorsValid,
      RuntimeInferenceLanguage.fixedConstructorListsValid]
    decide)).mpr
  apply Walk.one
  exact .beta (by rfl) (by rfl) (by rfl) (by
    simp [instantiateBVar, lam, instantiateBVarAt, liftBVars, freeY])

theorem root_determined {s t b a : Pattern} (e : Contracts s t) (h : s = redex b a) :
    t = instantiateBVar a b := by
  cases e with
  | beta _ _ _ out =>
    simp [redex] at h
    obtain ⟨rfl,rfl⟩ := h
    exact out.symm

private theorem lambda_stops {s t b : Pattern} (e : Contracts s t) (h : s = lam b) : False := by
  cases e
  simp [redex, lam] at h

theorem no_capture {t : Pattern} (w : Walk source t) : t = lam freeY := by
  have force {v} (h : Contracts source v) : v = lam freeY := by
    rw [root_determined (b := lam (.bvar 1)) (a := freeY) h rfl]
    simp [instantiateBVar, lam, instantiateBVarAt, liftBVars, freeY]
  cases w with
  | one e => exact force e
  | more e rest =>
    cases rest with
    | one second | more second _ => exact (lambda_stops second (force e)).elim

theorem forged_capture_impossible (p : RawProof) :
    packet source (lam (.bvar 0)) p ≠ some true := by
  intro accepted
  have wrong := no_capture (no_invention (packet_iff.mp accepted).1)
  simp [lam, freeY] at wrong

/-- A proof of one step can stop at an application on which the next
step is enabled. -/
theorem valid_prefix :
    Walk (redex (.bvar 0) source) source ∧ Contracts source (lam freeY) := by
  constructor
  · exact .one (.beta (by rfl) (by rfl) (by rfl) (by
      simp [instantiateBVar, instantiateBVarAt, source, redex, lam, freeY, liftBVars]))
  · exact .beta (by rfl) (by rfl) (by rfl) (by
      simp [instantiateBVar, instantiateBVarAt, lam, freeY, liftBVars])

end Mettapedia.Languages.MeTTa.Relay.RootBeta
