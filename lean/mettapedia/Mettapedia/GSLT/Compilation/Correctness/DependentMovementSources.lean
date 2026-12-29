module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReplay
public import Mettapedia.GSLT.Compilation.Correctness.ProfileMessages
public import Mettapedia.GSLT.Compilation.Correctness.ContextualLinks
public import Mettapedia.GSLT.Compilation.Correctness.ContextualFormation
public import Mettapedia.GSLT.Compilation.Correctness.ContextualParametric
public import Mettapedia.GSLT.Compilation.Correctness.ModuleTrees
public import Mettapedia.GSLT.Compilation.Correctness.DependentData
public import Mettapedia.GSLT.Compilation.Correctness.DependentRefusal

/-!
# Dependent movement judgments from authored files

The parser certificate and the position in the selected source
belong to the same theory as every application in the proof.
A packed chart which finished saturation gives the same positive
observations as the increasing sequence of parse searches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open ModuleGrammar (Reader Files)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def infer : Advice := fun e _ => synthesize e (allowance e)

open LbnfDecode (Decode)
open MovementTelescopes (Selection)

/-- A concrete constructor introduces its result category. References
in its arguments can only add the built-in token sorts. This is the
same vocabulary used by the ordinary language definition. Indexed
signatures and lexical replacements have their own scope pass. -/
def resultSorts (src : Selection) : List Mettapedia.OSLF.MeTTaIL.Syntax.TypeDecl :=
  if src.parts.any (fun
    | .objects (.types _) | .objects (.terms ..) | .judgments _ | .inferences _ => false
    | _ => true) then []
  else SortVocabulary.inferred (IndCompiler.Contextual.Ordinary.grammar src src.parts.length)

theorem resultSorts_present {src : Selection} {x : String}
    (added : x ∈ (resultSorts src).map (·.name)) :
    let l := IndCompiler.Contextual.Ordinary.grammar src src.parts.length
    (x ∈ l.terms.map (·.category) ∨ x ∈ SortVocabulary.references l.terms ∧ x ∈ tokenCategories)
      ∧ x ∉ l.typeNames := by
  unfold resultSorts at added
  split at added
  · contradiction
  · simpa only [SortVocabulary.inferred,SortVocabulary.names,SortVocabulary.introduced_iff,
      List.not_mem_nil,false_or] using added

def supplyResults (src : Selection) : Selection :=
  let more := resultSorts src
  if more.isEmpty then src else
    let parts := JudgmentTelescopes.locate 0 (.objects (.types more) :: src.parts)
    {parts := parts, sites := src.sites.map (MovementTelescopes.shift 1),
     target := src.target, distinct := by simp only [List.map_map]; exact src.distinct}

theorem supplyResults_origins (src : Selection) :
    (supplyResults src).sites.map MovementTelescopes.Site.origin =
      src.sites.map MovementTelescopes.Site.origin := by
  simp only [supplyResults]
  split
  · rfl
  · simp only [List.map_map]; rfl

/-- Bare collection syntax can admit several distinct instantiations
at the same position. Preserve all of them when reading both movement
and judgment clauses. Structural module actions resolve names first. -/
def resolveRaw (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String)
    (src : Selection) (advice : Advice) : Decode Selection := do
  if src.parts.any (fun | .objects (.inductives _) => true | _ => false) then
    DependentFormation.Inherited.check library root name
  if let some profile := ProfileMessages.expand src then return profile
  let src := supplyResults src
  let structural := src.parts.any fun
    | .objects (.presentation _) | .objects (.replacements _) | .objects (.exports _) => true
    | _ => false
  if !structural && !(collections src).isEmpty then
    let l := IndCompiler.Contextual.Ordinary.grammar src src.parts.length
    if l.terms.any (fun op => (CollectionViews.kind op).isSome) then
      return ← IndCompiler.Contextual.Formation.assembleSites src [] advice
  IndCompiler.Contextual.Links.ordinary library root name src advice

/-- Both root execution and contextual permissions refer to the same
elaboration of each file, before any choice of query or proof search. -/
def selectRaw (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String) :
    Decode Selection := do
  match writtenSites library root name with
  | .ok src => resolveRaw library root name src infer
  | .error first =>
    if let .ok selected := TheoryArguments.closed library root name then
      if let some formed ← IndCompiler.Contextual.Formation.annotated selected infer then
        return formed
    else if let .ok applied := TheoryArguments.select library root name then
      if let some formed ← IndCompiler.Contextual.Formation.annotated applied infer then
        return formed
      if let .ok src := applied.read MovementTelescopes.sectionAt then
        if let .ok linked := resolveRaw library root name src infer then return linked
    match IndCompiler.Contextual.Joined.select library root name with
    | .ok src => pure src
    | .error next =>
      match IndCompiler.Contextual.Links.select library root name infer with
      | .ok src => pure src
      | .error err => throw s!"{first} (joined reading: {next}) (application: {err})"

/-- A judgment naming the step or conversion relation reads that
relation. An inference can use it, but cannot independently add a
pair to it. Check the assembled signature, including inherited rows. -/
def ordinaryConclusions (s : Selection) : Bool :=
  let headers := JudgmentTelescopes.headers s.parts
  s.sites.all fun site =>
    match site.statement with
    | .movement _ => true
    | .inference r => headers.all fun h =>
      h.name != r.conclusion.head || h.observation == .ordinary

def admitConclusions (s : Selection) : Decode Selection :=
  if ordinaryConclusions s then .ok s
  else .error "a computed judgment is defined by its declared computation"

def resolveSelection (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String)
    (src : Selection) (advice : Advice) : Decode Selection :=
  resolveRaw library root name src advice >>= admitConclusions

def selectSites (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String) :
    Decode Selection :=
  selectRaw library root name >>= admitConclusions

theorem ordinary_conclusion {s : Selection} {library root name}
    (ok : selectSites library root name = .ok s) (site : MovementTelescopes.Site)
    (present : site ∈ s.sites)
    {r : JudgmentTelescopes.Rule} (rule : site.statement = .inference r)
    (h : JudgmentTelescopes.Header) (declared : h ∈ JudgmentTelescopes.headers s.parts)
    (same : h.name = r.conclusion.head) : h.observation = .ordinary := by
  have all : ordinaryConclusions s := by
    unfold selectSites at ok
    cases read : selectRaw library root name with
    | error err => simp [read,bind,Except.bind] at ok
    | ok picked =>
      cases test : ordinaryConclusions picked with
      | false => simp [read,admitConclusions,test,bind,Except.bind] at ok
      | true =>
        have same : picked = s := by simpa [read,admitConclusions,test,bind,Except.bind] using ok
        exact same ▸ test
  have hit := List.all_eq_true.mp all site present
  rw [rule] at hit
  simpa [same] using (List.all_eq_true.mp hit h declared)

#print axioms ordinary_conclusion

theorem selectSites_before {library root name s}
    (selected : MovementTelescopes.select library root name = .ok s) :
    selectSites library root name = resolveSelection library root name s infer := by
  simp [selectSites,selectRaw,resolveSelection,writtenSites,selected]
  rfl

def read (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String)
    (advice : Advice) : Decode Theory := do
  compile (← selectSites library root name) advice

/-- If the telescope reader selected the declarations, the only
remaining elaboration before compilation is ordinary resolution. -/
theorem read_before {library root name s} (advice : Advice)
    (selected : MovementTelescopes.select library root name = .ok s) :
    read library root name advice =
      (do compile (← resolveSelection library root name s infer) advice) := by
  rw [read,selectSites_before selected]

#print axioms resultSorts_present
#print axioms supplyResults_origins
#print axioms read_before

def refuted (T : Theory) := T.declarations.any (incompatible T.entry)

theorem refutation {T : Theory} (bad : refuted T) : ¬ T.Formed := by
  intro formed
  obtain ⟨q,member,mismatch⟩ := List.any_eq_true.mp bad
  have valid := T.declared.mpr formed q member
  cases q with
  | scope => contradiction
  | field Γ v t =>
    exact DependentFormation.mismatchAt_refutes mismatch Γ
      ((DependentFormation.answers_iff (P := program T.entry) _).mp valid)

theorem never_accepted {T : Theory} (bad : refuted T) (q : Query T) :
    ¬ ∃ h log, accept T q h log :=
  fun accepted => refutation bad ((accept_iff T q).mp accepted).1

variable (selection : Option String) (advice : Advice)

def load (docs : Files Atom) :=
  (read docs.library docs.main selection advice).toOption

def Provides (docs : Files Atom) (T : Theory) :=
  selectSites docs.library docs.main selection = .ok T.source ∧
  compile T.source advice = .ok T

theorem same_source {s T} (selected : compile s advice = .ok T) : T.source = s := by
  unfold compile at selected
  split at selected
  · contradiction
  repeat' first | contradiction | split at selected
  cases selected
  rfl

theorem load_iff (docs : Files Atom) (T : Theory) :
    load selection advice docs = some T ↔ Provides selection advice docs T := by
  unfold load read Provides
  cases h : selectSites docs.library docs.main selection with
  | error msg => simp [bind,Except.bind,Except.toOption]
  | ok s =>
    have ok : (compile s advice).toOption = some T ↔ compile s advice = .ok T := by
      cases compile s advice <;> simp [Except.toOption]
    change (compile s advice).toOption = some T ↔ _
    rw [ok]
    constructor
    · intro seen
      rw [same_source advice seen]
      exact ⟨rfl,seen⟩
    · rintro ⟨eq,seen⟩
      rw [Except.ok.inj eq]
      exact seen

variable (R : Reader) (input : Files String) (T : Theory) (q : Query T)

theorem source_iff :
    (∃ h p, (p,T) ∈ R.enumerate input (load selection advice) h) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T := by
  rw [R.enumerate_iff]
  exact exists_congr fun _ => and_congr_right (fun _ => load_iff ..)

theorem from_source :
    (∃ h p proof log, (p,T) ∈ R.enumerate input (load selection advice) h ∧ accept T q proof log) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T ∧
        T.Formed ∧ Valid T.entry q.requirements ∧ Derives T q := by
  simp only [exists_and_left,exists_and_right,accept_iff,source_iff]
  rw [← exists_and_right]
  exact exists_congr fun _ => and_assoc

theorem packed {rounds : Nat} {outputs}
    (done : R.packed input rounds (load selection advice) = some outputs) :
    (∃ p proof log, (p,T) ∈ outputs ∧ accept T q proof log) ↔
      ∃ docs, R.Parses input docs ∧ Provides selection advice docs T ∧
        T.Formed ∧ Valid T.entry q.requirements ∧ Derives T q := by
  rw [← from_source]
  simp only [exists_and_left,exists_and_right,R.packed_iff input rounds done,R.enumerate_iff]

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.from_source
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.packed
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.never_accepted
