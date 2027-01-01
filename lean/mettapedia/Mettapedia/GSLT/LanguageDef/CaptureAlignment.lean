module

public import Mettapedia.GSLT.LanguageDef.SortedStepCompleteness
public import Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepAgreement

/-!
# Alignment from the capture scope

The reference step and the compiled step read a rule alike when the rule is aligned (`ReferenceStep.ruleAligned`): its
right side reads by capture, each compound step source uses its metavariables exactly at their captures, the names only
its premises bind are used no deeper than they are bound, and its left side reads by capture. Each part follows from
the sorted reading of a rule (`MatchSorted`):

* **The binding sites capture at the scope** (`MatchSorted.capturedAtScope`). The left side and each query's arguments
  are typed at the root, and each step premise's target under as many binders as the premise steps at. The sites before
  a premise already fix that depth, since its source reads only names bound before it (`sitesAtScope_foldl`).
* **A pattern typed in the capture context uses each metavariable under exactly its scope**
  (`ScopedHasType.notDeeper_of_captured`, `ScopedHasType.keepsCaptures_of_captured`). Typed under the applier's binder
  convention, it uses one the left side captures under at least its capture, and any other exactly at its scope
  (`ScopedHasType.usedAtCapture`, `ScopedHasType.extraNotDeeper`).
* **Alignment** (`MatchSorted.premisesAligned`, `MatchSorted.ruleAligned`). A sorted rule without a binding declaration
  is aligned when its scoped steps declare no binders (`scopedBindersEmpty`) and the collections its premises quantify
  over are captured (`collectionsCaptured`). A scoped step under a declared binder is typed under that binder, so its
  compound source uses each metavariable under fewer binders than its capture: such a rule can be well-formed and not
  aligned.
-/



@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SortedRewriting

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.OSLF.MeTTaIL.Match (captureDepth captureDepthList)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (notDeeper notDeeperList keepsCaptures extraNotDeeper extraNotDeeperList)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences spineOccurrencesList SpineOccurrence)

/-- **Every metavariable the binding sites capture is captured at the length of its scope.** -/
def CapturedAtScope (scope : BinderScope) (sites : Pattern) : Prop :=
  ∀ name depth, captureDepth name 0 sites = some depth → depth = (scope name).length

section
variable {language : LanguageDef.Source} {scope : BinderScope} {typeContext : List (String × TypeExpr)} {sites : Pattern}

mutual
/-- **A pattern typed by the capture context uses no metavariable deeper than its capture**, when every capture is at
the length of the scope: each occurrence sits under exactly its scope. -/
theorem ScopedHasType.notDeeper_of_captured (captured : CapturedAtScope scope sites)
    {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : ScopedHasType language (captureContext scope typeContext) bound pattern type) :
    notDeeper sites bound.length pattern = true := by
  cases typed with
  | bvar _ => simp only [notDeeper]
  | fvar lookup =>
      obtain ⟨same, -⟩ := captureContext_eq_some lookup
      simp only [notDeeper]
      split
      · rename_i depth found
        simp [captured _ _ found, ← same]
      · rfl
  | constructor _ _ arguments =>
      simp only [notDeeper]
      exact ScopedArgumentsHaveTypes.notDeeper_of_captured captured arguments
  | lambda body =>
      simp only [notDeeper]
      simpa using ScopedHasType.notDeeper_of_captured captured body
  | multiLambda body =>
      simp only [notDeeper]
      simpa [Nat.add_comm] using ScopedHasType.notDeeper_of_captured captured body
  | subst body replacement =>
      simp only [notDeeper, Bool.and_eq_true]
      exact ⟨by simpa using ScopedHasType.notDeeper_of_captured captured body,
        ScopedHasType.notDeeper_of_captured captured replacement⟩
  | @collection _ _ _ rest _ elements restTyped =>
      simp only [notDeeper, Bool.and_eq_true]
      refine ⟨ScopedElementsHaveType.notDeeper_of_captured captured elements, ?_⟩
      cases rest with
      | none => rfl
      | some name =>
          obtain ⟨same, -⟩ := captureContext_eq_some restTyped
          simp only
          split
          · rename_i depth found
            simp [captured _ _ found, ← same]
          · rfl
  | @collectionConstructor _ _ _ _ _ rest _ _ _ elements restTyped =>
      simp only [notDeeper, Bool.and_eq_true]
      refine ⟨ScopedElementsHaveType.notDeeper_of_captured captured elements, ?_⟩
      cases rest with
      | none => rfl
      | some name =>
          obtain ⟨same, -⟩ := captureContext_eq_some restTyped
          simp only
          split
          · rename_i depth found
            simp [captured _ _ found, ← same]
          · rfl

theorem ScopedArgumentsHaveTypes.notDeeper_of_captured (captured : CapturedAtScope scope sites)
    {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
    (typed : ScopedArgumentsHaveTypes language (captureContext scope typeContext) bound arguments parameters) :
    notDeeperList sites bound.length arguments = true := by
  cases typed with
  | nil => simp only [notDeeperList]
  | cons _ _ argument rest =>
      simp only [notDeeperList, Bool.and_eq_true]
      exact ⟨ScopedHasType.notDeeper_of_captured captured argument,
        ScopedArgumentsHaveTypes.notDeeper_of_captured captured rest⟩

theorem ScopedElementsHaveType.notDeeper_of_captured (captured : CapturedAtScope scope sites)
    {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr}
    (typed : ScopedElementsHaveType language (captureContext scope typeContext) bound elements elementType) :
    notDeeperList sites bound.length elements = true := by
  cases typed with
  | nil => simp only [notDeeperList]
  | cons element rest =>
      simp only [notDeeperList, Bool.and_eq_true]
      exact ⟨ScopedHasType.notDeeper_of_captured captured element,
        ScopedElementsHaveType.notDeeper_of_captured captured rest⟩
end

mutual
/-- **A pattern typed by the capture context has each occurrence under exactly its scope**: every occurrence its
spine enumeration lists at the depth of the binders above it, counted from `bound`, has that depth as the length of its
metavariable's scope. -/
theorem ScopedHasType.spine_depth {capture : String → ℕ} {site : RulePatternSite}
    {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : ScopedHasType language (captureContext scope typeContext) bound pattern type) (path : List ℕ) :
    ∀ entry ∈ spineOccurrences capture site path bound.length pattern,
      entry.depth = (scope entry.occurrence.name).length := by
  cases typed with
  | bvar _ => simp [spineOccurrences]
  | fvar lookup =>
      obtain ⟨same, -⟩ := captureContext_eq_some lookup
      simp [spineOccurrences, ← same]
  | constructor _ _ arguments =>
      simpa only [spineOccurrences] using ScopedArgumentsHaveTypes.spine_depth arguments path 0
  | lambda body =>
      simpa only [spineOccurrences, List.length_cons] using ScopedHasType.spine_depth body (path ++ [0])
  | multiLambda body =>
      simpa only [spineOccurrences, List.length_append, List.length_replicate, Nat.add_comm] using
        ScopedHasType.spine_depth body (path ++ [0])
  | subst body replacement =>
      simp only [spineOccurrences, List.mem_append]
      rintro entry (inBody | inReplacement)
      · exact ScopedHasType.spine_depth body (path ++ [0]) entry (by simpa only [List.length_cons] using inBody)
      · exact ScopedHasType.spine_depth replacement (path ++ [1]) entry inReplacement
  | @collection _ _ _ rest _ elements restTyped =>
      simp only [spineOccurrences, List.mem_append]
      rintro entry (inElements | inRest)
      · exact ScopedElementsHaveType.spine_depth elements path 0 entry inElements
      · cases rest with
        | none => simp at inRest
        | some name =>
            obtain ⟨same, -⟩ := captureContext_eq_some restTyped
            simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
            subst inRest
            simp [← same]
  | @collectionConstructor _ _ _ _ _ rest _ _ _ elements restTyped =>
      simp only [spineOccurrences, List.mem_append]
      rintro entry (inElements | inRest)
      · exact ScopedElementsHaveType.spine_depth elements path 0 entry inElements
      · cases rest with
        | none => simp at inRest
        | some name =>
            obtain ⟨same, -⟩ := captureContext_eq_some restTyped
            simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
            subst inRest
            simp [← same]

theorem ScopedArgumentsHaveTypes.spine_depth {capture : String → ℕ} {site : RulePatternSite}
    {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
    (typed : ScopedArgumentsHaveTypes language (captureContext scope typeContext) bound arguments parameters)
    (path : List ℕ) (index : ℕ) :
    ∀ entry ∈ spineOccurrencesList capture site path bound.length index arguments,
      entry.depth = (scope entry.occurrence.name).length := by
  cases typed with
  | nil => simp [spineOccurrencesList]
  | cons _ _ argument rest =>
      simp only [spineOccurrencesList, List.mem_append]
      rintro entry (here | later)
      · exact ScopedHasType.spine_depth argument (path ++ [index]) entry here
      · exact ScopedArgumentsHaveTypes.spine_depth rest path (index + 1) entry later

theorem ScopedElementsHaveType.spine_depth {capture : String → ℕ} {site : RulePatternSite}
    {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr}
    (typed : ScopedElementsHaveType language (captureContext scope typeContext) bound elements elementType)
    (path : List ℕ) (index : ℕ) :
    ∀ entry ∈ spineOccurrencesList capture site path bound.length index elements,
      entry.depth = (scope entry.occurrence.name).length := by
  cases typed with
  | nil => simp [spineOccurrencesList]
  | cons element rest =>
      simp only [spineOccurrencesList, List.mem_append]
      rintro entry (here | later)
      · exact ScopedHasType.spine_depth element (path ++ [index]) entry here
      · exact ScopedElementsHaveType.spine_depth rest path (index + 1) entry later
end

/-- **A pattern typed by the capture context at no binder keeps every capture**, when every capture is at the length
of the scope. -/
theorem ScopedHasType.keepsCaptures_of_captured (captured : CapturedAtScope scope sites)
    {pattern : Pattern} {type : TypeExpr}
    (typed : ScopedHasType language (captureContext scope typeContext) [] pattern type) :
    keepsCaptures sites pattern = true := by
  simp only [keepsCaptures, List.all_eq_true]
  intro entry member
  have depth := ScopedHasType.spine_depth (capture := fun _ => 0) (site := .right) typed [] entry member
  cases found : captureDepth entry.occurrence.name 0 sites with
  | none => rfl
  | some capture => simp [captured _ _ found, depth]

end

/-! ## The binding sites of a sorted rule capture at the scope -/

section Sites

open Mettapedia.OSLF.MeTTaIL.ReferenceStep (premiseSites stepDepth inPlaceDepth captureSitesOf captureSites
  captureDepthList_some_mem premiseStepDepth? premiseAligned sourceAligned bodySites ruleAligned readsByCapture
  leftByCapture extraSites captureSites_eq captureDepth_isSome_of_mem_spineOccurrences)
open Mettapedia.GSLT.LanguageDef (CaptureScope.captureDepth_bodySites_parameter CaptureScope.captureDepth_bodySites_other)
open Mettapedia.GSLT.LanguageDef.CaptureScope (ScopedHasType.captureDepth_length StepPremiseTyping.captureDepth_target)
open Mettapedia.GSLT.LanguageDef.CaptureDeclaredAgreement (captureDepth_isSome_of_mem)

/-- **Each of some binding sites captures every metavariable at the length of its scope.** -/
def SitesAtScope (scope : BinderScope) (sites : List Pattern) : Prop :=
  ∀ site ∈ sites, ∀ name depth, captureDepth name 0 site = some depth → depth = (scope name).length

theorem capturedAtScope_of_sites {scope : BinderScope} {sites : List Pattern} (all : SitesAtScope scope sites) :
    CapturedAtScope scope (.apply "" sites) := by
  intro name depth found
  simp only [captureDepth] at found
  obtain ⟨site, member, here⟩ := captureDepthList_some_mem found
  exact all site member name depth here

private theorem captureDepthList_append_of_isSome {name : String} {depth : ℕ} (second : List Pattern) :
    ∀ {first : List Pattern}, (captureDepthList name depth first).isSome →
      captureDepthList name depth (first ++ second) = captureDepthList name depth first
  | [], found => by simp [captureDepthList] at found
  | pattern :: patterns, found => by
      simp only [List.cons_append, captureDepthList] at found ⊢
      cases here : captureDepth name depth pattern with
      | some _ => rfl
      | none =>
          simp only [here] at found ⊢
          exact captureDepthList_append_of_isSome second found

private theorem captureDepthList_append_isSome {name : String} {depth : ℕ} (first : List Pattern) {second : List Pattern}
    (found : (captureDepthList name depth second).isSome) : (captureDepthList name depth (first ++ second)).isSome := by
  induction first with
  | nil => simpa using found
  | cons pattern patterns ih =>
      simp only [List.cons_append, captureDepthList]
      cases captureDepth name depth pattern with
      | some _ => rfl
      | none => exact ih

private theorem captureDepthList_isSome_of_mem {name : String} {depth : ℕ} {site : Pattern} :
    ∀ {sites : List Pattern}, site ∈ sites → (captureDepth name depth site).isSome →
      (captureDepthList name depth sites).isSome
  | [], member, _ => by cases member
  | pattern :: patterns, member, found => by
      simp only [captureDepthList]
      cases here : captureDepth name depth pattern with
      | some _ => rfl
      | none =>
          rcases List.mem_cons.mp member with same | later
          · subst same; rw [here] at found; cases found
          · exact captureDepthList_isSome_of_mem later found

/-- The step depth of a premise read at sites that capture its source's metavariable as some larger sites do. -/
theorem stepDepth_agree {small large : Pattern} {premise : Premise} {names : List String}
    (reads : ∀ source ∈ stepSource? premise, source.freeFvarNames.all (· ∈ names) = true)
    (agree : ∀ name ∈ names, captureDepth name 0 large = captureDepth name 0 small) :
    stepDepth small premise = stepDepth large premise := by
  have inPlace : ∀ source ∈ stepSource? premise, inPlaceDepth small source = inPlaceDepth large source := by
    intro source member
    cases source with
    | fvar name =>
        have inNames := reads _ member
        simp only [Pattern.freeFvarNames, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at inNames
        simp only [inPlaceDepth, agree name inNames]
    | _ => rfl
  cases premise with
  | congruence source target => simpa [stepDepth] using inPlace source rfl
  | scopedStep step => simp [stepDepth, inPlace step.source rfl]
  | _ => rfl

private theorem foldl_sites_extends :
    ∀ (premises : List Premise) (sites : List Pattern), ∃ more,
      premises.foldl (fun sites premise => sites ++ premiseSites sites premise) sites = sites ++ more
  | [], sites => ⟨[], by simp⟩
  | premise :: premises, sites => by
      obtain ⟨more, grown⟩ := foldl_sites_extends premises (sites ++ premiseSites sites premise)
      exact ⟨premiseSites sites premise ++ more, by simp only [List.foldl_cons, grown, List.append_assoc]⟩

private theorem forall₂_exists_of_mem {α β : Type} {relation : α → β → Prop} :
    ∀ {first : List α} {second : List β}, List.Forall₂ relation first second → ∀ a ∈ first, ∃ b, relation a b
  | _, _, .nil, _, member => by cases member
  | _, _, .cons here later, a, member => by
      rcases List.mem_cons.mp member with same | inLater
      · exact ⟨_, same ▸ here⟩
      · exact forall₂_exists_of_mem later a inLater

/-- **The binding sites a sorted rule's premises add capture at the scope**: walking the premises in order, each step
premise's target is typed under as many binders as it steps at, which the sites before it already fix, since its source
reads only names bound before it; each query's arguments are typed at the root. -/
theorem sitesAtScope_foldl {language : LanguageDef.Source} {signatures : List LogicRelationDecl} {scope : BinderScope}
    {typeContext : List (String × TypeExpr)} {full : Pattern} :
    ∀ (premises : List Premise) (sites : List Pattern) (names rests : List String),
      full = .apply "" (premises.foldl (fun sites premise => sites ++ premiseSites sites premise) sites) →
      (∀ premise ∈ premises, ∃ binders, PremiseTyping language signatures scope typeContext binders premise ∧
          ∀ depth ∈ premiseStepDepth? full premise, binders.length = depth) →
      flowsFrom names rests premises = true →
      (∀ name ∈ names, (captureDepthList name 0 sites).isSome) →
      SitesAtScope scope sites →
      SitesAtScope scope (premises.foldl (fun sites premise => sites ++ premiseSites sites premise) sites)
  | [], sites, _, _, _, _, _, _, atScope => by simpa using atScope
  | premise :: premises, sites, names, rests, fullIs, typed, flows, captured, atScope => by
      simp only [flowsFrom, Bool.and_eq_true] at flows
      obtain ⟨binders, premiseTyped, atDepth⟩ := typed premise List.mem_cons_self
      have agree : ∀ name ∈ names, captureDepth name 0 full = captureDepth name 0 (.apply "" sites) := by
        intro name member
        obtain ⟨more, grown⟩ := foldl_sites_extends (premise :: premises) sites
        rw [fullIs, grown]
        simp only [captureDepth]
        exact captureDepthList_append_of_isSome more (captured name member)
      have reads : ∀ source ∈ stepSource? premise, source.freeFvarNames.all (· ∈ names) = true := by
        intro source member
        have readsFrom' := flows.1
        cases premise with
        | congruence s t =>
            simp only [stepSource?, Option.mem_def, Option.some.injEq] at member
            subst member
            simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true] at readsFrom'
            exact readsFrom'.1
        | scopedStep step =>
            simp only [stepSource?, Option.mem_def, Option.some.injEq] at member
            subst member
            simp only [readsFrom, stepSource?, Option.all_some, Bool.and_eq_true] at readsFrom'
            exact readsFrom'.1
        | _ => simp [stepSource?] at member
      have depthSame : stepDepth (.apply "" sites) premise = stepDepth full premise :=
        stepDepth_agree reads agree
      have newAtScope : SitesAtScope scope (sites ++ premiseSites sites premise) := by
        intro site member name depth found
        rcases List.mem_append.mp member with old | new
        · exact atScope site old name depth found
        · cases premiseTyped with
          | congruence stepTyped =>
              simp only [premiseSites, List.mem_singleton] at new
              subst new
              have length := atDepth _ rfl
              rw [← depthSame] at length
              rw [← length] at found
              exact (StepPremiseTyping.captureDepth_target stepTyped found).symm
          | scopedStep stepTyped =>
              simp only [premiseSites, List.mem_singleton] at new
              subst new
              have length := atDepth _ rfl
              rw [← depthSame] at length
              rw [← length] at found
              exact (StepPremiseTyping.captureDepth_target stepTyped found).symm
          | relationQuery _ arguments =>
              simp only [premiseSites] at new
              obtain ⟨_, argumentTyped⟩ := forall₂_exists_of_mem arguments site new
              exact (ScopedHasType.captureDepth_length argumentTyped (by simpa only [List.length_nil] using found)).symm
          | freshness => simp [premiseSites] at new
          | forAll _ _ _ => simp [premiseSites] at new
      refine sitesAtScope_foldl premises (sites ++ premiseSites sites premise)
        (names ++ LanguageDef.Source.premiseProducedFvarNames [] premise) (rests ++ premiseRests premise)
        (by rw [fullIs]; rfl) (fun other member => typed other (List.mem_cons_of_mem _ member)) flows.2 ?_ newAtScope
      intro name member
      rcases List.mem_append.mp member with old | produced
      · rw [captureDepthList_append_of_isSome _ (captured name old)]
        exact captured name old
      · apply captureDepthList_append_isSome
        cases premise with
        | congruence source target =>
            simp only [LanguageDef.Source.premiseProducedFvarNames, LanguageDef.Source.patternFvarNames, List.mem_filter] at produced
            refine captureDepthList_isSome_of_mem (site := .multiLambda (stepDepth (.apply "" sites)
              (.congruence source target)) [] target) (by simp [premiseSites]) ?_
            simpa only [captureDepth] using captureDepth_isSome_of_mem produced.1 _
        | scopedStep step =>
            simp only [LanguageDef.Source.premiseProducedFvarNames, LanguageDef.Source.patternFvarNames, List.mem_filter] at produced
            refine captureDepthList_isSome_of_mem (site := .multiLambda (stepDepth (.apply "" sites)
              (.scopedStep step)) [] step.target) (by simp [premiseSites]) ?_
            simpa only [captureDepth] using captureDepth_isSome_of_mem produced.1 _
        | relationQuery relation arguments =>
            simp only [LanguageDef.Source.premiseProducedFvarNames, List.mem_flatMap, LanguageDef.Source.patternFvarNames,
              List.mem_filter] at produced
            obtain ⟨argument, inArguments, named, -⟩ := produced
            exact captureDepthList_isSome_of_mem (by simpa [premiseSites] using inArguments)
              (captureDepth_isSome_of_mem named _)
        | freshness _ => simp [LanguageDef.Source.premiseProducedFvarNames] at produced
        | forAll _ _ _ => simp [LanguageDef.Source.premiseProducedFvarNames] at produced

/-- **The binding sites of a sorted rule capture every metavariable at the length of its scope.** -/
theorem MatchSorted.capturedAtScope {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {rule : RewriteRule} {scope : BinderScope}
    {type : TypeExpr} (sorted : MatchSorted signatures language free contexts rule scope type) :
    CapturedAtScope scope (captureSites rule) := by
  apply capturedAtScope_of_sites
  refine sitesAtScope_foldl rule.premises [rule.left] rule.left.freeFvarNames (restNames rule.left) rfl
    (fun premise inside => (sorted.premisesTyped premise inside).imp fun _ typed => ⟨typed.1, typed.2.2⟩)
    sorted.flows ?_ ?_
  · intro name member
    simp only [captureDepthList]
    cases found : captureDepth name 0 rule.left with
    | some _ => rfl
    | none =>
        have isSome := captureDepth_isSome_of_mem member 0
        rw [found] at isSome
        cases isSome
  · intro site member name depth found
    simp only [List.mem_singleton] at member
    subst member
    exact (ScopedHasType.captureDepth_length sorted.typed.left (by simpa only [List.length_nil] using found)).symm

/-- **A quantified body's sites capture at the scope** when the sites do and the collection is captured: the
parameter, whose scope a premise typing makes its collection's, is captured where the collection is. -/
theorem capturedAtScope_bodySites {scope : BinderScope} {sites : Pattern} (captured : CapturedAtScope scope sites)
    {collection parameter : String} (sameScope : scope parameter = scope collection)
    (collectionCaptured : (captureDepth collection 0 sites).isSome = true) :
    CapturedAtScope scope (bodySites sites collection parameter) := by
  obtain ⟨depth, collectionAt⟩ := Option.isSome_iff_exists.mp collectionCaptured
  intro name found atSites
  by_cases same : name = parameter
  · subst same
    rw [CaptureScope.captureDepth_bodySites_parameter, collectionAt] at atSites
    cases atSites
    simp [captured _ _ collectionAt, sameScope]
  · rw [CaptureScope.captureDepth_bodySites_other _ _ _ same] at atSites
    exact captured _ _ atSites

/-- **The scoped step premises of a premise declare no binders**, inside quantified bodies too. -/
def scopedBindersEmpty : Premise → Bool
  | .scopedStep step => step.binders.isEmpty
  | .forAll _ _ body => scopedBindersEmpty body
  | _ => true

/-- **The collections a premise quantifies over are captured** at the binding sites of their bodies. -/
def collectionsCaptured (sites : Pattern) : Premise → Bool
  | .forAll collection parameter body =>
      (captureDepth collection 0 sites).isSome && collectionsCaptured (bodySites sites collection parameter) body
  | _ => true

/-- **A premise typed at the depth it steps at is aligned**, at binding sites that capture at the scope, when its
scoped steps declare no binders and the collections it quantifies over are captured: a compound step source is typed
at the root, so each of its metavariables sits exactly at the length of its scope, its capture depth. -/
theorem premiseAligned_of_typed {language : LanguageDef.Source} {signatures : List LogicRelationDecl}
    {scope : BinderScope} :
    ∀ {sites : Pattern} {typeContext : List (String × TypeExpr)} {binders : List TypeExpr} {premise : Premise},
      CapturedAtScope scope sites →
      PremiseTyping language signatures scope typeContext binders premise →
      (∀ depth ∈ premiseStepDepth? sites premise, binders.length = depth) →
      scopedBindersEmpty premise = true → collectionsCaptured sites premise = true →
      premiseAligned sites premise = true
  | sites, _, binders, .congruence source _, captured, .congruence stepTyped, atDepth, _, _ => by
      cases source with
      | fvar _ => rfl
      | _ =>
          have empty : binders = [] := List.eq_nil_of_length_eq_zero (atDepth _ rfl)
          subst empty
          simp only [premiseAligned, sourceAligned, Bool.and_eq_true]
          exact ⟨stepTyped.sourceTyped.notDeeper_of_captured captured,
            stepTyped.sourceTyped.keepsCaptures_of_captured captured⟩
  | sites, _, binders, .scopedStep step, captured, .scopedStep stepTyped, atDepth, unscoped, _ => by
      simp only [scopedBindersEmpty] at unscoped
      have noBinders : step.binders = [] := List.isEmpty_iff.mp unscoped
      simp only [premiseAligned, unscoped, Bool.true_and]
      cases source : step.source with
      | fvar _ => rfl
      | _ =>
          have length := atDepth _ rfl
          simp only [stepDepth, noBinders, List.length_nil, source, inPlaceDepth, Nat.max_self] at length
          have empty : binders = [] := List.eq_nil_of_length_eq_zero length
          subst empty
          have typed := stepTyped.sourceTyped
          rw [source] at typed
          simp only [sourceAligned, Bool.and_eq_true]
          exact ⟨typed.notDeeper_of_captured captured, typed.keepsCaptures_of_captured captured⟩
  | _, _, _, .relationQuery _ _, _, _, _, _, _ => rfl
  | _, _, _, .freshness _, _, _, _, _, _ => rfl
  | sites, _, binders, .forAll collection parameter body, captured, .forAll _ sameScope bodyTyped, atDepth,
      unscoped, collections => by
      simp only [collectionsCaptured, Bool.and_eq_true] at collections
      simp only [premiseAligned]
      exact premiseAligned_of_typed (capturedAtScope_bodySites captured sameScope collections.1) bodyTyped atDepth
        unscoped collections.2

/-- **The premises of a sorted rule are aligned**, when its scoped steps declare no binders and the collections its
premises quantify over are captured: alignment follows from the typing at the step depth. -/
theorem MatchSorted.premisesAligned {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {rule : RewriteRule} {scope : BinderScope}
    {type : TypeExpr} (sorted : MatchSorted signatures language free contexts rule scope type)
    (unscoped : rule.premises.all scopedBindersEmpty = true)
    (collections : rule.premises.all (collectionsCaptured (captureSites rule)) = true) :
    ∀ premise ∈ rule.premises, premiseAligned (captureSites rule) premise = true := by
  intro premise inside
  obtain ⟨binders, typed, -, atDepth⟩ := sorted.premisesTyped premise inside
  exact premiseAligned_of_typed sorted.capturedAtScope typed atDepth (List.all_eq_true.mp unscoped premise inside)
    (List.all_eq_true.mp collections premise inside)

/-! ## The sides of a sorted rule read by their captures -/

/-- **How a right occurrence uses its metavariable**: one the left side captures is captured at the length of its
scope and used under at least as many binders; any other is used exactly at its scope. -/
def UsedAtCapture (lhs : Pattern) (scope : BinderScope) (name : String) (depth : ℕ) : Prop :=
  match captureDepth name 0 lhs with
  | some captured => captured = (scope name).length ∧ captured ≤ depth
  | none => depth = (scope name).length

theorem usedAtCapture_of_lookup {lhs : Pattern} {scope : BinderScope} {typeContext : List (String × TypeExpr)}
    {bound : List TypeExpr} {name : String} {type : TypeExpr}
    (lookup : ruleUseContext lhs scope typeContext bound name = some type) :
    UsedAtCapture lhs scope name bound.length := by
  obtain ⟨use, -⟩ := ruleUseContext_eq_some lookup
  unfold UsedAtCapture
  unfold scopedUse at use
  cases captured : captureDepth name 0 lhs with
  | some depth =>
      rw [captured] at use
      simp only [Bool.and_eq_true, beq_iff_eq, List.isSuffixOf_iff_suffix] at use
      exact ⟨use.1.symm, use.1 ▸ use.2.length_le⟩
  | none =>
      rw [captured] at use
      simp only [beq_iff_eq] at use
      rw [use]

section Right
variable {language : LanguageDef.Source} {lhs : Pattern} {scope : BinderScope} {typeContext : List (String × TypeExpr)}

mutual
/-- **Every occurrence of a pattern typed under the applier's binder convention uses its metavariable at its
capture.** -/
theorem ScopedHasType.usedAtCapture {capture : String → ℕ} {site : RulePatternSite}
    {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : ScopedHasType language (ruleUseContext lhs scope typeContext) bound pattern type) (path : List ℕ) :
    ∀ entry ∈ spineOccurrences capture site path bound.length pattern,
      UsedAtCapture lhs scope entry.occurrence.name entry.depth := by
  cases typed with
  | bvar _ => simp [spineOccurrences]
  | fvar lookup =>
      simp only [spineOccurrences, List.mem_singleton, forall_eq]
      exact usedAtCapture_of_lookup lookup
  | constructor _ _ arguments =>
      simpa only [spineOccurrences] using ScopedArgumentsHaveTypes.usedAtCapture arguments path 0
  | lambda body =>
      simpa only [spineOccurrences, List.length_cons] using ScopedHasType.usedAtCapture body (path ++ [0])
  | multiLambda body =>
      simpa only [spineOccurrences, List.length_append, List.length_replicate, Nat.add_comm] using
        ScopedHasType.usedAtCapture body (path ++ [0])
  | subst body replacement =>
      simp only [spineOccurrences, List.mem_append]
      rintro entry (inBody | inReplacement)
      · exact ScopedHasType.usedAtCapture body (path ++ [0]) entry (by simpa only [List.length_cons] using inBody)
      · exact ScopedHasType.usedAtCapture replacement (path ++ [1]) entry inReplacement
  | @collection _ _ _ rest _ elements restTyped =>
      simp only [spineOccurrences, List.mem_append]
      rintro entry (inElements | inRest)
      · exact ScopedElementsHaveType.usedAtCapture elements path 0 entry inElements
      · cases rest with
        | none => simp at inRest
        | some name =>
            simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
            subst inRest
            exact usedAtCapture_of_lookup restTyped
  | @collectionConstructor _ _ _ _ _ rest _ _ _ elements restTyped =>
      simp only [spineOccurrences, List.mem_append]
      rintro entry (inElements | inRest)
      · exact ScopedElementsHaveType.usedAtCapture elements path 0 entry inElements
      · cases rest with
        | none => simp at inRest
        | some name =>
            simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at inRest
            subst inRest
            exact usedAtCapture_of_lookup restTyped

theorem ScopedArgumentsHaveTypes.usedAtCapture {capture : String → ℕ} {site : RulePatternSite}
    {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
    (typed : ScopedArgumentsHaveTypes language (ruleUseContext lhs scope typeContext) bound arguments parameters)
    (path : List ℕ) (index : ℕ) :
    ∀ entry ∈ spineOccurrencesList capture site path bound.length index arguments,
      UsedAtCapture lhs scope entry.occurrence.name entry.depth := by
  cases typed with
  | nil => simp [spineOccurrencesList]
  | cons _ _ argument rest =>
      simp only [spineOccurrencesList, List.mem_append]
      rintro entry (here | later)
      · exact ScopedHasType.usedAtCapture argument (path ++ [index]) entry here
      · exact ScopedArgumentsHaveTypes.usedAtCapture rest path (index + 1) entry later

theorem ScopedElementsHaveType.usedAtCapture {capture : String → ℕ} {site : RulePatternSite}
    {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr}
    (typed : ScopedElementsHaveType language (ruleUseContext lhs scope typeContext) bound elements elementType)
    (path : List ℕ) (index : ℕ) :
    ∀ entry ∈ spineOccurrencesList capture site path bound.length index elements,
      UsedAtCapture lhs scope entry.occurrence.name entry.depth := by
  cases typed with
  | nil => simp [spineOccurrencesList]
  | cons element rest =>
      simp only [spineOccurrencesList, List.mem_append]
      rintro entry (here | later)
      · exact ScopedHasType.usedAtCapture element (path ++ [index]) entry here
      · exact ScopedElementsHaveType.usedAtCapture rest path (index + 1) entry later
end

/-- The capture an occurrence's metavariable has at the sites of a rule whose added sites capture at the scope. -/
theorem captured_le_of_usedAtCapture {extra : List Pattern} (atScope : CapturedAtScope scope (.apply "" (lhs :: extra)))
    {name : String} {depth : ℕ} (used : UsedAtCapture lhs scope name depth) :
    (captureDepth name 0 (.apply "" (lhs :: extra))).all (fun captured => decide (captured ≤ depth)) = true := by
  unfold UsedAtCapture at used
  cases found : captureDepth name 0 (.apply "" (lhs :: extra)) with
  | none => rfl
  | some captured =>
      have atLength := atScope _ _ found
      simp only [Option.all_some, decide_eq_true_eq]
      cases onLeft : captureDepth name 0 lhs with
      | some _ =>
          rw [onLeft] at used
          omega
      | none =>
          rw [onLeft] at used
          omega

mutual
/-- **A pattern typed under the applier's binder convention uses the names only the added sites bind no deeper than
they bind them.** -/
theorem ScopedHasType.extraNotDeeper {extra : List Pattern}
    (atScope : ∀ name captured, captureDepth name 0 lhs = none → captureDepthList name 0 extra = some captured →
      captured = (scope name).length)
    {bound : List TypeExpr} {pattern : Pattern} {type : TypeExpr}
    (typed : ScopedHasType language (ruleUseContext lhs scope typeContext) bound pattern type) :
    extraNotDeeper lhs extra bound.length pattern = true := by
  cases typed with
  | bvar _ => simp only [extraNotDeeper]
  | fvar lookup =>
      have used := usedAtCapture_of_lookup lookup
      unfold UsedAtCapture at used
      simp only [extraNotDeeper]
      split
      · rfl
      · rename_i onLeft
        rw [onLeft] at used
        split
        · rename_i captured found
          simp [atScope _ _ onLeft found, used]
        · rfl
  | constructor _ _ arguments =>
      simp only [extraNotDeeper]
      exact ScopedArgumentsHaveTypes.extraNotDeeper atScope arguments
  | lambda body =>
      simp only [extraNotDeeper]
      simpa using ScopedHasType.extraNotDeeper atScope body
  | multiLambda body =>
      simp only [extraNotDeeper]
      simpa [Nat.add_comm] using ScopedHasType.extraNotDeeper atScope body
  | subst body replacement =>
      simp only [extraNotDeeper, Bool.and_eq_true]
      exact ⟨by simpa using ScopedHasType.extraNotDeeper atScope body, ScopedHasType.extraNotDeeper atScope replacement⟩
  | @collection _ _ _ rest _ elements restTyped =>
      simp only [extraNotDeeper, Bool.and_eq_true]
      refine ⟨ScopedElementsHaveType.extraNotDeeper atScope elements, ?_⟩
      cases rest with
      | none => rfl
      | some name =>
          have used := usedAtCapture_of_lookup restTyped
          unfold UsedAtCapture at used
          simp only
          split
          · rfl
          · rename_i onLeft
            rw [onLeft] at used
            split
            · rename_i captured found
              simp [atScope _ _ onLeft found, used]
            · rfl
  | @collectionConstructor _ _ _ _ _ rest _ _ _ elements restTyped =>
      simp only [extraNotDeeper, Bool.and_eq_true]
      refine ⟨ScopedElementsHaveType.extraNotDeeper atScope elements, ?_⟩
      cases rest with
      | none => rfl
      | some name =>
          have used := usedAtCapture_of_lookup restTyped
          unfold UsedAtCapture at used
          simp only
          split
          · rfl
          · rename_i onLeft
            rw [onLeft] at used
            split
            · rename_i captured found
              simp [atScope _ _ onLeft found, used]
            · rfl

theorem ScopedArgumentsHaveTypes.extraNotDeeper {extra : List Pattern}
    (atScope : ∀ name captured, captureDepth name 0 lhs = none → captureDepthList name 0 extra = some captured →
      captured = (scope name).length)
    {bound : List TypeExpr} {arguments : List Pattern} {parameters : List TermParam}
    (typed : ScopedArgumentsHaveTypes language (ruleUseContext lhs scope typeContext) bound arguments parameters) :
    extraNotDeeperList lhs extra bound.length arguments = true := by
  cases typed with
  | nil => simp only [extraNotDeeperList]
  | cons _ _ argument rest =>
      simp only [extraNotDeeperList, Bool.and_eq_true]
      exact ⟨ScopedHasType.extraNotDeeper atScope argument, ScopedArgumentsHaveTypes.extraNotDeeper atScope rest⟩

theorem ScopedElementsHaveType.extraNotDeeper {extra : List Pattern}
    (atScope : ∀ name captured, captureDepth name 0 lhs = none → captureDepthList name 0 extra = some captured →
      captured = (scope name).length)
    {bound : List TypeExpr} {elements : List Pattern} {elementType : TypeExpr}
    (typed : ScopedElementsHaveType language (ruleUseContext lhs scope typeContext) bound elements elementType) :
    extraNotDeeperList lhs extra bound.length elements = true := by
  cases typed with
  | nil => simp only [extraNotDeeperList]
  | cons element rest =>
      simp only [extraNotDeeperList, Bool.and_eq_true]
      exact ⟨ScopedHasType.extraNotDeeper atScope element, ScopedElementsHaveType.extraNotDeeper atScope rest⟩
end

end Right

/-- **A sorted rule without a binding declaration is aligned**, when its scoped steps declare no binders and the
collections its premises quantify over are captured: it reads its right side by capture, its premises are aligned,
the names only its premises bind are used no deeper than they are bound, and its left side reads by capture. Each
follows from the typing: every occurrence sits at its capture, or, on the right side, under at least its capture. -/
theorem MatchSorted.ruleAligned {signatures : List LogicRelationDecl} {language : LanguageDef.Source}
    {free : FreeTypeContext} {contexts : Set (List TypeExpr)} {rule : RewriteRule} {scope : BinderScope}
    {type : TypeExpr} (sorted : MatchSorted signatures language free contexts rule scope type)
    (undeclared : rule.bindings = none)
    (unscoped : rule.premises.all scopedBindersEmpty = true)
    (collections : rule.premises.all (collectionsCaptured (captureSites rule)) = true) :
    ruleAligned rule = true := by
  have sites := captureSites_eq rule
  have atScope := sorted.capturedAtScope
  rw [sites] at atScope
  simp only [Mettapedia.OSLF.MeTTaIL.ReferenceStep.ruleAligned, Bool.and_eq_true]
  refine ⟨⟨⟨?_, List.all_eq_true.mpr (sorted.premisesAligned unscoped collections)⟩, ?_⟩, ?_⟩
  · simp only [readsByCapture, undeclared, keepsCaptures, List.all_eq_true]
    intro entry member
    rw [sites]
    exact captured_le_of_usedAtCapture atScope
      (ScopedHasType.usedAtCapture sorted.typed.right [] entry (by simpa only [List.length_nil] using member))
  · have extra : ∀ name captured, captureDepth name 0 rule.left = none →
        captureDepthList name 0 (extraSites rule) = some captured → captured = (scope name).length := by
      intro name captured onLeft found
      exact atScope name captured (by simp [captureDepth, captureDepthList, onLeft, found])
    simpa only [List.length_nil] using ScopedHasType.extraNotDeeper extra sorted.typed.right
  · simp only [leftByCapture, undeclared, Bool.and_true, List.all_eq_true, beq_iff_eq]
    intro entry member
    have depth := ScopedHasType.spine_depth sorted.typed.left [] entry (by simpa only [List.length_nil] using member)
    have isSome := captureDepth_isSome_of_mem_spineOccurrences _ _ [] 0 rule.left entry member
    rw [CaptureScope.RuleTyping.captureDepth_left_eq sorted.typed isSome, depth]

end Sites

end Mettapedia.GSLT.LanguageDef.SortedRewriting

#print axioms Mettapedia.GSLT.LanguageDef.SortedRewriting.ScopedHasType.notDeeper_of_captured
#print axioms Mettapedia.GSLT.LanguageDef.SortedRewriting.ScopedHasType.keepsCaptures_of_captured
#print axioms Mettapedia.GSLT.LanguageDef.SortedRewriting.MatchSorted.capturedAtScope
#print axioms Mettapedia.GSLT.LanguageDef.SortedRewriting.capturedAtScope_bodySites
#print axioms Mettapedia.GSLT.LanguageDef.SortedRewriting.MatchSorted.premisesAligned
#print axioms Mettapedia.GSLT.LanguageDef.SortedRewriting.MatchSorted.ruleAligned
