module

public import Mettapedia.GSLT.Core.InteractionEvent
public import Mathlib.Combinatorics.Quiver.Path

/-!
# Composition of proof-relevant interaction events

An interaction presentation gives the authenticated one-step occurrences of a
GSLT.  This module derives paths, normalization, and continuation composition
without enlarging that one-step relation.

The central construction is normalizing bind: follow authenticated events to
a semantic normal form, then enter an authored continuation.  Ordinary
execution is bind with the identity continuation.  One-step inspection is the
already existing enabled-event family.  Thus execution and inspection need no
second source of semantic steps.
-/

@[expose] public section

namespace Mettapedia.GSLT.RewritePath

variable {source middle target : GSLT}

/-- Concatenate the retained steps of two rewrite paths. -/
def append {first cut last : source.Term} :
    source.RewritePath first cut → source.RewritePath cut last →
      source.RewritePath first last
  | .nil _, suffix => suffix
  | .cons step rest, suffix => .cons step (append rest suffix)

@[simp] theorem nil_append {first last : source.Term}
    (path : source.RewritePath first last) : append (.nil first) path = path := rfl

@[simp] theorem append_nil {first last : source.Term}
    (path : source.RewritePath first last) : append path (.nil last) = path := by
  induction path with
  | nil => rfl
  | cons step rest ih => simp only [append, ih]

@[simp] theorem append_assoc {first second third fourth : source.Term}
    (one : source.RewritePath first second) (two : source.RewritePath second third)
    (three : source.RewritePath third fourth) :
    append (append one two) three = append one (append two three) := by
  induction one with
  | nil => rfl
  | cons step rest ih => simp only [append, ih]

/-- Map the actual steps of a path through a supplied one-step simulation. -/
def map (states : source.Term → target.Term)
    (steps : ∀ {first last}, source.Step first last →
      target.Step (states first) (states last)) :
    {first last : source.Term} → source.RewritePath first last →
      target.RewritePath (states first) (states last)
  | _, _, .nil first => .nil (states first)
  | _, _, .cons step rest => .cons (steps step) (map states steps rest)

@[simp] theorem map_length (states : source.Term → target.Term)
    (steps : ∀ {first last}, source.Step first last →
      target.Step (states first) (states last))
    {first last : source.Term} (path : source.RewritePath first last) :
    (map states steps path).length = path.length := by
  induction path with
  | nil => rfl
  | cons step rest ih => simp only [map, GSLT.RewritePath.length, ih]

@[simp] theorem map_append (states : source.Term → target.Term)
    (steps : ∀ {first last}, source.Step first last →
      target.Step (states first) (states last))
    {first cut last : source.Term}
    (prefixPath : source.RewritePath first cut) (suffix : source.RewritePath cut last) :
    map states steps (append prefixPath suffix) =
      append (map states steps prefixPath) (map states steps suffix) := by
  induction prefixPath with
  | nil => rfl
  | cons step rest ih => simp only [map, append, ih]

@[simp] theorem map_id {first last : source.Term}
    (path : source.RewritePath first last) : map id (fun step => step) path = path := by
  induction path with
  | nil => rfl
  | cons step rest ih => simp only [map, ih]

@[simp] theorem map_comp (firstMap : source.Term → middle.Term)
    (firstSteps : ∀ {first last}, source.Step first last →
      middle.Step (firstMap first) (firstMap last))
    (secondMap : middle.Term → target.Term)
    (secondSteps : ∀ {first last}, middle.Step first last →
      target.Step (secondMap first) (secondMap last))
    {first last : source.Term} (path : source.RewritePath first last) :
    map secondMap secondSteps (map firstMap firstSteps path) =
      map (secondMap ∘ firstMap) (fun step => secondSteps (firstSteps step)) path := by
  induction path with
  | nil => rfl
  | cons step rest ih => simp only [map, ih]

end Mettapedia.GSLT.RewritePath

namespace Mettapedia.GSLT.Core.InteractionComposition

open Mettapedia.GSLT
open Mettapedia.GSLT.Core.InteractionEvent
open Mettapedia.GSLT.Core.InteractionEvent.InteractionPresentation

universe uSite uEvent uResult uFirst uSecond uThird uA uB uC uD uVertex uEdge

variable {theory : GSLT}
  (presentation : InteractionPresentation.{uSite, uEvent} theory)

/-- A finite path retaining the exact interaction event at every edge. -/
inductive EventPath : theory.Term → theory.Term → Type _ where
  | nil (term : theory.Term) : EventPath term term
  | cons {source middle target : theory.Term} {site : presentation.Site}
      (event : presentation.Event site source middle)
      (rest : EventPath middle target) : EventPath source target

namespace EventPath

/-- Map each authenticated event through the supplied state, site and event
maps. No event is reconstructed from its endpoints. -/
def map {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (sites : presentation.Site → target.Site)
    (events : ∀ {site first last}, presentation.Event site first last →
      target.Event (sites site) (states first) (states last)) :
    {first last : theory.Term} → EventPath presentation first last →
      EventPath target (states first) (states last)
  | _, _, .nil first => .nil (states first)
  | _, _, .cons event rest =>
      .cons (events event) (map target states sites events rest)

@[simp] theorem map_id {first last : theory.Term}
    (path : EventPath presentation first last) :
    map presentation presentation id id (fun event => event) path = path := by
  induction path with
  | nil => rfl
  | cons event rest ih => simp only [map, ih]

@[simp] theorem map_comp {middleTheory targetTheory : GSLT}
    (middle : InteractionPresentation middleTheory)
    (target : InteractionPresentation targetTheory)
    (firstMap : theory.Term → middleTheory.Term)
    (firstSites : presentation.Site → middle.Site)
    (firstEvents : ∀ {site first last}, presentation.Event site first last →
      middle.Event (firstSites site) (firstMap first) (firstMap last))
    (secondMap : middleTheory.Term → targetTheory.Term)
    (secondSites : middle.Site → target.Site)
    (secondEvents : ∀ {site first last}, middle.Event site first last →
      target.Event (secondSites site) (secondMap first) (secondMap last))
    {first last : theory.Term} (path : EventPath presentation first last) :
    map middle target secondMap secondSites secondEvents
        (map presentation middle firstMap firstSites firstEvents path) =
      map presentation target (secondMap ∘ firstMap) (secondSites ∘ firstSites)
        (fun event => secondEvents (firstEvents event)) path := by
  induction path with
  | nil => rfl
  | cons event rest ih => simp only [map, ih]

/-- Length of an occurrence-preserving event path. -/
def pathLength : {source target : theory.Term} →
    EventPath presentation source target → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + pathLength rest

/-- Chaining is composition of occurrence-preserving paths, derived from the
one-step presentation rather than added to its event family. -/
def append {source middle target : theory.Term} :
    EventPath presentation source middle →
      EventPath presentation middle target →
      EventPath presentation source target
  | .nil _, suffix => suffix
  | .cons event rest, suffix => .cons event (append rest suffix)

@[simp] theorem nil_append {source target : theory.Term}
    (path : EventPath presentation source target) :
    append presentation (.nil source) path = path :=
  rfl

@[simp] theorem append_nil {source target : theory.Term}
    (path : EventPath presentation source target) :
    append presentation path (.nil target) = path := by
  induction path with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp only [append]
      rw [inductionHypothesis]

@[simp] theorem append_assoc {first second third fourth : theory.Term}
    (left : EventPath presentation first second)
    (middle : EventPath presentation second third)
    (right : EventPath presentation third fourth) :
    append presentation (append presentation left middle) right =
      append presentation left (append presentation middle right) := by
  induction left with
  | nil => rfl
  | cons event rest inductionHypothesis =>
      simp only [append]
      rw [inductionHypothesis]

@[simp] theorem pathLength_append {source middle target : theory.Term}
    (prefixPath : EventPath presentation source middle)
    (suffix : EventPath presentation middle target) :
    pathLength presentation (append presentation prefixPath suffix) =
      pathLength presentation prefixPath + pathLength presentation suffix := by
  induction prefixPath with
  | nil => simp [append, pathLength]
  | cons event rest inductionHypothesis =>
      simp [append, pathLength, inductionHypothesis, Nat.add_assoc]

@[simp] theorem map_length {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (sites : presentation.Site → target.Site)
    (events : ∀ {site first last}, presentation.Event site first last →
      target.Event (sites site) (states first) (states last))
    {first last : theory.Term} (path : EventPath presentation first last) :
    pathLength target (map presentation target states sites events path) =
      pathLength presentation path := by
  induction path with
  | nil => rfl
  | cons event rest ih => simp only [map, pathLength, ih]

@[simp] theorem map_append {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (sites : presentation.Site → target.Site)
    (events : ∀ {site first last}, presentation.Event site first last →
      target.Event (sites site) (states first) (states last))
    {first cut last : theory.Term}
    (prefixPath : EventPath presentation first cut) (suffix : EventPath presentation cut last) :
    map presentation target states sites events (append presentation prefixPath suffix) =
      append target (map presentation target states sites events prefixPath)
        (map presentation target states sites events suffix) := by
  induction prefixPath with
  | nil => rfl
  | cons event rest ih => simp only [map, append, ih]

/-- Read the interaction sites in chronological order, retaining repeated
occurrences even when their endpoints coincide. -/
def sites : {first last : theory.Term} → EventPath presentation first last →
    List presentation.Site
  | _, _, .nil _ => []
  | _, _, .cons (site := site) _ rest => site :: sites rest

@[simp] theorem sites_append {first cut last : theory.Term}
    (earlier : EventPath presentation first cut) (later : EventPath presentation cut last) :
    sites presentation (append presentation earlier later) =
      sites presentation earlier ++ sites presentation later := by
  induction earlier with
  | nil => rfl
  | cons event rest ih => simp only [append, sites, List.cons_append, ih]

@[simp] theorem sites_map {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (siteMap : presentation.Site → target.Site)
    (evidence : ∀ {site first last}, presentation.Event site first last →
      target.Event (siteMap site) (states first) (states last))
    {first last : theory.Term} (path : EventPath presentation first last) :
    sites target (map presentation target states siteMap evidence path) =
      (sites presentation path).map siteMap := by
  induction path with
  | nil => rfl
  | cons event rest ih => simp only [map, sites, List.map_cons, ih]

section QuiverPaths

variable {Vertex : Type uVertex} [Quiver.{uEdge} Vertex]
  (mapState : Vertex → theory.Term)
  (mapEvent : {before after : Vertex} → (before ⟶ after) →
    Σ site : presentation.Site, presentation.Event site (mapState before) (mapState after))

/-- Interpret an existing graph path using its supplied endpoint and primitive
event maps. No reachability witness is selected from endpoint equality. -/
def ofQuiverPath : {before after : Vertex} → Quiver.Path before after →
    EventPath presentation (mapState before) (mapState after)
  | before, _, .nil => .nil (presentation := presentation) (mapState before)
  | _, after, .cons past event =>
    append presentation (ofQuiverPath past)
      (.cons (presentation := presentation) (site := (mapEvent event).1) (mapEvent event).2
        (.nil (presentation := presentation) (mapState after)))

theorem ofQuiverPath_nil (before : Vertex) :
    ofQuiverPath presentation mapState mapEvent (.nil : Quiver.Path before before) =
      .nil (mapState before) := by
  simp only [ofQuiverPath]

/-- Extending a graph history appends its mapped primitive event. -/
theorem ofQuiverPath_cons {before middle after : Vertex}
    (past : Quiver.Path before middle) (event : middle ⟶ after) :
    ofQuiverPath presentation mapState mapEvent (past.cons event) =
      append presentation (ofQuiverPath presentation mapState mapEvent past)
        (.cons (site := (mapEvent event).1) (mapEvent event).2
          (.nil (presentation := presentation) (mapState after))) := by
  simp only [ofQuiverPath]

/-- Interpreting concatenated histories keeps chronological composition. -/
theorem ofQuiverPath_comp {before middle after : Vertex}
    (first : Quiver.Path before middle) (second : Quiver.Path middle after) :
    ofQuiverPath presentation mapState mapEvent (first.comp second) =
      append presentation (ofQuiverPath presentation mapState mapEvent first)
        (ofQuiverPath presentation mapState mapEvent second) := by
  induction second with
  | nil => simp only [Quiver.Path.comp, ofQuiverPath, append_nil]
  | cons past event ih =>
    simp only [Quiver.Path.comp, ofQuiverPath]
    rw [ih, append_assoc]

/-- The supplied map contributes exactly one authenticated event for every
original graph edge, including edges with equal endpoints. -/
theorem ofQuiverPath_length {before after : Vertex} (path : Quiver.Path before after) :
    pathLength presentation (ofQuiverPath presentation mapState mapEvent path) =
      path.length := by
  induction path with
  | nil => simp only [ofQuiverPath, pathLength, Quiver.Path.length]
  | cons past event ih =>
    simp only [ofQuiverPath, pathLength_append, pathLength, ih, Nat.add_zero,
      Quiver.Path.length]


end QuiverPaths

/-- Forget event identity while retaining the authorized GSLT rewrite path. -/
def erase : {source target : theory.Term} →
    EventPath presentation source target → theory.RewritePath source target
  | _, _, .nil term => .nil term
  | _, _, .cons event rest =>
      .cons (presentation.sound event) (erase rest)

@[simp] theorem erase_append {first cut last : theory.Term}
    (prefixPath : EventPath presentation first cut) (suffix : EventPath presentation cut last) :
    erase presentation (append presentation prefixPath suffix) =
      Mettapedia.GSLT.RewritePath.append (erase presentation prefixPath) (erase presentation suffix) := by
  induction prefixPath with
  | nil => rfl
  | cons event rest ih => simp only [erase, append, Mettapedia.GSLT.RewritePath.append, ih]

/-- Erasing event transport maps exactly the same states and semantic steps.
The semantic step witnesses are propositions; occurrence evidence remains in
the unerased path. -/
theorem erase_map {targetTheory : GSLT}
    (target : InteractionPresentation targetTheory)
    (states : theory.Term → targetTheory.Term)
    (sites : presentation.Site → target.Site)
    (events : ∀ {site first last}, presentation.Event site first last →
      target.Event (sites site) (states first) (states last))
    (steps : ∀ {first last}, theory.Step first last →
      targetTheory.Step (states first) (states last))
    {first last : theory.Term} (path : EventPath presentation first last) :
    erase target (map presentation target states sites events path) =
      Mettapedia.GSLT.RewritePath.map states steps (erase presentation path) := by
  induction path with
  | nil => rfl
  | cons event rest ih => simp only [erase, map, Mettapedia.GSLT.RewritePath.map, ih]

/-- Event paths and their endpoint erasures have the same length. -/
@[simp] theorem erase_length {source target : theory.Term}
    (path : EventPath presentation source target) :
    path.erase.length = pathLength presentation path := by
  induction path with
  | nil => rfl
  | cons _ rest inductionHypothesis =>
      simp only [erase, pathLength, GSLT.RewritePath.length]
      exact congrArg (fun length => 1 + length) inductionHypothesis

/-- A complete presentation lifts every endpoint rewrite path to at least one
occurrence-preserving event path. -/
theorem nonempty_of_rewritePath
    (complete : presentation.Complete) :
    {source target : theory.Term} → theory.RewritePath source target →
      Nonempty (EventPath presentation source target)
  | _, _, .nil term => ⟨.nil term⟩
  | _, _, .cons step rest => by
      obtain ⟨⟨site, event⟩⟩ := complete step
      obtain ⟨eventRest⟩ := nonempty_of_rewritePath complete rest
      exact ⟨.cons (site := site) event eventRest⟩

end EventPath

/-- Proof-relevant evaluation to a semantic normal form. -/
structure EventNormalizes (source target : theory.Term) where
  path : EventPath presentation source target
  normal : theory.IsNormalForm target

namespace EventNormalizes

/-- Endpoint-only normalization obtained by erasing event occurrences. -/
structure Endpoint (source target : theory.Term) where
  path : theory.RewritePath source target
  normal : theory.IsNormalForm target

/-- Erase an occurrence-preserving normalization article. -/
def erase {source target : theory.Term}
    (normalization : EventNormalizes presentation source target) :
    Endpoint (theory := theory) source target where
  path := normalization.path.erase
  normal := normalization.normal

/-- Completeness lifts every endpoint normalization to at least one article
retaining the exact event at every edge. -/
theorem nonempty_of_endpoint
    (complete : presentation.Complete) {source target : theory.Term}
    (normalization : Endpoint (theory := theory) source target) :
    Nonempty (EventNormalizes presentation source target) := by
  obtain ⟨path⟩ := EventPath.nonempty_of_rewritePath presentation complete
    normalization.path
  exact ⟨⟨path, normalization.normal⟩⟩

/-- A term already in normal form has the empty normalization article. -/
def refl {term : theory.Term} (normal : theory.IsNormalForm term) :
    EventNormalizes presentation term term where
  path := .nil term
  normal := normal

end EventNormalizes

/-! ## Proof-relevant relational composition -/

/-- Composition of proof-relevant relations.  The intermediate value and both
pieces of evidence remain available. -/
def Then {A : Type uA} {B : Type uB} {C : Type uC}
    (first : A → B → Type uFirst) (second : B → C → Type uSecond)
    (source : A) (target : C) : Type _ :=
  Σ middle, first source middle × second middle target

/-- Relational composition is associative by evidence-preserving
reassociation, not by erasing the intermediate witnesses. -/
def thenAssoc {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
    (first : A → B → Type uFirst) (second : B → C → Type uSecond)
    (third : C → D → Type uThird) (source : A) (target : D) :
    Then (Then first second) third source target ≃
      Then first (Then second third) source target where
  toFun
    | ⟨secondMiddle, ⟨firstMiddle, firstEvidence, secondEvidence⟩,
        thirdEvidence⟩ =>
      ⟨firstMiddle, firstEvidence,
        ⟨secondMiddle, secondEvidence, thirdEvidence⟩⟩
  invFun
    | ⟨firstMiddle, firstEvidence,
        ⟨secondMiddle, secondEvidence, thirdEvidence⟩⟩ =>
      ⟨secondMiddle,
        ⟨firstMiddle, firstEvidence, secondEvidence⟩, thirdEvidence⟩
  left_inv := by intro evidence; cases evidence with | mk _ rest => cases rest; rfl
  right_inv := by intro evidence; cases evidence with | mk _ rest => cases rest; rfl

/-- Identity continuation. -/
def Return {A : Type uA} (source target : A) : Type := PLift (source = target)

/-- Right identity for proof-relevant relational composition. -/
def thenReturnRight {A : Type uA} {B : Type uB}
    (relation : A → B → Type uFirst) (source : A) (target : B) :
    Then relation Return source target ≃ relation source target where
  toFun
    | ⟨middle, evidence, ⟨equal⟩⟩ => equal ▸ evidence
  invFun evidence := ⟨target, evidence, ⟨rfl⟩⟩
  left_inv := by
    intro composed
    obtain ⟨middle, evidence, ⟨equal⟩⟩ := composed
    cases equal
    rfl
  right_inv := by intro evidence; rfl

/-- Left identity for proof-relevant relational composition. -/
def thenReturnLeft {A : Type uA} {B : Type uB}
    (relation : A → B → Type uFirst) (source : A) (target : B) :
    Then Return relation source target ≃ relation source target where
  toFun
    | ⟨middle, ⟨equal⟩, evidence⟩ => equal.symm ▸ evidence
  invFun evidence := ⟨source, ⟨rfl⟩, evidence⟩
  left_inv := by
    intro composed
    obtain ⟨middle, ⟨equal⟩, evidence⟩ := composed
    cases equal
    rfl
  right_inv := by intro evidence; rfl

/-! ## The derived basis -/

/-- Normalizing bind: evaluate through authenticated events to a semantic
normal form, then enter the authored continuation.  This is the theoretical
meaning of a MeTTa-shaped `let`; it is not another primitive step relation. -/
def Bind {Result : Type uResult}
    (continuation : theory.Term → Result → Type uFirst)
    (source : theory.Term) (result : Result) :
    Type _ :=
  Then (EventNormalizes presentation) continuation source result

/-- Ordinary execution is normalizing bind with the identity continuation. -/
def Run (source result : theory.Term) : Type _ :=
  Bind presentation Return source result

/-- Running contains exactly the same evidence as normalization; `run` is
therefore derived rather than a second semantic operator. -/
def runEquivNormalizes (source result : theory.Term) :
    Run presentation source result ≃
      EventNormalizes presentation source result :=
  thenReturnRight (EventNormalizes presentation) source result

/-- One-step inspection is the enabled-event family already supplied by the
presentation.  It observes authority without adding a new step constructor. -/
abbrev Inspect (source : theory.Term) : Type _ :=
  presentation.Enabled source

/-! ## Positive and negative canaries -/

namespace Canary

def onceTheory : GSLT where
  Term := Bool
  equations := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  rewrites := fun source target => source = false ∧ target = true
  rewrites_resp_left := by
    intro source source' target equal step
    subst source'
    exact ⟨target, step, rfl⟩
  rewrites_resp_right := by
    intro source target target' step equal
    subst target'
    exact step

inductive OnceSite where
  | advance

inductive OnceEvent : OnceSite → Bool → Bool → Type where
  | advance : OnceEvent .advance false true

def oncePresentation : InteractionPresentation onceTheory where
  Site := OnceSite
  Event := OnceEvent
  sound := by
    intro site source target event
    cases event
    exact ⟨rfl, rfl⟩

theorem true_normal : onceTheory.IsNormalForm true := by
  rintro ⟨target, step⟩
  exact Bool.noConfusion step.1

def advanceNormalization :
    EventNormalizes oncePresentation false true where
  path := .cons OnceEvent.advance
    (.nil (presentation := oncePresentation) true)
  normal := true_normal

structure Accepted (value : Bool) (result : String) : Type where
  valueIsTrue : value = true
  resultIsAccepted : result = "accepted"

/-- Positive: ordinary bind follows the authenticated edge and enters the
continuation only at the resulting normal form. -/
def acceptedBind :
    Bind oncePresentation Accepted false "accepted" :=
  ⟨true, advanceNormalization, ⟨rfl, rfl⟩⟩

/-- Negative: the reducible source cannot be returned as a completed value. -/
theorem false_does_not_normalize_to_itself :
    EventNormalizes oncePresentation false false → False := by
  intro normalization
  exact normalization.normal ⟨true, ⟨rfl, rfl⟩⟩

/-- Negative: a continuation with no constructor for a result cannot forge
that result. -/
theorem bind_cannot_forge_rejected :
    Bind oncePresentation Accepted false "rejected" → False := by
  rintro ⟨value, _normalization, continuation⟩
  have impossible := continuation.resultIsAccepted
  simp at impossible

end Canary

end Mettapedia.GSLT.Core.InteractionComposition
