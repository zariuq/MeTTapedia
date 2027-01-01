module

public import Mettapedia.GSLT.Compilation.AmbientQuotientSearchNu

/-! # Counting ambient reactions at canonical process classes

A letter consumes one reaction in the reference structure. The empty word
compares equation classes. All canonical successors, including a return to
the source class, contribute one step. Paths here count reaction events;
unfolding, moving scopes and equational read-back happen inside the step.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.AmbientQuotientSearch

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.Languages.ProcessCalculi.Ambient

/-- A supported family of label observations, with a complete finite
enumerator on canonical objects. -/
structure Profile (Label : Type) (L : LanguageDef.Source) (reading : LanguageReading) where
  canon : Pattern → Pattern
  domain : Pattern → Bool
  canonical : Canonical RelationEnv.empty L canon domain reading
  label : Label → StepLabel
  list : Label → Pattern → List Pattern
  keeps : ∀ {s l t}, domain s = true → (referenceStructure RelationEnv.empty L reading).step s (label l) t →
    domain t = true
  sound : ∀ {s} (l : Label) {t}, domain s = true → canon s = s → t ∈ list l s →
    (referenceStructure RelationEnv.empty L reading).step s (label l) t
  covers : ∀ {s} (l : Label) {t}, domain s = true → canon s = s →
    (referenceStructure RelationEnv.empty L reading).step s (label l) t →
    ∃ u ∈ list l s, ObjectEquivalent RelationEnv.empty L reading u t

namespace Profile

variable {Label : Type} {L : LanguageDef.Source} {reading : LanguageReading} (F : Profile Label L reading)

def successors (l : Label) (s : Pattern) := ((F.list l (F.canon s)).map F.canon).eraseDups

theorem listed_sound {s t : Pattern} {l : Label} (admitted : F.domain s = true)
    (mem : t ∈ F.successors l s) :
    F.domain t = true ∧ (referenceStructure RelationEnv.empty L reading).step s (F.label l) t := by
  obtain ⟨u,hit,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
  have canonIn := F.canonical.admitted_canon admitted
  have fired := F.sound l canonIn (F.canonical.idempotent admitted) hit
  have targetIn := F.keeps canonIn fired
  have sat := referenceStructure_saturated RelationEnv.empty L reading
  exact ⟨F.canonical.admitted_canon targetIn,
    sat.stepTarget (F.canonical.indistinct targetIn)
      (sat.stepSource (Indistinct.equivalence.symm (F.canonical.indistinct admitted)) fired)⟩

theorem listed_complete {s t : Pattern} {l : Label} (admitted : F.domain s = true)
    (step : (referenceStructure RelationEnv.empty L reading).step s (F.label l) t) :
    F.canon t ∈ F.successors l s := by
  have sat := referenceStructure_saturated RelationEnv.empty L reading
  have rebased :=  sat.stepSource (F.canonical.indistinct admitted) step
  have canonIn := F.canonical.admitted_canon admitted
  obtain ⟨u,hit,eq⟩ := F.covers l canonIn (F.canonical.idempotent admitted) rebased
  exact List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨u,hit,F.canonical.same (F.keeps canonIn (F.sound l canonIn (F.canonical.idempotent admitted) hit)) eq⟩)

/-- Enumerate precisely the endpoints of the label word, up to the static
equations. Deduplication merges endpoints only at the same suffix length. -/
def run : List Label → Pattern → List Pattern
  | [], s => [F.canon s]
  | l :: word, s => ((F.successors l s).flatMap (run word)).eraseDups

theorem run_canon (word : List Label) {s : Pattern} (good : F.domain s = true) :
    F.run word (F.canon s) = F.run word s := by
  cases word <;> simp [run,successors,F.canonical.idempotent good]

/-- A path with exactly the indicated sequence of semantic labels. -/
inductive Path (step : Pattern → Label → Pattern → Prop) : List Label → Pattern → Pattern → Prop
  | nil (s) : Path step [] s s
  | cons {l word s u t} : step s l u → Path step word u t → Path step (l::word) s t

theorem run_exact (word : List Label) {s target : Pattern} (admitted : F.domain s = true) :
    target ∈ F.run word s ↔
      ∃ t, Path (fun a l b => (referenceStructure RelationEnv.empty L reading).step a (F.label l) b) word s t ∧
        F.canon t = target := by
  induction word generalizing s target with
  | nil =>
    simp only [run,List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨s,.nil s,rfl⟩
    · rintro ⟨_,p,eq⟩; cases p; exact eq.symm
  | cons l word ih =>
    simp only [run,List.mem_eraseDups,List.mem_flatMap]
    constructor
    · rintro ⟨mid,offered,after⟩
      obtain ⟨good,step⟩ := F.listed_sound admitted offered
      obtain ⟨t,path,eq⟩ := (ih good).mp after
      exact ⟨t,.cons step path,eq⟩
    · rintro ⟨t,path,last⟩
      cases path with
      | @cons _ _ _ mid _ edge tail =>
        have good := F.keeps admitted edge
        exact ⟨F.canon mid,F.listed_complete admitted edge,by rw [F.run_canon word good]; exact (ih good).mpr ⟨t,tail,last⟩⟩

end Profile

namespace Nu
open Full (ambientNuCalc)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientNuForms

def profile : Profile Unit ambientNuCalc reading where
  canon := canon
  domain := domain
  canonical := canonical RelationEnv.empty
  label _ := .any
  list _ s := (presentations s).flatMap Comm.commSuccessors
  keeps := fun good step => step_preserves good step
  sound := by
    intro s _ t good fixed hit
    apply sound good
    simpa [representatives,fixed] using hit
  covers := by
    intro s _ t good fixed step
    simpa [representatives,fixed] using complete good step

end Nu

namespace Communicating
open Comm (ambientCommCalc)
open AmbientContextLabels

/-- These observations include a plain reaction and the supported contexts
of a partner, enclosing ambient, sibling ambient, or grandparent ambient. -/
inductive Observation where
  | react
  | context (hole : String) (frame : AmbientContext) (good : frame.admits hole = true)

def label : Observation → StepLabel
  | .react => .any
  | .context hole frame _ => contextLabel hole frame

def list : Observation → Pattern → List Pattern
  | .react,s => (AmbientCommForms.presentations s).flatMap Comm.commSuccessors
  | .context _ frame _,s => (AmbientCommForms.presentations (AmbientCommForms.canon (frame.hole.fill s))).flatMap
      Comm.commSuccessors

theorem lists (obs : Observation) {s : Pattern} (good : processes s) (fixed : AmbientCommForms.canon s = s) :
    successors.list (label obs) s = some (list obs s) := by
  cases obs with
  | react => simp [successors,successorList,label,list,good,fixed,processes] at *
  | context hole frame ok => simp [successors,successorList,label,list,contextLabel,AmbientContext.read?_fill,ok,good]

def profile : Profile Observation ambientCommCalc AmbientCommForms.reading where
  canon := AmbientCommForms.canon
  domain := AmbientCommForms.domain
  canonical := AmbientCommForms.canonical RelationEnv.empty
  label := label
  list := list
  keeps := by
    intro s obs t good step
    cases obs with
    | react => exact reduces_process good step
    | context hole frame ok => exact closedUnder good (isContextLabel_contextLabel ok) step
  sound := fun {_} obs {_} good fixed mem => successors.sound (lists obs good fixed) _ mem
  covers := fun {_} obs {_} good fixed step => successors.complete (lists obs good fixed) _ step

end Communicating
end Mettapedia.GSLT.Compilation.AmbientQuotientSearch
