module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.RuleBisimulation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuationControls
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.BindingIntegrationRows

/-!
# Request expansion at declaration frames

The first example asks two guards and collects a specified occurrence after
an opening. The second reads an ambient unknown under two object binders.
Both examples use the actual contextual assignment action.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule.ContextualTests

open Interface (Frames)
open Mettapedia.OSLF.Binding.ContextualFamily (observe generator instantiateObservation)
open LocalProgram (consistent)
open MeTTaCalculus.OccurrenceCommits

section Colour
open FrameContinuation.Controls (sig X entry program probe read_admitted entry_view)

def start : Snapshot (Contextual.Terms sig) ℕ ℕ :=
  ⟨entry.frame,[(FrameContinuation.Controls.firstName,FrameContinuation.Controls.colour entry.frame true),
    (FrameContinuation.Controls.secondName,FrameContinuation.Controls.colour entry.frame false)].map
    (fun e => (e,1)),entry.present,entry.label⟩

abbrev source : EnabledRule X (Contextual.declarations sig) program (underlying start) :=
  ⟨probe entry {0},read_admitted entry_view⟩

def expandedRead := expand X Bulk.sorted start source

/-- Two read slots, the inventory and knowledge, four opening and
selection requests, two guards, then a collection. -/
theorem eleven : expandedRead.val.log.length = 11 := by
  exact (count X Bulk.sorted start source.val source.property.1).trans (by decide +kernel)

theorem recovered :
    (events X Bulk.sorted start).symm expandedRead = source :=
  (events X Bulk.sorted start).symm_apply_apply source

def next := publish X start expandedRead.val.change

theorem wrong_set :
    let f := probe (underlying next) {1}
    ¬ ∃ log p, offered X Bulk.sorted next f p f.site f.ext log ∧
      p.Legal next ∧ consistent X p.target (p.facts X next) := by
  intro f
  rintro ⟨log,p,h,ok,law⟩
  have bad := ((admitted_iff X Bulk.sorted next f p _ _).mp ⟨log,h,ok,law⟩).2.2.1
  have next_eq : underlying next = (probe entry {0}).result X entry := Exact.publish_delta X start source.val
  have reject : ∀ t : FrameContinuation.Controls.World,
      t = (probe entry {0}).result X entry → ¬ (probe t {1}).Admits X t := by
    rintro _ rfl
    exact FrameContinuation.Controls.rejects_the_other_identity
  exact reject _ next_eq bad

end Colour

section Scope
open BindingIntegration.Rows.Example (signature ambient locals initial target body closedBody caller localPoint)

abbrev Action := Frames.contextual signature
abbrev Terms := Contextual.Terms signature
abbrev ext := Contextual.declarations signature

def nested : Rule Terms :=
  ⟨locals,⟨[],[observe (generator locals.arity false)],[],[],[observe body]⟩,[]⟩

def twoBinders : Program Terms := {nested}

def readBody : Firing ℕ ext twoBinders initial.frame :=
  Contextual.canonical nested (Program.singletonOccurrence _) ⟨[],[2],[0]⟩ []

def targetPoint (n : ℕ) := Contextual.copair signature caller (localPoint n)

def openSlot : Snapshot Terms ℕ ℕ := ⟨initial.frame,[],initial.present,initial.label⟩

theorem uses (n : ℕ) : Action.Models (a := ext.target readBody.ext) (b := target)
    (targetPoint n) (readBody.information Action initial) := by
  intro e h
  change e ∈ [(_, _)] at h
  obtain rfl := List.mem_singleton.mp h
  rfl

theorem admitted : readBody.Admits Action initial := by
  refine ⟨⟨Contextual.canonical_fresh initial nested (Program.singletonOccurrence _) _ _,
    List.nodup_nil,List.nodup_singleton _,rfl,rfl,rfl,rfl⟩,?_,⟨target,targetPoint 0,uses 0⟩,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [readBody,Contextual.canonical,initial,Selection.commit]
  · intro _ _ _
    exact ⟨(fun _ h => nomatch h),(fun _ h => nomatch h)⟩

def compiledRead : Realized Action Bulk.sorted ext twoBinders openSlot :=
  expand Action Bulk.sorted openSlot ⟨readBody,admitted⟩

def published := publish Action openSlot compiledRead.val.change

theorem kept_capture (n : ℕ) :
    Action.Models (a := published.frame) (b := target) (targetPoint n) published.erase.knowledge ∧
    Action.act (a := published.frame) (b := target) (targetPoint n) (published.label 0) =
      observe (closedBody 7 n) := by
  exact ⟨uses n,rfl⟩

theorem refused_capture (n : ℕ) :
    Action.act (a := published.frame) (b := target) (targetPoint n) (published.label 0) ≠
      observe (closedBody 8 n) := by
  rw [(kept_capture n).2]
  intro eq
  have wrong := Mettapedia.OSLF.Binding.ContextualFamily.observe_injective eq
  cases wrong

end Scope
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.OpenRule.ContextualTests
