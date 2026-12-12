module

public import Mettapedia.GSLT.Core.ObservableControl
public import Mettapedia.GSLT.Core.ProofRelevantTranslationCategory

/-! # History policies over the occurrences of a GSLT

An occurrence-sensitive policy can distinguish parallel steps with identical
endpoints. Its permitted steps imply the ordinary OSLF future diamond.
Policy transport uses the map on evidence. Uniform deterministic selection
already fails on the two-occurrence exchange automorphism.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.OccurrenceResolution

open ProofRelevant HistoryResolver Quiver
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (gsltDiamond gsltDiamond_spec)

universe u v
def Vertex (S : ProofRelevantGSLT.{u}) := S.theory.Term

instance (S : ProofRelevantGSLT.{u}) : Quiver (Vertex S) := ⟨S.steps.Evidence⟩

def occurrenceMap {S T : ProofRelevantGSLT} (F : Translation S T) : Vertex S ⥤q Vertex T :=
  ⟨F.mapTerm, fun e => F.mapEvidence e⟩

variable {S T : ProofRelevantGSLT.{u}} {a s : Vertex S} {O : Type v}

def mayNext (p : Policy a O) (h : Path a s) (goal : Vertex S → Prop) : Prop :=
  ∃ (next : Vertex S) (e : s ⟶ next), p.permit h e ∧ goal next

theorem mayNext_sound (p : Policy a O) (h : Path a s) (goal : Vertex S → Prop)
    (admitted : mayNext p h goal) : gsltDiamond S.theory goal s := by
  obtain ⟨t,e,_,yes⟩ := admitted
  exact (gsltDiamond_spec ..).mpr ⟨t,S.steps.erase e,yes⟩

theorem mayNext_unrestricted (h : Path a s) (goal : Vertex S → Prop) :
    mayNext (⟨fun _ _ => True, fun _ _ => False⟩ : Policy a Unit) h goal ↔
      gsltDiamond S.theory goal s := by
  refine ⟨mayNext_sound _ _ _, fun yes => ?_⟩
  obtain ⟨t,step,good⟩ := (gsltDiamond_spec ..).mp yes
  obtain ⟨event⟩ := S.steps.witness step
  exact ⟨t,event,trivial,good⟩

/-- A target lifts occurrences exactly on each outgoing star. Endpoint-only
coverage can forget which occurrence the target policy selected. -/
def LiftsOccurrences (F : Translation S T) : Prop :=
  ∀ (x : Vertex S) (y : Vertex T) (e : (occurrenceMap F).obj x ⟶ y),
    ∃ (z : Vertex S) (d : x ⟶ z), (⟨(occurrenceMap F).obj z, (occurrenceMap F).map d⟩ :
      Σ w : Vertex T, (occurrenceMap F).obj x ⟶ w) = ⟨y,e⟩

theorem mayNext_pull_iff (F : Translation S T) (covers : LiftsOccurrences F)
    (q : Policy ((occurrenceMap F).obj a) O) (h : Path a s) (goal : Vertex T → Prop) :
    mayNext (Policy.pull (occurrenceMap F) q) h (goal ∘ (occurrenceMap F).obj) ↔
      mayNext q ((occurrenceMap F).mapPath h) goal := by
  constructor
  · rintro ⟨z,d,allowed,yes⟩
    exact ⟨_,(occurrenceMap F).map d,allowed,yes⟩
  · rintro ⟨y,e,allowed,yes⟩
    obtain ⟨z,d,same⟩ := covers s y e
    cases same
    exact ⟨z,d,allowed,yes⟩

/-- Outgoing occurrence lifting is also necessary for reflecting the modal
query of every resolver. Starting at the empty history it suffices to test
one proposed target occurrence at a time. -/
theorem lifts_iff_all_resolvers (F : Translation S T) :
    LiftsOccurrences F ↔ ∀ (x : Vertex S) (q : Policy ((occurrenceMap F).obj x) Unit),
      mayNext (Policy.pull (occurrenceMap F) q) (.nil : Path x x) (fun _ => True) ↔
        mayNext q .nil (fun _ => True) := by
  constructor
  · intro covers x q
    exact mayNext_pull_iff F covers q .nil (fun _ => True)
  · intro all x y event
    let q : Policy ((occurrenceMap F).obj x) Unit := {
      permit := fun {s t} _ e =>
        (⟨s, ⟨t,e⟩⟩ : Σ a : Vertex T, Σ b : Vertex T, a ⟶ b) =
          ⟨(occurrenceMap F).obj x, ⟨y,event⟩⟩
      publish := fun _ _ => False }
    obtain ⟨z,d,allowed,_⟩ := (all x q).mpr ⟨y,event,rfl,trivial⟩
    exact ⟨z,d,eq_of_heq (Sigma.mk.inj allowed).2⟩

theorem exact_lifts (F : ExactTranslation S T) : LiftsOccurrences F.toTranslation := by
  intro x y e
  obtain ⟨z,_,⟨⟨eq⟩⟩⟩ := F.toTranslation.liftEvidence e
  subst y
  let d := (F.evidenceEquiv x z).symm e
  refine ⟨z,d,?_⟩
  have same : F.toTranslation.mapEvidence d = e :=
    (F.evidenceEquiv_agrees x z d).symm.trans ((F.evidenceEquiv x z).apply_symm_apply e)
  exact congrArg (fun edge => Sigma.mk ((occurrenceMap F.toTranslation).obj z) edge) same

open OccurrenceControls in
theorem no_exchange_invariant_choice :
    ¬ ∃ e : parallelEvents.steps.Evidence false true, exchange.mapEvidence e = e := by
  rintro ⟨⟨b,h⟩,same⟩
  have labels := congrArg Subtype.val same
  cases b <;> cases labels

namespace Controls
open OccurrenceControls

abbrev Start : Vertex parallelEvents := false
private abbrev EventProposal := Proposal Start
def byLabel : Interface Start Bool := ⟨fun d => d.event.val, fun _ => False⟩
def byTarget : Interface Start Bool := ⟨fun d => d.target, fun _ => False⟩
def selected : PrefixProperty Start :=
  fun h => (byLabel.policy (· = true)).Live h
private def choice (b : Bool) : EventProposal :=
  ⟨.nil, show parallelEvents.steps.Evidence false true from ⟨b,rfl,rfl⟩⟩

theorem label_visible : byLabel.Admissible selected :=
  (byLabel.live_iff_admissible selected).mp ⟨(· = true), fun _ h => h.elim, fun _ => Iff.rfl⟩

/-- Two different source occurrences commit to the same target. Reading
the target alone cannot implement the policy that admits just one label. -/
theorem target_view_insufficient : ¬ byTarget.Admissible selected := by
  intro valid
  have wrong := valid.observable (choice true) (choice false) trivial trivial rfl ⟨trivial,rfl⟩
  exact Bool.noConfusion (show false = true from wrong.2)

/-- Even a visible occurrence cannot be vetoed if the environment owns it. -/
theorem mandatory_event_cannot_be_vetoed :
    ¬ ({byLabel with mandatory := fun _ => True} : Interface Start Bool).Admissible selected := by
  intro valid
  have wrong := valid.input (choice false) trivial trivial
  exact Bool.noConfusion (show false = true from wrong.2)

end Controls

end Mettapedia.GSLT.OccurrenceResolution
