module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientNuForms
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.AmbientContextLabels

/-! # A finite one-reaction frontier for pure mobile ambients

The pure process domain contains no name/capability communication forms.
The existing occurrence enumerator for communicating ambients therefore
computes its ordinary mobility firings as well. Finite located presentations
of the canonical state cover moves through the full static process theory,
including replication and scope extrusion.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Nu

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.Languages.ProcessCalculi.Ambient
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks (avoids avoids_apply avoids_collection avoids_lambda ProcEquiv)
open Full (ambientNuCalc ambientBlock AmbNuRawStep)
open Comm (AmbCommRawStep commSuccessors)
open Mettapedia.Languages.ProcessCalculi.Ambient.Pure (coreExtension commLabels avoids_amb)
open AmbientNuForms (domain reading canon canonical names names_names names_context typed_of_domain
  domain_of_typed core_typed presentations presentations_canon pure_equiv pure_objectChain
  objectEquivalent_of_objectChain domain_iff_of_equivalent)

theorem pure_step {s t : Pattern} (raw : AmbCommRawStep s t) (pure_ : avoids commLabels s = true) :
    AmbNuRawStep s t := by
  induction raw with
  | «open» i hi j hj name p content cap boundary => exact .open i hi j hj name p content cap boundary
  | enter i hi j hj name target p host k hk mover cap dest => exact .enter i hi j hj name target p host k hk mover cap dest
  | exit i hi name parent p k hk mover cap => exact .exit i hi name parent p k hk mover cap
  | @comm elements _ input output listed i hi j hj binder body message receiving sending =>
    have head := (avoids_collection.mp pure_) _ (List.getElem_mem hi)
    rw [receiving,avoids_apply] at head
    have impossible := head.1
    rcases (show (input,output) = ("AInName","AOutName") ∨ (input,output) = ("AInCap","AOutCap")
      by simpa [Comm.channels] using listed) with pair | pair <;> cases pair <;> simp [commLabels] at impossible
  | par i hi _ ih => exact .par i hi (ih ((avoids_collection.mp pure_) _ (List.getElem_mem hi)))
  | res binder _ ih =>
    simp only [avoids_apply, List.mem_singleton, forall_eq,avoids_lambda] at pure_
    exact .res binder (ih pure_.2)
  | ambient name _ ih => exact .ambient name (ih (avoids_amb.mp pure_).2)

abbrev system := referenceStructure RelationEnv.empty ambientNuCalc reading
abbrev equivalent := ObjectEquivalent RelationEnv.empty ambientNuCalc reading

private theorem isState {s : Pattern} (good : domain s = true) : IsState s :=
  ⟨by simpa using (typed_of_domain good).1.isWellScopedAt,(typed_of_domain good).2⟩

theorem raw_preserves {s t : Pattern} (good : domain s = true) (raw : AmbNuRawStep s t) : domain t = true := by
  obtain ⟨typed,obj⟩ := typed_of_domain good
  obtain ⟨tt,to_⟩ := Steps.step_typed raw (core_typed typed) obj
  exact domain_of_typed (coreExtension.typed_restrict tt
    (Mettapedia.Languages.ProcessCalculi.Ambient.Pure.AmbNuRawStep.avoids raw (coreExtension.avoids_of_typed typed))) to_

theorem presentation_equivalent {s shown : Pattern} (good : domain s = true)
    (member : shown ∈ presentations s) : equivalent s shown := by
  obtain ⟨typed,obj⟩ := typed_of_domain good
  obtain ⟨unpruned,inP,rfl⟩ := List.mem_map.mp member
  obtain ⟨unprunedTyped,unprunedObj,present⟩ := Steps.presentation_facts names_names (core_typed typed) obj _ unpruned inP
  obtain ⟨_,shownObj,pruned⟩ := Steps.pruneTop_facts unpruned unprunedTyped unprunedObj
  have pure_ := (pure_equiv (Relation.EqvGen.trans _ _ _ present pruned) typed).2
  exact objectEquivalent_of_objectChain RelationEnv.empty (pure_objectChain pure_ typed obj shownObj)

/-- Test every location and match in each certified bounded unfolding.
There is no traversal-fuel input to the occurrence enumerator. -/
def representatives (s : Pattern) : List Pattern := (presentations (canon s)).flatMap commSuccessors

theorem sound {s t : Pattern} (good : domain s = true) (hit : t ∈ representatives s) :
    system.step s .any t := by
  obtain ⟨shown,offered,hit⟩ := List.mem_flatMap.mp hit
  have cs := (canonical RelationEnv.empty).admitted_canon good
  have eq := presentation_equivalent cs offered
  have gs := (domain_iff_of_equivalent eq).mp cs
  have raw := pure_step (Comm.commSuccessors_sound _ (Nat.lt_succ_self _) hit)
    (coreExtension.avoids_of_typed (typed_of_domain gs).1)
  have gt := raw_preserves gs raw
  obtain ⟨wit,valid⟩ := AmbientNuForms.of_raw raw
  exact ⟨isState good,isState gt,shown,t,wit,.trans _ _ _ ((canonical RelationEnv.empty).equivalent good) eq,
    isState gs,valid,isState gt,.refl _,rfl⟩

theorem complete {s t : Pattern} (good : domain s = true) (step : system.step s .any t) :
    ∃ u ∈ representatives s, equivalent u t := by
  obtain ⟨_,_,redex,contractum,w,before,_,valid,_,after,_⟩ := step
  have gr := (domain_iff_of_equivalent before).mp good
  have raw := (AmbientNuForms.step_iff_raw gr).mp ⟨w,valid⟩
  obtain ⟨typed,obj⟩ := typed_of_domain gr
  obtain ⟨shown,member,u,fired,coreEq⟩ := Steps.presented_pruned names_names raw (core_typed typed) obj
  have shownEq := presentation_equivalent gr member
  have gu := raw_preserves ((domain_iff_of_equivalent shownEq).mp gr) fired
  have gc := raw_preserves gr raw
  have typedE := (pure_equiv coreEq (typed_of_domain gu).1).2
  have eq := objectEquivalent_of_objectChain RelationEnv.empty (pure_objectChain typedE
    (typed_of_domain gu).1 (typed_of_domain gu).2 (typed_of_domain gc).2)
  refine ⟨u,List.mem_flatMap.mpr ⟨shown,?_,Comm.mem_commSuccessors (Comm.AmbNuRawStep.toComm fired)⟩,.trans _ _ _ eq after⟩
  rw [(canonical RelationEnv.empty).same good before,presentations_canon gr]
  exact member

theorem step_preserves {s t : Pattern} (good : domain s = true) (step : system.step s .any t) : domain t = true := by
  obtain ⟨_,_,redex,contractum,w,before,_,valid,_,after,_⟩ := step
  have gr := (domain_iff_of_equivalent before).mp good
  exact (domain_iff_of_equivalent after).mp
    (raw_preserves gr ((AmbientNuForms.step_iff_raw gr).mp ⟨w,valid⟩))

end Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Nu
