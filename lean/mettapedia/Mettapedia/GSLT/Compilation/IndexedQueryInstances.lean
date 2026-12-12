module

public import Mettapedia.GSLT.Control.QueryOccurrences
import all Mettapedia.GSLT.Control.QueryOccurrences
public import Mettapedia.GSLT.Compilation.Uniform.QueryPremises
public import Batteries.Tactic.OpenPrivate

/-! # A source query derivation at prescribed fact ordinals

The extensional condition is checked on one shared binding substitution.
Membership relates that condition to an actual source derivation *with those
ordinals*. A different occurrence of the same tuple is a separate choice.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.IndexedQueryInstances
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec
open Mettapedia.OSLF.Framework.PredFiniteSufficient
open Mettapedia.GSLT.Control.QueryOccurrences
open Mettapedia.GSLT.Compilation.Uniform.OrderedMatching
open Mettapedia.GSLT.Compilation.Uniform

open Mettapedia.GSLT.Control.QueryOccurrences (extend)

def Selects (facts : List Fact) (w : Bindings) (qs : List Call) (indices : List Nat) :=
  List.Forall₂ (fun q i => facts[i]? = some ⟨q.1,q.2.map (applyBindings w)⟩) qs indices

theorem extends_seed {facts : List Fact} {qs : List Call} {b : Bindings} {found : Evidence}
    (mem : found ∈ derive facts qs b) : BindingsExtends b found.final := by
  induction qs generalizing b found with
  | nil => obtain rfl := List.mem_singleton.mp mem; exact extends_refl _
  | cons q qs ih =>
    obtain ⟨⟨i,next⟩,picked,member⟩ := List.mem_flatMap.mp mem
    obtain ⟨tail,derived,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,_,_,_,merged⟩ := choice_iff.mp picked
    exact extends_trans (fun _ _ h => mergeBindings_subsumed_left merged h) (ih (found := tail) derived)

theorem selected_by_source {facts : List Fact} (data : ∀ f ∈ facts, isDataList f.2 = true)
    (qs : List Call) (ordered : ∀ q ∈ qs, orderedList q.2 = true) {b upper : Bindings} {found : Evidence}
    (mem : found ∈ derive facts qs b) (above : BindingsExtends found.final upper) :
    Selects facts upper qs found.indices := by
  induction qs generalizing b found with
  | nil => obtain rfl := List.mem_singleton.mp mem; exact .nil
  | cons q qs ih =>
    obtain ⟨⟨i,next⟩,picked,member⟩ := List.mem_flatMap.mp mem
    obtain ⟨tail,derived,rfl⟩ := List.mem_map.mp member
    obtain ⟨tuple,ext,atIndex,matched,merged⟩ := choice_iff.mp picked
    have nextUpper := extends_trans (extends_seed derived) above
    have same := QueryPremises.arguments_sound (ordered q List.mem_cons_self)
      (data _ (List.mem_of_getElem? atIndex)) matched
      (extends_trans (fun _ _ f => mergeBindings_subsumed_left merged f) nextUpper)
      (extends_trans (fun _ _ f => mergeBindings_subsumed_right merged f) nextUpper)
    exact .cons (same ▸ atIndex) (ih (fun a h => ordered a (List.mem_cons_of_mem _ h)) derived above)

/-- A satisfying substitution and a selected occurrence per premise reconstruct
an actual ordered source witness, extending all its prior bindings. -/
theorem source_of_selection {facts : List Fact} {w : Bindings} {qs : List Call} {indices : List Nat}
    (selected : Selects facts w qs indices) (shape : ∀ q ∈ qs, orderedList q.2 = true ∧ restNamesList q.2 = [])
    {seed : Bindings} (valued : BindingsValued seed (lookupOrFvar w)) {bound : List String} (covered : Covers seed bound) :
    ∃ e ∈ derive facts qs seed, e.indices = indices ∧ BindingsValued e.final (lookupOrFvar w) ∧
      Covers e.final (bound ++ qs.flatMap (fun q => namesList q.2)) := by
  induction selected generalizing seed bound with
  | nil => exact ⟨⟨[],[],seed⟩,List.mem_singleton_self _,rfl,valued,by simpa using covered⟩
  | @cons q i qs indices fact tail ih =>
    have here := shape q List.mem_cons_self
    obtain ⟨ext,matched,extVal⟩ := QueryPremises.arguments_complete w valued here.1 (by simp [here.2,Settled])
    obtain ⟨b,merged,bVal⟩ := mergeBindings_some_of_valued seed ext _ valued extVal
    have seedBelow : BindingsExtends seed b := fun _ _ f => mergeBindings_subsumed_left merged f
    have extBelow : BindingsExtends ext b := fun _ _ f => mergeBindings_subsumed_right merged f
    have cov : Covers b (bound ++ namesList q.2) := by
      intro name member
      rcases List.mem_append.mp member with before | added
      · exact covers_extends covered seedBelow name before
      · exact QueryPremises.arguments_binds here.1 matched seedBelow extBelow name added
    obtain ⟨e,derived,ids,eVal,eCov⟩ := ih (fun a h => shape a (List.mem_cons_of_mem _ h)) bVal cov
    refine ⟨extend i b e,List.mem_flatMap.mpr ⟨(i,b),choice_iff.mpr ⟨_,ext,fact,matched,merged⟩,
      List.mem_map.mpr ⟨e,derived,rfl⟩⟩,congrArg (i::·) ids,eVal,?_⟩
    simpa [extend,List.append_assoc] using eCov

end Mettapedia.GSLT.Compilation.IndexedQueryInstances
