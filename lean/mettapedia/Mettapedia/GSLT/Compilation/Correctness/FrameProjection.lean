module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedMatches

/-!
# Projection at a premise boundary

Binding sites grow as the premise list is read. In particular, a name
first supplied in a request and a name local to a collection member
do not live at the same depth. Project the whole frame, including its
position in the enclosing rule and its nested quantifiers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.BinderProjection

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep RuleBinding
open Pattern (eraseBinderMetadata)
open MatchProjection (project entry)
open DeclaredInstantiation (firstOccurrence?)

def address (a : Address) : Address := {a with rule := rule a.rule, spec := spec a.spec}
def frame (f : Frame) : Frame :=
  ⟨f.sites.eraseBinderMetadata,f.address.map address,f.depth⟩

@[simp] theorem look (bs : Bindings) (x : String) :
    (project bs).lookup x = (bs.lookup x).map eraseBinderMetadata := by
  simp only [Bindings.lookup,MatchProjection.find,Option.map_map]
  rfl

theorem inPlace (s p : Pattern) :
    inPlaceDepth s.eraseBinderMetadata p.eraseBinderMetadata = inPlaceDepth s p := by
  cases p <;> simp only [eraseBinderMetadata,inPlaceDepth,capture]

theorem depth (s : Pattern) (p : Premise) :
    stepDepth s.eraseBinderMetadata p.eraseBinderMetadata = stepDepth s p := by
  cases p <;> simp only [Premise.eraseBinderMetadata,stepDepth,inPlace]

theorem applied (a : Address) : (address a).appliedSource = a.appliedSource := by
  simp only [Address.appliedSource,address,spec,List.any_map,Function.comp_def,useAt]

theorem level (f : Frame) (p : Premise) :
    Inputs.schematic.level (frame f) p.eraseBinderMetadata = Inputs.schematic.level f p := by
  have flag : (frame f).address.any Address.appliedSource = f.address.any Address.appliedSource := by
    simp only [frame,Option.any_map,applied]
  simp only [Inputs.level,flag]
  have atDepth : (frame f).depth = f.depth := rfl
  have atSites : (frame f).sites = f.sites.eraseBinderMetadata := rfl
  simp only [atSites,atDepth,depth]
  cases p <;> rfl

theorem requests (p : Premise) :
    Inputs.inputSites p.eraseBinderMetadata = (Inputs.inputSites p).map eraseBinderMetadata := by
  cases p <;> simp [Inputs.inputSites,stepEndpoints,Premise.eraseBinderMetadata,
    List.map_map,Function.comp_def,eraseBinderMetadata]

theorem replies (ps : List Pattern) (p : Premise) :
    premiseSites (ps.map eraseBinderMetadata) p.eraseBinderMetadata =
      (premiseSites ps p).map eraseBinderMetadata := by
  cases p <;> simp only [premiseSites,Premise.eraseBinderMetadata,List.map_cons,List.map_nil,
    eraseBinderMetadata,stepDepth]
  all_goals
    rw [← Pattern.eraseBinderMetadataList_eq_map]
    exact congrArg (fun d => [Pattern.multiLambda d [] _]) (by
      first | exact inPlace (.apply "" ps) _ | exact congrArg (max _) (inPlace (.apply "" ps) _))

theorem allSites (mode : Inputs) (s : Pattern) (ps : List Premise) :
    mode.sitesOf s.eraseBinderMetadata (ps.map Premise.eraseBinderMetadata) =
      (mode.sitesOf s ps).eraseBinderMetadata := by
  have commute (g : List Pattern → Premise → List Pattern)
      (step : ∀ seen p, g (seen.map eraseBinderMetadata) p.eraseBinderMetadata =
        (g seen p).map eraseBinderMetadata) (seen : List Pattern) :
      (ps.map Premise.eraseBinderMetadata).foldl g (seen.map eraseBinderMetadata) =
        (ps.foldl g seen).map eraseBinderMetadata := by
    induction ps generalizing seen with
    | nil => rfl
    | cons p ps ih => rw [List.map_cons,List.foldl_cons,step,List.foldl_cons,ih]
  cases mode <;> simp only [Inputs.sitesOf,captureSitesOf,eraseBinderMetadata,
    Pattern.eraseBinderMetadataList_eq_map]
  all_goals
    congr 1
    apply commute _ _ [s]
    intro seen p
    simp only [requests,replies,List.map_append]

theorem hasUse (b : RuleBindingSpec) (x : String) :
    hasPremiseUse (spec b) x = hasPremiseUse b x := by
  simp only [hasPremiseUse,spec,List.any_map,Function.comp_def,useAt]

theorem dependencies (r : RewriteRule) :
    dependencySites (rule r) = (dependencySites r).map eraseBinderMetadata := by
  have decl : (rule r).bindings = r.bindings.map spec := rfl
  have left : (rule r).left = r.left.eraseBinderMetadata := rfl
  have empty : (rule r).premises.isEmpty = r.premises.isEmpty := by
    simp [rule,RewriteRule.eraseBinderMetadata]
  simp only [dependencySites,empty,left,decl]
  split
  · rfl
  cases r.bindings with
  | none => rfl
  | some b =>
    simp only [Option.map_some,hasUse,first,List.map_filterMap]
    apply List.filterMap_congr
    rintro ⟨x,ds⟩ _
    dsimp only [spec]
    split <;> rfl

theorem sites (r : RewriteRule) :
    Inputs.schematic.sites (rule r) = (Inputs.schematic.sites r).eraseBinderMetadata := by
  have left : (rule r).left = r.left.eraseBinderMetadata := rfl
  have ps : (rule r).premises = r.premises.map Premise.eraseBinderMetadata := rfl
  simp only [Inputs.sites,dependencies,ps,left,allSites]
  cases dependencySites r <;> simp only [List.map_nil,List.map_cons,eraseBinderMetadata,
    Pattern.eraseBinderMetadataList_eq_map,List.map_append]

theorem start (r : RewriteRule) :
    Inputs.schematic.start (rule r) = frame (Inputs.schematic.start r) := by
  obtain ⟨nm,ctx,ps,l,r,b⟩ := r
  cases b <;> simp only [Inputs.start,sites,frame]
  · rfl
  · simp only [Address.start,rule,RewriteRule.eraseBinderMetadata,List.isEmpty_map,
      Option.map_some,spec,List.any_map,Function.comp_def,useAt]
    split_ifs <;> rfl

theorem advance (f : Frame) :
    Inputs.schematic.next (frame f) = frame (Inputs.schematic.next f) := by
  simp only [Inputs.next,frame,Option.map_map]
  rfl

theorem member (f : Frame) (xs x : String) (p : Premise) :
    Inputs.schematic.localSites (frame f) xs x p.eraseBinderMetadata =
      frame (Inputs.schematic.localSites f xs x p) := by
  have here : bodySites f.sites.eraseBinderMetadata xs x = (bodySites f.sites xs x).eraseBinderMetadata := by
    simp [bodySites,eraseBinderMetadata]
  simp only [Inputs.localSites,frame,here,capture,requests,Option.map_map]
  congr 1
  · simp only [eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,List.map_cons,List.map_append]
    split
    · have h := replies [bodySites f.sites xs x] p
      rw [List.map_singleton] at h
      rw [h]
    · cases p <;> simp only [Premise.eraseBinderMetadata,List.map_map,Function.comp_def,
        eraseBinderMetadata,inPlace,List.map_nil,List.map_cons]

#print axioms start
#print axioms member

end Mettapedia.GSLT.Compilation.Correctness.BinderProjection
