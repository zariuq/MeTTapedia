module

public import Mettapedia.GSLT.LanguageDef.SchematicOccurrenceTransport

/-!
# Transport of frames, including local quantifiers

The internal marker for a list of binding places is not an object
constructor. Frames are therefore compared by the capture depth of
each unknown. The encoded marker needs no entry in a language map.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep RuleBinding DeclaredInstantiation
open CaptureScope (CaptureAlike)
open SymbolMapPlaces (inPlaceDepth_mapPattern stepDepth_mapPremise captureDepthList_map premiseSites_map)

variable (s : LanguageDefSymbolMap)

theorem inputSites (p : Premise) :
    Inputs.inputSites (mapPremise s p) = (Inputs.inputSites p).map (mapPattern s) := by
  cases p <;> simp [Inputs.inputSites,stepEndpoints,mapPremise,names,List.map_map,Function.comp_def,mapPattern]

theorem sitesOf (x : Pattern) (ps : List Premise) :
    CaptureAlike (Inputs.schematic.sitesOf (mapPattern s x) (ps.map (mapPremise s)))
      (Inputs.schematic.sitesOf x ps) := by
  have folded : ∀ (ps : List Premise) (seen : List Pattern),
      (ps.map (mapPremise s)).foldl
        (fun acc p => acc ++ Inputs.inputSites p ++ premiseSites acc p) (seen.map (mapPattern s)) =
      (ps.foldl (fun acc p => acc ++ Inputs.inputSites p ++ premiseSites acc p) seen).map
        (mapPattern s) := by
    intro qs
    induction qs with
    | nil => intro seen; rfl
    | cons h t ih =>
      intro seen
      simp only [List.map_cons,List.foldl_cons,premiseSites_map,inputSites,← List.map_append]
      exact ih _
  intro name
  simp only [Inputs.sitesOf,captureDepth]
  rw [show [mapPattern s x] = [x].map (mapPattern s) from rfl,folded,captureDepthList_map]

theorem premiseUse (spec : RuleBindingSpec) (x : String) :
    hasPremiseUse (mapRuleBindingSpec s spec) x = hasPremiseUse spec x := by
  simp [hasPremiseUse,mapRuleBindingSpec,mapMetavariableOccurrence,List.any_map,Function.comp_def]

/-- Every part of an address apart from the two declarations is structural. -/
inductive Addresses : Option Address → Option Address → Prop
  | none : Addresses none none
  | some {a b : RewriteRule} (m : Image s a b) (spec : RuleBindingSpec)
      (i k : Nat) (xs : List String) (place : BindingPlace) :
      Addresses (.some ⟨a,spec,i,k,xs,place⟩) (.some ⟨b,mapRuleBindingSpec s spec,i,k,xs,place⟩)

structure Frames (f g : Frame) : Prop where
  sites : CaptureAlike g.sites f.sites
  address : Addresses s f.address g.address
  depth : g.depth = f.depth

variable {s} {a b : RewriteRule} {f g : Frame}

theorem Image.dependency (m : Image s a b) : dependencySites b = dependencySites a := by
  unfold dependencySites
  rw [m.premises,m.bindings,m.left]
  simp only [List.isEmpty_map]
  cases a.bindings with
  | none => rfl
  | some spec =>
    simp only [Option.map_some,premiseUse,first]
    congr 1
    simp only [mapRuleBindingSpec,List.filterMap_map,Function.comp_def,List.length_map]

theorem Image.captures (m : Image s a b) :
    CaptureAlike (Inputs.schematic.sites b) (Inputs.schematic.sites a) := by
  unfold Inputs.sites
  rw [m.dependency,m.left,m.premises]
  have same := sitesOf s a.left a.premises
  cases dependencySites a with
  | nil => exact same
  | cons h t =>
    intro x
    simp only [captureDepth]
    generalize h :: t = xs
    induction xs with
    | nil => simp only [List.nil_append,captureDepthList,same _]
    | cons h t ih => simp only [List.cons_append,captureDepthList,ih]

theorem Image.start (m : Image s a b) :
    Frames s (Inputs.schematic.start a) (Inputs.schematic.start b) := by
  refine ⟨m.captures,?_,rfl⟩
  change Addresses s (Address.start a) (Address.start b)
  unfold Address.start
  rw [m.bindings,m.premises]
  cases a.bindings with
  | none => exact .none
  | some spec =>
    simp only [Option.map_some,List.isEmpty_map,mapRuleBindingSpec,
      List.any_map,Function.comp_def,mapMetavariableOccurrence]
    split_ifs
    all_goals first | exact .none | exact .some m spec _ _ _ _

theorem Addresses.next {p q} (m : Addresses s p q) :
    Addresses s (p.map Address.next) (q.map Address.next) := by
  cases m with
  | none => exact .none
  | some r b _ _ _ _ => exact .some r b _ _ _ _

theorem Addresses.under {p q} (m : Addresses s p q) (x : String) :
    Addresses s (p.map (Address.under x)) (q.map (Address.under x)) := by
  cases m with
  | none => exact .none
  | some r b _ _ _ _ => exact .some r b _ _ _ _

theorem Addresses.applied {a b} (m : Addresses s a b) :
    b.any Address.appliedSource = a.any Address.appliedSource := by
  cases m with
  | none => rfl
  | some =>
    simp only [Option.any_some,Address.appliedSource,mapRuleBindingSpec,List.any_map,
      Function.comp_def,mapMetavariableOccurrence]

theorem Frames.next (m : Frames s f g) :
    Frames s (Inputs.schematic.next f) (Inputs.schematic.next g) :=
  ⟨m.sites,m.address.next,m.depth⟩

theorem Frames.level (m : Frames s f g) (p : Premise) :
    Inputs.schematic.level g (mapPremise s p) = Inputs.schematic.level f p := by
  simp only [Inputs.level,m.address.applied,m.depth,stepDepth_mapPremise s m.sites]
  cases p <;> simp only [mapPremise,List.length_map]

theorem Frames.body (m : Frames s f g) (xs x : String) :
    CaptureAlike (bodySites g.sites xs x) (bodySites f.sites xs x) := by
  intro name
  simp only [bodySites,m.sites _,captureDepth,captureDepthList]

theorem Frames.localSites (m : Frames s f g) (xs x : String) (p : Premise) :
    Frames s (Inputs.schematic.localSites f xs x p)
      (Inputs.schematic.localSites g xs x (mapPremise s p)) := by
  refine ⟨?_,?_,?_⟩
  · have alike := m.body xs x
    have sent : CaptureAlike (.apply "" [bodySites g.sites xs x])
        (.apply "" [bodySites f.sites xs x]) := by
      intro name
      simp only [captureDepth,captureDepthList,alike _]
    have answers : premiseSites [bodySites g.sites xs x] (mapPremise s p) =
        (premiseSites [bodySites f.sites xs x] p).map (mapPattern s) := by
      have step := stepDepth_mapPremise s sent p
      cases p <;> simp only [mapPremise] at step <;> simp [premiseSites,mapPremise,mapPattern,step]
    intro name
    simp only [Inputs.localSites,m.depth,m.sites _,inputSites,captureDepth,captureDepthList,alike _]
    generalize max f.depth ((captureDepth xs 0 f.sites).getD 0) = d
    by_cases zero : d = 0
    · simp only [ite_eq_left zero,answers,← List.map_append,captureDepthList_map]
    · have extra (xs : List Pattern) :
          (xs.map (mapPattern s)).map (Pattern.multiLambda d []) =
            (xs.map (Pattern.multiLambda d [])).map (mapPattern s) := by
          simp only [List.map_map,Function.comp_def,mapPattern]
      have after (l : List Pattern) (n : Nat) (v : Pattern) :
          l.map (mapPattern s) ++ [Pattern.multiLambda n [] (mapPattern s v)] =
          (l ++ [Pattern.multiLambda n [] v]).map (mapPattern s) := by
        simp only [List.map_append,List.map_cons,List.map_nil,mapPattern]
      cases p <;> simp only [ite_eq_right zero,mapPremise,inPlaceDepth_mapPattern s alike,
        List.length_map,extra, List.append_nil]
      all_goals simp only [after,← List.map_append,captureDepthList_map]
  · exact m.address.under x
  · simp only [Inputs.localSites,m.depth,m.sites _]

#print axioms Image.start
#print axioms Frames.localSites

end Mettapedia.GSLT.LanguageDef.SchematicTransport
