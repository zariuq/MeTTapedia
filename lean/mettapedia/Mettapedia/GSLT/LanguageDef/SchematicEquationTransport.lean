module

public import Mettapedia.GSLT.LanguageDef.SchematicSolutionTransport

/-!
# Transporting a conditional equation instance

The raw, computed and simultaneous readings of an orientation are
decided by its own declaration. The conditional case maps the chosen
proof of each hypothesis, even if a hypothesis introduces a parameter
that was absent from the matched side.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep RuleBinding EquationClosure ScopedEquationExecution
open ScopedMatchingMaps
open StructuralRenamingSemantics (mapBindings captureDepth_mapPattern)
open CaptureScope (CaptureAlike)
open SymbolMapPlaces (inPlaceDepth_mapPattern stepDepth_mapPremise readsRaw_mapEquation)
open ScopedRuleMatching (Assignment bodies reduct?)

variable {s : LanguageDefSymbolMap} {a b : RewriteRule}

theorem sites_congr {x y : Pattern} (same : CaptureAlike x y) (ps : List Premise) :
    CaptureAlike (Inputs.schematic.sitesOf x ps) (Inputs.schematic.sitesOf y ps) := by
  let fold (seen : List Pattern) (p : Premise) := seen ++ Inputs.inputSites p ++ premiseSites seen p
  have every (qs : List Premise) (extra : List Pattern) :
      CaptureAlike (.apply "" (qs.foldl fold (x::extra))) (.apply "" (qs.foldl fold (y::extra))) := by
    have head : CaptureAlike (.apply "" (x::extra)) (.apply "" (y::extra)) := by
      intro name
      simp only [captureDepth,captureDepthList,same name]
    induction qs generalizing extra with
    | nil => exact head
    | cons p qs ih =>
      have sameSites : premiseSites (x::extra) p = premiseSites (y::extra) p := by
        have eq : stepDepth (.apply "" (x::extra)) p = stepDepth (.apply "" (y::extra)) p := by
          simpa using stepDepth_mapPremise LanguageDefSymbolMap.id head p
        cases p <;> simp only [premiseSites,eq]
      simp only [List.foldl_cons,fold,sameSites,List.cons_append]
      apply ih
      intro name
      simp only [captureDepth,captureDepthList,same name]
  exact every ps []

theorem Image.guardFrame (m : Image s a b) (spec : RuleBindingSpec) :
    Frames s (EquationClosure.guardFrame .schematic a spec)
      (EquationClosure.guardFrame .schematic b (mapRuleBindingSpec s spec)) := by
  refine ⟨?_,.some m spec _ _ _ _,rfl⟩
  let params := spec.dependencies.map fun v => Pattern.multiLambda v.2.length [] (.fvar v.1)
  simp only [EquationClosure.guardFrame,m.premises]
  have site := sitesOf s (.apply "" params) a.premises
  intro x
  refine Eq.trans ?_ (site x)
  apply sites_congr
  intro name
  simp only [captureDepth,params,mapPattern,mapPatternList_eq_map,mapRuleBindingSpec,
    List.map_map,Function.comp_def,List.length_map]

theorem Image.raw (m : Image s a b) (x : Pattern) :
    Included s (ordinary .schematic a.left x) (ordinary .schematic b.left (mapPattern s x)) := by
  simp only [ordinary,m.left]
  apply term (agrees s)
  intro x path d y z
  simp only [Inputs.atBinding,captureDepth_mapPattern]
  exact move s

theorem Image.reduct (m : Image s a b) (spec : RuleBindingSpec) (d : Nat) (as : Assignment) :
    Supports (mapPattern s) (reduct? a spec d as)
      (reduct? b (mapRuleBindingSpec s spec) d (mapAssignment s as)) := by
  unfold reduct? ScopedRuleMatching.instantiateAt?
  rw [m.right]
  exact fun _ => instantiate_map s m.toRuleMaps spec d .right _ [] 0 as _

variable {env other : Engine.RelationEnv} {l k : Syntax.LanguageDef.Source}
  (f : Rules s env other l k) {T U : Theory}

include f in
theorem Rules.enabled (le : Maps s T U) {e dir depth x y}
    (ok : Instance .schematic env l T e dir depth x y) :
    Instance .schematic other k U (mapEquation s e) dir depth (mapPattern s x) (mapPattern s y) := by
  let m := oriented s e dir
  unfold Instance at ok ⊢
  dsimp only at ok ⊢
  rw [readsRaw_mapEquation]
  split at ok
  next raw =>
    rw [ite_eq_left raw]
    obtain ⟨_,bs,hit,ds,result,valid,out⟩ := ok
    have guard := f.ports le m.start ds valid
    rw [← m.premises] at guard
    refine ⟨rfl,_,(m.raw x).mem hit,_,_,guard,?_⟩
    rw [m.left,m.right,m.premises]
    exact applyMoved s (sitesOf s _ _) _ _ _ out
  next nonraw =>
    rw [ite_eq_right nonraw,m.needs,isWellScopedAt_mapPattern,isWellScopedAt_mapPattern]
    split at ok
    next computed =>
      rw [ite_eq_left computed]
      obtain ⟨src,dst,bs,hit,ds,result,valid,out⟩ := ok
      have guard := f.ports le m.start ds valid
      rw [← m.premises] at guard
      exact ⟨src,dst,_,(m.matchLeft x).mem hit,_,_,guard,m.result f.reserved result out⟩
    next independent =>
      rw [ite_eq_right independent]
      obtain ⟨spec,decl,allowed,src,dst,as,hit,actual,guard,out⟩ := ok
      refine ⟨mapRuleBindingSpec s spec, by rw [m.bindings,decl]; rfl,
        admittedFor_map s m.toRuleMaps spec allowed,src,dst,_,
        Simultaneous.capture spec m hit,_,?_,m.reduct spec depth actual out⟩
      rw [m.premises,List.isEmpty_map]
      split at guard
      next empty => rw [ite_eq_left empty,guard]
      next nonempty =>
        rw [ite_eq_right nonempty]
        obtain ⟨ds,result,valid,write⟩ := guard
        have mapped := f.ports le (m.guardFrame spec) ds valid
        simp only [arguments,Simultaneous.bodies_map] at mapped
        exact ⟨_,_,mapped,Simultaneous.extend spec s depth as result write⟩

#print axioms Rules.enabled

end Mettapedia.GSLT.LanguageDef.SchematicTransport
