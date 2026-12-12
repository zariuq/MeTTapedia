module

public import Mettapedia.GSLT.LanguageDef.StructuralPatternScope
public import Mettapedia.OSLF.MeTTaIL.RuleBinding

/-! # Transport of authored binding declarations at rule and premise sites

The structural symbol map preserves the shape of the binding syntax. These
laws concern the actual executable declaration checker and occurrence
argument reader, including sites under quantified and scoped premises.
Constructor injectivity is unnecessary for these address-based checks.
-/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredBindingTransport
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.GSLT.LanguageDef
variable (f : LanguageDefSymbolMap)

theorem quantified_map (n : ℕ) (p : Premise) :
    quantifiedBody? n (mapPremise f p) = (quantifiedBody? n p).map (mapPremise f) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => cases p <;> first | rfl | exact ih _

theorem site_map (r : RewriteRule) (s : RulePatternSite) :
    sitePattern? (mapRewriteRule f r) s = (sitePattern? r s).map (mapPattern f) := by
  cases s with
  | left | right => rfl
  | premise i n arg =>
    cases hi : r.premises[i]? with
    | none => simp [sitePattern?,mapRewriteRule,hi]
    | some p =>
      cases hq : quantifiedBody? n p with
      | none => simp [sitePattern?,mapRewriteRule,hi,quantified_map,hq]
      | some body =>
        cases body <;> simp [sitePattern?,mapRewriteRule,hi,quantified_map,hq,mapPremise] <;> split_ifs <;> rfl

theorem site_depth_map (r : RewriteRule) (s : RulePatternSite) :
    siteBinderDepth? (mapRewriteRule f r) s = siteBinderDepth? r s := by
  cases s with
  | left | right => rfl
  | premise i n arg =>
    cases hi : r.premises[i]? with
    | none => simp [siteBinderDepth?,mapRewriteRule,hi]
    | some p =>
      cases hq : quantifiedBody? n p with
      | none => simp [siteBinderDepth?,mapRewriteRule,hi,quantified_map,hq]
      | some body => cases body <;> simp [siteBinderDepth?,mapRewriteRule,hi,quantified_map,hq,mapPremise]

theorem occurrence_map (path : List ℕ) (p : Pattern) :
    occurrenceAt? (mapPattern f p) path = occurrenceAt? p path := by
  induction path generalizing p with
  | nil => cases p <;> rfl
  | cons i path ih =>
    cases p <;> simp only [mapPattern,mapPatternList_eq_map]
    all_goals first
      | (cases i with
        | zero => exact ih _
        | succ k => first | rfl | cases k <;> first | rfl | exact ih _)
      | (simp only [occurrenceAt?,List.getElem?_map,List.length_map,Option.bind_map,Function.comp_def,ih])

theorem depth_map (path : List ℕ) (p : Pattern) (depth : ℕ) :
    occurrenceDepthAt? (mapPattern f p) path depth = occurrenceDepthAt? p path depth := by
  induction path generalizing p depth with
  | nil => cases p <;> rfl
  | cons i path ih =>
    cases p <;> simp only [mapPattern,mapPatternList_eq_map]
    all_goals first
      | (cases i with
        | zero => exact ih _ _
        | succ k => first | rfl | cases k <;> first | rfl | exact ih _ _)
      | (simp only [occurrenceDepthAt?,List.getElem?_map,List.length_map,Option.bind_map,Function.comp_def,ih])

theorem declared_map (r : RewriteRule) (row : MetavariableOccurrence) :
    occurrenceDeclared (mapRewriteRule f r) (mapMetavariableOccurrence f row) = occurrenceDeclared r row := by
  simp only [occurrenceDeclared,mapMetavariableOccurrence,site_map,Option.bind_map,Function.comp_def,occurrence_map]

theorem local_depth_map (r : RewriteRule) (site : RulePatternSite) (path : List ℕ) :
    occurrenceDepthAtSite? (mapRewriteRule f r) site path = occurrenceDepthAtSite? r site path := by
  simp only [occurrenceDepthAtSite?,site_map,site_depth_map]
  cases sitePattern? r site <;> cases siteBinderDepth? r site <;> first | rfl | exact depth_map ..

theorem dependencies_map (s : RuleBindingSpec) (name : String) :
    dependencies? (mapRuleBindingSpec f s) name = (dependencies? s name).map (List.map (mapTypeExpr f)) := by
  simp only [dependencies?,mapRuleBindingSpec,List.filter_map,Function.comp_def]
  generalize hs : s.dependencies.filter (fun x => x.1 == name) = rows
  cases rows with
  | nil => rfl
  | cons r rs => cases rs <;> rfl

theorem arguments_map (r : RewriteRule) (s : RuleBindingSpec) (name : String) (site : RulePatternSite) (path : List ℕ) :
    arguments? (mapRewriteRule f r) (mapRuleBindingSpec f s) name site path =
      (arguments? r s name site path).map (List.map (mapPattern f)) := by
  simp only [arguments?,dependencies_map,bind,Option.bind]
  cases h : dependencies? s name with
  | none => rfl
  | some deps =>
    have dec := declared_map f r (⟨name,site,path,[]⟩ : MetavariableOccurrence)
    simp only [mapMetavariableOccurrence,List.map_nil] at dec
    simp only [Option.map_some,dec,mapRuleBindingSpec,List.filter_map,Function.comp_def]
    dsimp only [mapMetavariableOccurrence]
    by_cases ok : occurrenceDeclared r ⟨name,site,path,[]⟩
    · simp only [ok,guard,↓reduceIte,pure]
      generalize hrows : s.occurrences.filter (fun row => row.name == name && row.site == site && row.path == path) = rows
      cases rows with
      | nil => simp [List.isEmpty_map]
      | cons row rest =>
        cases rest with
        | nil =>
          simp only [List.map_cons,List.map_nil]
          change (if occurrenceDeclared (mapRewriteRule f r) (mapMetavariableOccurrence f row) && _ then _ else _) = _
          rw [declared_map]
          simp only [mapMetavariableOccurrence,List.length_map]
          split_ifs <;> rfl
        | cons => rfl
    · simp [ok]; rfl

/-- Every part of the executable occurrence/dependency check is invariant.
This includes rejected declarations and groundness at the actual local depth. -/
theorem admission_map (r : RewriteRule) (s : RuleBindingSpec) :
    admittedFor (mapRewriteRule f r) (mapRuleBindingSpec f s) = admittedFor r s := by
  simp only [admittedFor,mapRewriteRule,mapTypeContext,mapRuleBindingSpec,List.map_map,List.length_map,
    List.all_map,List.any_map,Function.comp_def]
  congr 1
  apply List.all_congr rfl
  intro row
  change (occurrenceDeclared (mapRewriteRule f r) (mapMetavariableOccurrence f row) && _) = _
  rw [declared_map]
  congr 1
  change (match dependencies? (mapRuleBindingSpec f s) row.name,
    occurrenceDepthAtSite? (mapRewriteRule f r) row.site row.path with
    | some ds, some d => (row.arguments.map (mapPattern f)).length == ds.length &&
      (row.arguments.map (mapPattern f)).all (fun a => a.isGroundAt d)
    | _,_ => false) = _
  rw [dependencies_map,local_depth_map]
  cases dependencies? s row.name <;> cases occurrenceDepthAtSite? r row.site row.path <;>
    simp [Function.comp_def,isGroundAt_mapPattern]

end Mettapedia.GSLT.Control.AuthoredBindingTransport
