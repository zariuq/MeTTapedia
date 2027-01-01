module

public import Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrenceReplacement
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSitesGenerator
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionPublication

/-! # Sorted, occurrence-local publication at a language-licensed site
The authored declaration determines the complete binder context and
expected sort at the selected part. The representation check inspects the
actual surrounding declaration frames: equal sort names need not mean
the same argument representation. The typed replacement is staged by the
ordinary addressed rule, with an independent write-grant check. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedMemberPublication
open Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.DerivedContexts
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites
open Mettapedia.GSLT.LanguageDef.WellSorted Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt childAt children withChildAt plug)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RulePositions Publication RuleDomains

theorem zipper_reads (ctx : OneHoleContext) (old : Pattern) :
    subtermAt (ctx.fill old) (contextAddress ctx) = some old := by
  induction ctx <;> simp_all [OneHoleContext.fill,contextAddress,subtermAt,childAt,children]

theorem zipper_writes (ctx : OneHoleContext) (old new_ : Pattern) :
    plug (ctx.fill old) (contextAddress ctx) new_ = some (ctx.fill new_) := by
  induction ctx <;> simp_all [OneHoleContext.fill,contextAddress,plug,childAt,children,withChildAt]

structure Candidate where
  site : SiteData
  next : Pattern
  deriving DecidableEq

def allowed (lang : LanguageDef.Source) (free : FreeTypeContext) (site : SiteData) (p : Pattern) :=
  isObjectPattern p && checkHasType lang free site.focusBound p site.focusType &&
    site.acceptsReplacementRepresentation lang p

def discover (lang : LanguageDef.Source) (free : FreeTypeContext) (perm : OperationalPermissions)
    (bound : List TypeExpr) (sort : TypeExpr) (host : Pattern) (rule : Pattern → List Pattern) : List Candidate :=
  (generate lang free perm bound sort host).flatMap fun site =>
    ((rule site.focus).filter (allowed lang free site)).map (fun p => ⟨site,p⟩)

theorem discover_exact (lang : LanguageDef.Source) (free : FreeTypeContext) (perm : OperationalPermissions)
    (bound : List TypeExpr) (sort : TypeExpr) (host : Pattern) (rule : Pattern → List Pattern) (site : SiteData) (p : Pattern) :
    ⟨site,p⟩ ∈ discover lang free perm bound sort host rule ↔
      Licensed lang free perm bound sort host site ∧ p ∈ rule site.focus ∧ isObjectPattern p = true ∧
        HasType lang free site.focusBound p site.focusType ∧ site.acceptsReplacementRepresentation lang p = true := by
  constructor
  · intro h
    obtain ⟨site',valid,found⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,e⟩ := List.mem_map.mp found
    cases e
    obtain ⟨permitted,checked⟩ := List.mem_filter.mp hq
    simp only [allowed,Bool.and_eq_true] at checked
    exact ⟨(generate_spec ..).mp valid,permitted,checked.1.1,checkHasType_sound checked.1.2,checked.2⟩
  · rintro ⟨valid,permitted,obj,typed,repr⟩
    exact List.mem_flatMap.mpr ⟨site,(generate_spec ..).mpr valid,List.mem_map.mpr ⟨p,List.mem_filter.mpr
      ⟨permitted,by simp [allowed,obj,checkHasType_complete_of_object typed obj,repr]⟩,rfl⟩⟩

theorem publish {lang : LanguageDef.Source} {free : FreeTypeContext} {perm : OperationalPermissions}
    {bound : List TypeExpr} {sort : TypeExpr} {host : Pattern} {site : SiteData} {value : Pattern}
    {rule : Pattern → List Pattern} (picked : Candidate.mk site value ∈ discover lang free perm bound sort host rule)
    {O : Type} [DecidableEq O] (s : Store O) (loc : O) (active : loc ∈ s.live) (input : s.label loc = wire host)
    (k : EquationStore Tree) (valid : ClosedValues.ground.Models (a := ()) (b := ()) () k) (auth : Write O → Bool) :
    HasType lang free bound (site.context.fill value) sort ∧
      ∃ path, CollectionWire.resolve host site.address = some path ∧
        (auth (.put (loc,path) (wire value)) = true →
          Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program rule)) ClosedValues.ground
            ⟨(),k,s.live,s.label⟩
            ⟨(),k++[(wire site.focus,wire site.focus)],s.live,Function.update s.label loc (wire (site.context.fill value))⟩ auth) := by
  obtain ⟨licensed,hit,_,typed,repr⟩ := (discover_exact ..).mp picked
  have look : subtermAt host site.address = some site.focus := by
    rw [licensed.address_eq,← licensed.source_eq]; exact zipper_reads ..
  have change : plug host site.address value = some (site.context.fill value) := by
    rw [licensed.address_eq,← licensed.source_eq]; exact zipper_writes ..
  obtain ⟨path,route,physical⟩ := CollectionWire.read_exact look
  exact ⟨licensed.replace_checked value repr typed,path,route,fun grant =>
    CollectionPublication.put s k auth rule _ _ hit (loc,path) _ valid active (input ▸ physical)
      (input ▸ CollectionWire.put_exact site.address value route change) grant⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TypedMemberPublication
