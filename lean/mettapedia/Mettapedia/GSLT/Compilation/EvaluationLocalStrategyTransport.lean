module

public import Mettapedia.GSLT.Compilation.EvaluationStrategyNames

/-! # Transporting a selected declaration to an imported theory -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open LanguageDef.ModuleSource (Module Document ApplicationPolicy elaborate UniqueStrategy selectStrategy select_iff)
open Control.AuthoredEvaluation.Named (StrategyBlock Means resolve_iff_means)
open Control.AuthoredEvaluation.Named.StrategyBlock (renameTheory)
open Mettapedia.OSLF.MeTTaIL.Syntax
open EvaluationAuthoredScopedRule (effective)
open Control.StrategyRoles (classify forRole)

/-- The selected source declaration determines the control at the destination.
The destination may have its own rules and correlations among outcomes. -/
private theorem transported_choice {p : Compiled} {lib : ModuleProgram.Library} {d d' : Document}
    {key : String} {which : Option String} {policy : ApplicationPolicy} {src : Module} {target : String}
    {l' : LanguageDef.Source} {f : String → String}
    (source : compileLocal lib d key which policy = .ok p) (selected : d.atTheory which = some src)
    (targetName : target = f (entryName src)) (decls : d'.strategies = d.strategies.map (renameTheory f))
    (safe : ReflectsKey f d.strategies (entryName src) key) (grammar : l'.terms = p.machine.language.terms)
    (roles : ∀ b ∈ d.strategies, classify l' b = classify p.machine.language b) :
    ∃ b, UniqueStrategy (forRole l' .evaluation d'.strategies) target key b ∧ Means target l' b p.machine.spec := by
  obtain ⟨entry,b,assigned,unique,_,meaning⟩ := (local_iff ..).mp source
  obtain rfl : entry = src := Option.some.inj (assigned.symm.trans selected)
  have pick := (select_iff ..).mpr unique
  obtain ⟨_,targetEq,_,_⟩ := unique
  refine ⟨renameTheory f b, (select_iff ..).mp ?_,(resolve_iff_means ..).mp ?_⟩
  · have retained : ReflectsKey f (forRole p.machine.language .evaluation d.strategies)
        (entryName entry) key :=
      fun x h => safe x (List.mem_filter.mp h).1
    rw [decls,targetName,Control.StrategyRoles.rename _ _ _ f roles,select_rename retained,pick]
    rfl
  · have read := (resolve_iff_means ..).mpr meaning
    rw [targetName,←targetEq,resolve_renamed grammar]
    simpa [targetEq] using read

/-- Under a key-reflecting namespace change preserving roles and grammar rows, every
success of the destination compiler inherits the source evaluation strategy.
Admission of the destination theory and its physical rows remains explicit. -/
theorem qualified_build_iff {p q : Compiled} {lib lib' : ModuleProgram.Library} {d d' : Document}
    {key : String} {which which' : Option String} {policy policy' : ApplicationPolicy}
    {src dst : Module} {l' : LanguageDef.Source} {f : String → String}
    (source : compileLocal lib d key which policy = .ok p)
    (selected : d.atTheory which = some src) (selected' : d'.atTheory which' = some dst)
    (load : elaborate lib' dst policy' = .ok l') (targetName : entryName dst = f (entryName src))
    (decls : d'.strategies = d.strategies.map (renameTheory f))
    (safe : ReflectsKey f d.strategies (entryName src) key) (grammar : l'.terms = p.machine.language.terms)
    (roles : ∀ b ∈ d.strategies, classify l' b = classify p.machine.language b) :
    compileLocal lib' d' key which' policy' = .ok q ↔ q.machine.language = l' ∧ q.machine.spec = p.machine.spec := by
  obtain ⟨b,one,old⟩ := transported_choice source selected targetName decls safe grammar roles
  constructor
  · intro new
    obtain ⟨dst',other,entry,unique,guest,now⟩ := (local_iff ..).mp new
    obtain rfl : dst' = dst := Option.some.inj (entry.symm.trans selected')
    have same := Except.ok.inj (guest.symm.trans load)
    rw [same] at unique
    obtain rfl : other = b := Except.ok.inj (((select_iff ..).mpr unique).symm.trans ((select_iff ..).mpr one))
    refine ⟨same,?_⟩
    rw [same] at now
    exact Except.ok.inj (((resolve_iff_means ..).mpr now).symm.trans ((resolve_iff_means ..).mpr old))
  · rintro ⟨lang,spec⟩
    exact (local_iff ..).mpr ⟨dst,b,selected',by rw [lang]; exact one,lang ▸ load,by simpa [lang,spec] using old⟩

/-- Coverage for a transported selection is exactly the destination's
independent admissibility and placement class for the inherited strategy. -/
theorem qualified_coverage {p : Compiled} {lib lib' : ModuleProgram.Library} {d d' : Document}
    {key : String} {which which' : Option String} {policy policy' : ApplicationPolicy}
    {src dst : Module} {l' : LanguageDef.Source} {f : String → String}
    (source : compileLocal lib d key which policy = .ok p)
    (selected : d.atTheory which = some src) (selected' : d'.atTheory which' = some dst)
    (load : elaborate lib' dst policy' = .ok l') (targetName : entryName dst = f (entryName src))
    (decls : d'.strategies = d.strategies.map (renameTheory f))
    (safe : ReflectsKey f d.strategies (entryName src) key) (grammar : l'.terms = p.machine.language.terms)
    (roles : ∀ b ∈ d.strategies, classify l' b = classify p.machine.language b) :
    (∃ q, compileLocal lib' d' key which' policy' = .ok q) ↔
      Control.AuthoredEvaluation.RecursiveSearch.Family l' p.machine.spec ∧ Covered (effective l') := by
  constructor
  · rintro ⟨q,produced⟩
    obtain ⟨lang,spec⟩ := (qualified_build_iff source selected selected' load targetName decls safe grammar roles).mp produced
    exact ⟨lang ▸ spec ▸ q.machine.allowed,lang ▸ (table_iff _).mp ⟨q.rows,q.sourceRows⟩⟩
  · rintro ⟨allowed,covered⟩
    obtain ⟨rows,ready⟩ := (table_iff _).mpr covered
    let program : Compiled := ⟨⟨l',p.machine.spec,allowed⟩,rows,ready⟩
    exact ⟨program,(qualified_build_iff source selected selected' load targetName decls safe grammar roles).mpr ⟨rfl,rfl⟩⟩

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
