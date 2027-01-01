module

public import Mettapedia.GSLT.Compilation.EvaluationLocalStrategyTransport
public import Mettapedia.GSLT.Control.NamedStrategyFieldTransport

/-! # Public result under per-constructor field permutations -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open LanguageDef.ModuleSource (Module Document ApplicationPolicy elaborate UniqueStrategy select_iff)
open Control.AuthoredEvaluation.Named (Block FieldLayout rebind Means resolve_iff_means)
open Mettapedia.OSLF.MeTTaIL.Syntax

/-- The selected named directive may be reused at another theory or module
whose constructors permute their fields. The algorithm recovers the target
ordinals without assuming that either side has the same physical addresses.
For every possible target program this theorem gives exact readback. -/
theorem local_field_transport {lib lib' : ModuleProgram.Library} {d d' : Document} {p : Compiled} {key : String}
    {which which' : Option String} {policy policy' : ApplicationPolicy} {src dst : Module} {l' : LanguageDef.Source} {b : Block}
    (source : compileLocal lib d key which policy = .ok p)
    (entry : d.atTheory which = some src) (entry' : d'.atTheory which' = some dst)
    (pick : UniqueStrategy (Control.StrategyRoles.forRole p.machine.language .evaluation d.strategies) (entryName src) key (.named b))
    (pick' : UniqueStrategy (Control.StrategyRoles.forRole l' .evaluation d'.strategies) (entryName dst) key (.named {b with theoryName := entryName dst}))
    (load : elaborate lib' dst policy' = .ok l')
    (values : ∀ v ∈ b.values, FieldLayout p.machine.language l' v.1)
    (fields : ∀ r ∈ b.sequences, FieldLayout p.machine.language l' r.1) :
    ∃ t, rebind p.machine.language l' p.machine.spec = some t ∧
      (∀ q : Compiled, compileLocal lib' d' key which' policy' = .ok q ↔
        q.machine.language = l' ∧ q.machine.spec = t) ∧
      ((∃ q, compileLocal lib' d' key which' policy' = .ok q) ↔
        Control.AuthoredEvaluation.RecursiveSearch.Family l' t ∧ Covered (EvaluationAuthoredScopedRule.effective l')) := by
  obtain ⟨src',block,found,one,_,meaning⟩ := (local_iff ..).mp source
  obtain rfl : src' = src := Option.some.inj (found.symm.trans entry)
  obtain rfl : block = .named b := Except.ok.inj (((select_iff ..).mpr one).symm.trans ((select_iff ..).mpr pick))
  obtain ⟨t,moved,decl⟩ := Control.AuthoredEvaluation.Named.rebind_named meaning.2 values fields
  have target : Means (entryName dst) l' (.named {b with theoryName := entryName dst}) t := ⟨rfl,decl⟩
  have exactBuild (q : Compiled) : compileLocal lib' d' key which' policy' = .ok q ↔ q.machine.language = l' ∧ q.machine.spec = t := by
    constructor
    · intro compiled
      obtain ⟨dst',other,selected,unique,guest,actual⟩ := (local_iff ..).mp compiled
      obtain rfl : dst' = dst := Option.some.inj (selected.symm.trans entry')
      have eq := Except.ok.inj (guest.symm.trans load)
      rw [eq] at unique
      obtain rfl : other = _ := Except.ok.inj (((select_iff ..).mpr unique).symm.trans ((select_iff ..).mpr pick'))
      rw [eq] at actual
      exact ⟨eq,Except.ok.inj (((resolve_iff_means ..).mpr actual).symm.trans ((resolve_iff_means ..).mpr target))⟩
    · rintro ⟨language,control⟩
      exact (local_iff ..).mpr ⟨dst,_,entry',by rw [language]; exact pick',language ▸ load,by simpa [language,control] using target⟩
  refine ⟨t,moved,exactBuild,?_⟩
  constructor
  · rintro ⟨q,produced⟩
    obtain ⟨language,control⟩ := (exactBuild q).mp produced
    exact ⟨language ▸ control ▸ q.machine.allowed,language ▸ (table_iff _).mp ⟨q.rows,q.sourceRows⟩⟩
  · rintro ⟨allowed,covered⟩
    obtain ⟨rows,built⟩ := (table_iff _).mpr covered
    let q : Compiled := ⟨⟨l',t,allowed⟩,rows,built⟩
    exact ⟨q,(exactBuild q).mpr ⟨rfl,rfl⟩⟩

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
