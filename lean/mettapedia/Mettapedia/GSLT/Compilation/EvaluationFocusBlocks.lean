module

public import Mettapedia.GSLT.Compilation.EvaluationNamedBlocks
public import Mettapedia.GSLT.Compilation.EvaluationAddressedCoverage
public import Mettapedia.GSLT.Control.AuthoredFocusSemantics

/-! # Public admission and focus readback for visual strategies -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open LanguageDef.ModuleSource (Module ApplicationPolicy elaborate)
open Control.AuthoredEvaluation (Spec RecursiveSearch.Search RecursiveSearch.Family)
open Control.AuthoredEvaluation.Named (StrategyBlock FocusSpec sourceOffers atHead)
open EvaluationAuthoredScopedRule (effective)
open Mettapedia.OSLF.MeTTaIL.Syntax

private theorem built_search (m : Control.AuthoredEvaluation.RecursiveSearch.Search) (p : Compiled) :
    compileSearch m = .ok p ↔ p.machine = m := by
  obtain ⟨model,rs,table⟩ := p
  constructor
  · unfold compileSearch
    split <;> intro ok <;> cases ok
    rfl
  · rintro ⟨⟩
    unfold compileSearch
    split <;> rename_i eq
    · cases table.symm.trans eq
    · cases eq.symm.trans table; rfl

theorem compileBlock_iff (lib : ModuleProgram.Library) (src : Module) (block : StrategyBlock) (policy : ApplicationPolicy) (p : Compiled) :
    compileBlock lib src block policy = .ok p ↔
      elaborate lib src policy = .ok p.machine.language ∧
      Control.AuthoredEvaluation.Named.resolveStrategy ((src.entry.map (fun x => String.intercalate "." x.1)).getD "")
        p.machine.language block = .ok p.machine.spec := by
  unfold compileBlock compileAtLanguage entryName
  cases lang : elaborate lib src policy with
  | error err => simp [bind,Except.bind,Except.mapError]
  | ok l =>
    simp only [Except.mapError,bind,Except.bind,Except.ok.injEq]
    cases resolved : Control.AuthoredEvaluation.Named.resolveStrategy ((src.entry.map (fun x => String.intercalate "." x.1)).getD "") l block with
    | error err =>
      simp only [reduceCtorEq,false_iff,not_and]
      intro same; rw [←same,resolved]; simp
    | ok spec =>
      constructor
      · cases derived : Control.AuthoredEvaluation.RecursiveSearch.derive l spec with
        | error why => simp [derived]
        | ok m =>
          intro input
          have ready : compileSearch m = .ok p := by simpa [derived] using input
          obtain rfl : p.machine = m := (built_search m p).mp ready
          obtain ⟨ml,ms⟩ := (Control.AuthoredEvaluation.RecursiveSearch.derive_iff ..).mp derived
          exact ⟨ml.symm,ml.symm ▸ ms.symm ▸ resolved⟩
      · rintro ⟨rfl,specRead⟩
        obtain rfl : spec = p.machine.spec := Except.ok.inj (resolved.symm.trans specRead)
        have actual := (Control.AuthoredEvaluation.RecursiveSearch.derive_iff _ _ p.machine).mpr ⟨rfl,rfl⟩
        simp [actual,built_search]

theorem public_focus_iff (lib : ModuleProgram.Library) (src : Module) (name theoryName : String)
    (vs : List (String × Nat)) (rs : List (String × List Control.AuthoredEvaluation.Focus.Mark))
    (policy : ApplicationPolicy) (p : Compiled) :
    compileBlock lib src (.focus name theoryName vs rs) policy = .ok p ↔
      elaborate lib src policy = .ok p.machine.language ∧
      theoryName = ((src.entry.map (fun x => String.intercalate "." x.1)).getD "") ∧
      FocusSpec p.machine.language vs rs p.machine.spec := by
  rw [compileBlock_iff,Control.AuthoredEvaluation.Named.resolve_focus_iff]

/-- Every independently described visual strategy in the admitted source
class yields an actual public machine. All successful builds belong to it. -/
theorem public_focus_coverage (lib : ModuleProgram.Library) (src : Module) (name theoryName : String)
    (vs : List (String × Nat)) (rs : List (String × List Control.AuthoredEvaluation.Focus.Mark)) (policy : ApplicationPolicy) :
    (∃ p, compileBlock lib src (.focus name theoryName vs rs) policy = .ok p) ↔
      theoryName = ((src.entry.map (fun x => String.intercalate "." x.1)).getD "") ∧
      ∃ l s, elaborate lib src policy = .ok l ∧ FocusSpec l vs rs s ∧
        Control.AuthoredEvaluation.RecursiveSearch.Family l s ∧ Covered (effective l) := by
  constructor
  · rintro ⟨p,produced⟩
    obtain ⟨module_,target,spec⟩ := (public_focus_iff ..).mp produced
    exact ⟨target,_,_,module_,spec,p.machine.allowed,(table_iff _).mp ⟨p.rows,p.sourceRows⟩⟩
  · rintro ⟨target,l,s,module_,spec,eligible,rows⟩
    obtain ⟨rs',built⟩ := (table_iff _).mpr rows
    let program : Compiled := ⟨⟨l,s,eligible⟩,rs',built⟩
    exact ⟨program,(public_focus_iff ..).mpr ⟨module_,target,spec⟩⟩

/-- Root readiness means every demanded ordinary operand is a value.
The written clauses characterize the very gate used by the derived machine. -/
theorem focus_ready_iff {l vs rs s} (checked : FocusSpec l vs rs s) (head : String) (args : List Pattern) :
    s.declaration.Ready (.apply head args) ↔ sourceOffers (atHead head rs) (s.declaration.pendingAt args) = [] := by
  rw [checked.word]
  constructor
  · intro ready
    have none : (s.order head).find? (s.declaration.pendingAt args) = none := by
      apply List.find?_eq_none.mpr
      intro q mem
      obtain ⟨v,present,value⟩ := ready head args rfl q mem
      simp [Control.Declaration.pendingAt,present,value]
    simp [none]
  · intro quiet c as view q mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (head,args) = (c,as) from Option.some.inj view)
    have p : (s.order head).find? (s.declaration.pendingAt args) = none := by
      cases h : (s.order head).find? (s.declaration.pendingAt args) <;> simp_all
    have none := List.find?_eq_none.mp p q mem
    cases here : args[q]? <;> simp [Control.Declaration.pendingAt,here] at none ⊢
    exact none

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
