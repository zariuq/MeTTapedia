module

public import Mettapedia.GSLT.Compilation.EvaluationHeterogeneousReadings
public import Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck
import all Mettapedia.GSLT.Compilation.EvaluationHeterogeneousReadings
import all Mettapedia.GSLT.Compilation.EvaluationOrdinarySourceCheck

@[expose] public section

/-! # Source-only coverage of the heterogeneous gate family

The four grammar/order pairs satisfy the general source conditions. Their
public preparation and Transform installation follow from the same theorem
for arbitrarily many ordinary sorts and constructor fields.
-/
set_option autoImplicit false
set_option maxRecDepth 16384
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.HeterogeneousChoice
open Mettapedia.OSLF.MeTTaIL.Syntax

private theorem guest_accepted (o : Fields) :
    ((guest o).terms.map GrammarRule.category).eraseDups.all (fun s =>
      Uniform.CompiledGSLT.checks [] (guest o).eraseBinderMetadata (.base s) []) = true := by
  cases o <;> decide_cbv

private theorem source_shape (o : Fields) : SourceInventory.ordinarySourceCheck (guest o) = true := by
  cases o <;> decide_cbv

private theorem root_sort (o : Fields) : "Term" ∈ (guest o).typeNames := by
  cases o <;> decide_cbv

theorem qualified (o : Fields) (d : Demand) :
    Nonempty (Prepared [] (source o) (strategy o d) "Term" [] .nominal) := by
  obtain ⟨entry,read,lang,sigs⟩ := read_exists (guest_read o)
  obtain ⟨src,fo⟩ := (SourceInventory.ordinarySourceCheck_iff _).mp (source_shape o)
  apply SourceInventory.always_prepares [] (derived o d) read _ src fo (root_sort o)
  simpa only [guestChecks,lang,sigs,machine] using guest_accepted o

theorem always_prepares (o : Fields) (d : Demand) :
    ∃ p, prepare? [] (source o) (strategy o d) "Term" [] = some p := by
  obtain ⟨p⟩ := qualified o d
  exact ⟨p,p.prepare?_self⟩

def gate (o : Fields) (test result : Pattern) : Pattern :=
  .apply "Gate" (match o with | .testFirst => [test,result] | .resultFirst => [result,test])

/-- The two source strategies have different reduction graphs. An unmatched
outer gate can evaluate its nested result exactly when that field is demanded. -/
theorem strategies_differ (o : Fields) :
    let a := gate o (.apply "Closed" []) (gate o (.apply "Open" []) (.apply "Answer" []))
    let b := gate o (.apply "Closed" []) (.apply "Answer" [])
    Control.AuthoredEvaluation.SourceStep .empty (guest o) (declaration o .resultThenTest) a b ∧
      ¬∃ u, Control.AuthoredEvaluation.SourceStep .empty (guest o) (declaration o .test) a u := by
  dsimp only
  constructor
  · apply (Control.AuthoredEvaluation.machine_source_step (machine o .resultThenTest) .empty _ _).mp
    change List.Mem (α := Pattern) _ _
    apply List.contains_iff_mem.mp
    cases o <;> decide_cbv
  · rintro ⟨u,move⟩
    have mem := (Control.AuthoredEvaluation.machine_source_step (machine o .test) .empty _ u).mpr move
    have none : (((machine o .test).strategy .empty).source ((machine o .test).spec.declaration.decompose ())).step
        (gate o (.apply "Closed" []) (gate o (.apply "Open" []) (.apply "Answer" []))) = [] := by
      cases o <;> decide_cbv
    rw [none] at mem
    cases mem

#print axioms qualified
#print axioms always_prepares
#print axioms strategies_differ
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution.HeterogeneousChoice

end
