module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceRecursors

/-!
# Reading recursor methods at the selected source ordinals

The direct reader receives the actual clauses recovered from the
checked application. The append producer uses the addition clauses
to elaborate its index. The list adapter projects the child results
from their bundles. The vector branch passes the length and children
to the method along with the dependent recursive evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Component

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open IndexedOperations.Corpus (Backend)
open IndexedInductive.OperationSource (DirectModule readRule)
open IndexedInductive.CaseElaboration (compilePlans)

variable {p : Program} {b : Backend} (c : Component p b)

/-- Take the clauses from the typed occurrence list, preserving their
position within the component. -/
def recovered : DirectModule :=
  {b.core with rules :=
    ((p.rewrites.map Rule.written).drop c.steps.offset).take b.core.rules.length}

theorem restored : c.recovered = b.core := by
  simp only [recovered,p.originalSteps,c.steps.same]

theorem selected : IndexedOperations.select c.source =
    some ⟨c.recovered,(p.entry.value.operations.drop c.operations.offset).take
      b.annotated.operationRows.length⟩ := by
  rw [restored]
  simp only [source,c.steps.same]
  exact IndexedOperations.select_attach _ _

section Append
open NativeNaturalVectorFamilies.Programs
open IndexedInductive.AppendSource

theorem append (a : Component p .append) :
    ∃ idea, IndexedInductive.AppendSource.propose .declaredNullary a.recovered.assemble = some idea ∧
      idea.addition = add (.var 1) (.var 0) ∧ idea.appendFunction = appendTerm ∧
      FormationSensitive.Judgment rules .nil idea.appendFunction appendType := by
  rw [a.restored]
  obtain ⟨idea,ok,eq⟩ := Option.map_eq_some_iff.mp append_matches_reference
  have emitted : proposedAppend = some idea.appendFunction := by simp [proposedAppend,ok]
  have addition := addition_matches_reference
  rw [proposedAddition,ok,Option.map_some] at addition
  exact ⟨idea,ok,Option.some.inj addition,eq,append_typed _ emitted⟩

end Append

section Search
open PositiveInductiveSearchTreeElaboration

theorem search (a : Component p .searchTree) :
    ∃ idea, PositiveInductiveSearchTreeElaboration.propose a.recovered.assemble = some idea ∧
      idea.methods = sourceMethods ∧
      FormationSensitive.Judgment Backend.searchTree.theory .nil idea.function foldType ∧
      ∀ {n : Nat} (answer result leaf node input : Expr n),
        Reduces (TypedEquality.Normalization.appSpine (liftClosed idea.function)
          [answer,result,leaf,node,input])
          (PositiveInductiveSearchTreeElaboration.fold answer result leaf node input) := by
  rw [a.restored]
  obtain ⟨idea,ok,eq⟩ := Option.map_eq_some_iff.mp methods_emitted
  have emitted : proposedFunction = some idea.function := by simp [proposedFunction,ok]
  exact ⟨idea,ok,eq,source_typed _ emitted,source_application _ emitted⟩

end Search

section Vector
open PositiveInductiveVectorTreeElaboration
open PositiveInductiveVectorTreeGuest
open ModuleSource.IndexedPositiveVectorLowering.Controls (solved branch)

def vectorMethods (a : Component p .vectorTree) : Option (List (Expr 3)) := do
  let rs := a.recovered.rules
  if selectedPlans.length ≠ rs.length then none else do
    let cs ← (selectedPlans.zip rs).mapM fun (plan,rule) =>
      (readRule sourceSymbols 64 (sourceHeader plan) rule).map (·.toClause)
    compilePlans selectedPlans eliminateName cs

theorem vector (a : Component p .vectorTree) :
    a.vectorMethods = some [solvedMethod,branchMethod] ∧
    FormationSensitive.Judgment inventoryRules contextPZB solvedMethod (generatedType solved) ∧
    FormationSensitive.Judgment inventoryRules contextPZB branchMethod (generatedType branch) := by
  refine ⟨?_,solved_typed,branch_typed⟩
  unfold vectorMethods
  rw [a.restored]
  exact methods_emitted

/-- The length, the vector of children and the vector of recursive
answers occupy three distinct slots. The branch reader consumes the
actual right hand side at its selected ordinal. -/
theorem vector_branch (a : Component p .vectorTree) :
    ∃ i : Fin p.rewrites.length,
      (checked branch (p.rewrites.get i).written).isSome ∧
      IndexedInductive.OperationSource.compileRule sourceSymbols 64 eliminateName
        (sourceHeader (sourcePlan branch)) (sourcePlan branch).recursiveCalls
          (p.rewrites.get i).written = some branchMethod := by
  let j : Fin Backend.vectorTree.inventory.length := ⟨1,by decide +kernel⟩
  refine ⟨a.ordinal j,?_⟩
  rw [a.written]
  exact ⟨branch_checked,branch_compiled⟩

end Vector

#print axioms selected
#print axioms append
#print axioms search
#print axioms vector
#print axioms vector_branch

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource.Component
