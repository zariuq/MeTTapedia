module

public import Mettapedia.GSLT.Compilation.EvaluationBindingProfile

/-! # Checking transitions across different operand and result sorts

A focus reads the parameter at its declared position. A resume reads the old
hole sort and enters the next operand at that next parameter's sort. Both rows
are compared with the ordered clauses of the actual public target.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Administration

def argumentSort (g : GrammarRule) (pos : Nat) :=
  ((readSlot g pos).toOption.map OperandSlot.sort).getD g.category

abbrev traversalChecks (m : Machine) (n : Layout) (out : LanguageDef.Source) (g : GrammarRule) (sort : String) :=
  StrictExecution.traversalFor (argumentSort g) m n out g sort

/-- Ordinary rows can have base arguments at different sorts. The binding
value case uses the ordinary reader's expanded lambda schema. -/
def ordinaryParams (g : GrammarRule) : Bool :=
  g.params.all fun | .simple _ (.base _) => true | _ => false

def rowCheck (m : Machine) (n : Layout) (out : LanguageDef.Source) (g : GrammarRule) : Bool :=
  !LanguageDef.WellSorted.usesBareCollection? g &&
  if ordinaryParams g then traversalChecks m n out g g.category &&
    (if g.label ∈ m.spec.values then true else ScopedContraction.table n m.language out g.category g.label)
  else BindingExecution.unaryBinder g.params && m.spec.values.contains g.label && (m.spec.order g.label).isEmpty &&
    BindingExecution.arrowCheck n out g.category g.label

def check (m : Machine) (n : Layout) (out : LanguageDef.Source) (root : String) : Bool :=
  m.language.terms.all (rowCheck m n out) && RootExecution.haltChecked n out root &&
    RootExecution.finishedChecked n out root

theorem boundaries {m n target root} (h : check m n target root = true) :
    RootExecution.haltChecked n target root = true ∧ RootExecution.finishedChecked n target root = true :=
  ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2,(Bool.and_eq_true_iff.mp h).2⟩

theorem checkedRow {m n target root g} (h : check m n target root = true) (mem : g ∈ m.language.terms) :
    rowCheck m n target g = true := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 _ mem

theorem ordinary {m n target g} (checked : rowCheck m n target g = true) (p : ordinaryParams g = true) :
    traversalChecks m n target g g.category = true ∧
      (g.label ∉ m.spec.values → ScopedContraction.table n m.language target g.category g.label = true) := by
  have main := (Bool.and_eq_true_iff.mp checked).2
  simp only [p,↓reduceIte,Bool.and_eq_true] at main
  exact ⟨main.1,fun nv => by simpa [nv] using main.2⟩

theorem binding {m n target g} (checked : rowCheck m n target g = true) (p : ordinaryParams g = false) :
    (∃ b name t, g.params = [.abstractionNamed b name t]) ∧ g.label ∈ m.spec.values ∧
    m.spec.order g.label = [] ∧ BindingExecution.arrowCheck n target g.category g.label = true := by
  have main := (Bool.and_eq_true_iff.mp checked).2
  simp only [p,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,List.contains_iff_mem,List.isEmpty_iff] at main
  exact ⟨BindingExecution.unary_spec main.1.1.1,main.1.1.2,main.1.2,main.2⟩

theorem ordinaryHead {m n target g} (checked : rowCheck m n target g = true) :
    ¬LanguageDef.WellSorted.UsesBareCollection g := by
  intro uses
  have yes := (LanguageDef.WellSorted.usesBareCollection?_eq_true_iff _).mpr uses
  have no := (Bool.and_eq_true_iff.mp checked).1
  simp [yes] at no

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.SortedExecution
