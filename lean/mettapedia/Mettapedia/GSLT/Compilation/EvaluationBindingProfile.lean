module

public import Mettapedia.GSLT.Compilation.EvaluationBindingObjects
public import Mettapedia.GSLT.Compilation.EvaluationStrictTraversal

/-! # Check a same-sort evaluator with unary abstraction values

A value constructor with one abstraction slot uses the reader's eta-expanded
schema. Traversal frames store ordinary same-sort operands. Reduction
accepts capture-readable, premise-free guest clauses with arbitrary scoped
right sides, including explicit substitution, whenever the actual target
table checks. Bare collections are excluded from this object carrier.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Administration

def arrowCheck (n : Layout) (target : LanguageDef.Source) (sort head : String) : Bool :=
  ((ControlShape.first (n.eval sort) head).select? target).any (readsArrowValue n sort head)

def rowCheck (m : Machine) (n : Layout) (target : LanguageDef.Source) (g : GrammarRule) (sort : String) : Bool :=
  !usesBareCollection? g &&
  if simpleParams sort g.params then
    StrictExecution.traversalChecks m n target g sort &&
      (if g.label ∈ m.spec.values then true else ScopedContraction.table n m.language target sort g.label)
  else
    unaryBinder g.params && m.spec.values.contains g.label && (m.spec.order g.label).isEmpty &&
      arrowCheck n target sort g.label

def check (m : Machine) (n : Layout) (target : LanguageDef.Source) (sort : String) : Bool :=
  m.language.terms.all (fun g => if g.category == sort then rowCheck m n target g sort else true) &&
    RootExecution.haltChecked n target sort && RootExecution.finishedChecked n target sort

theorem boundaries {m n target sort} (checked : check m n target sort = true) :
    RootExecution.haltChecked n target sort = true ∧ RootExecution.finishedChecked n target sort = true :=
  ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2,(Bool.and_eq_true_iff.mp checked).2⟩

theorem check_row {m n target sort g} (ok : check m n target sort = true) (mem : g ∈ m.language.terms)
    (cat : g.category = sort) : rowCheck m n target g sort = true := by
  simpa only [cat,beq_self_eq_true,↓reduceIte] using List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 g mem

theorem not_bare {m n target sort g} (h : rowCheck m n target g sort = true) : ¬UsesBareCollection g := by
  intro bare
  have yes := (usesBareCollection?_eq_true_iff _).mpr bare
  have no := (Bool.and_eq_true_iff.mp h).1
  simp [yes] at no

theorem plain_checks {m n target sort g} (h : rowCheck m n target g sort = true)
    (simple : simpleParams sort g.params = true) :
    StrictExecution.traversalChecks m n target g sort = true ∧
      (g.label ∉ m.spec.values → ScopedContraction.table n m.language target sort g.label = true) := by
  have main := (Bool.and_eq_true_iff.mp h).2
  simp only [simple,↓reduceIte,Bool.and_eq_true] at main
  exact ⟨main.1,fun nv => by simpa [nv] using main.2⟩

theorem binding_checks {m n target sort g} (h : rowCheck m n target g sort = true)
    (binder : simpleParams sort g.params = false) :
    (∃ b name t, g.params = [.abstractionNamed b name t]) ∧ g.label ∈ m.spec.values ∧
    m.spec.order g.label = [] ∧ arrowCheck n target sort g.label = true := by
  have main := (Bool.and_eq_true_iff.mp h).2
  simp only [binder,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,List.contains_iff_mem,List.isEmpty_iff] at main
  exact ⟨unary_spec main.1.1.1,main.1.1.2,main.1.2,main.2⟩

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.BindingExecution
