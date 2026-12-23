module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualOrdinary

/-!
# Named exchanges, shadowing and nested exclusions

Slots are numbered from the innermost binder. Narrowing drops inner
slots while the outer variables keep their identity and their sort.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.SlotExamples

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.CoreReduction (Binding)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Captures (restrict slots)

def exchange : Binding :=
  ⟨"p", [some "C", some "B", some "A"], [.base "C", .base "B", .base "A"], .base "T"⟩

theorem named_exchange :
    slots (restrict [("p", 2)] exchange).names [some "A", some "B"] = some [1,0] := by
  decide

theorem partial_exchange :
    slots (restrict [("p", 2)] exchange).names [some "A", some "D"] = none := by
  decide

def shadow : Binding :=
  ⟨"r", [some "a", some "a"], [.base "Term", .base "Name"], .base "Term"⟩

theorem outer_slot :
    (restrict [("r", 1)] shadow).sorts = [.base "Name"] ∧
    slots (restrict [("r", 1)] shadow).names shadow.names = some [1] := by
  decide

theorem ambiguous_target :
    slots [some "a"] shadow.names = none := by
  decide

def mixed : Binding :=
  ⟨"q", [some "x", some "b", some "x"], [.base "T", .base "B", .base "A"], .base "T"⟩

theorem mixed_outer_slots :
    let b := restrict [("q", 2)] mixed
    b.sorts = [.base "B", .base "A"] ∧ b.names = [some "b", none] ∧
      slots b.names mixed.names = some [1,2] := by
  decide

theorem unrelated_shadow_does_not_move_a_slot :
    slots (restrict [("q", 2)] mixed).names [none, some "b", some "x"] = some [1,2] := by
  decide

theorem ambiguous_retained_name :
    slots (restrict [("q", 2)] mixed).names [some "b", some "b", some "x"] = none := by
  decide

theorem outer_renaming :
    slots (restrict [("p", 2)] exchange).names [some "E",some "D"] = some [0,1] := by
  decide

/-- An exclusion under the same two binders already has the outer
slot it needs. Inserting a third scope would change its argument. -/
theorem exclusion_already_scoped :
    Captures.missing [restrict [("r", 1)] shadow]
      (.lambda (some "a") (.lambda (some "a") (.fvar "r"))) = [] := by
  decide +kernel

def nested (name : String) : ParametricDecode.Hypothesis TypeExpr :=
  .assuming ⟨"Given",[]⟩ [.fresh name (.base "Name") [.each "items" "v"
    (.absent "A" (.apply "Pair" [.fvar "p",.fvar "A"]))]]

theorem conflict_under_assumptions :
    Ordinary.scopeConflicts [("p","A",0)] (nested "Z") = ["A"] := by
  simp [nested, Ordinary.scopeConflicts]
  decide +kernel

theorem fresh_shadows_outer :
    Ordinary.scopeConflicts [("p","A",0)] (nested "A") = [] := by
  simp [nested, Ordinary.scopeConflicts]
  decide +kernel

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.SlotExamples
