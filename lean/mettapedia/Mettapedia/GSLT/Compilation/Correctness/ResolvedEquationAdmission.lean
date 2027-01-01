module

public import Mettapedia.OSLF.MeTTaIL.NamedResolution
public import Mettapedia.OSLF.MeTTaIL.ConditionalEquations

/-!
# Static admission in either equation orientation

Reversing the endpoints preserves the order of the declaration's
conditions and their binding addresses. Checked clauses on both
sides can therefore use static occurrence arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations

open Mettapedia.OSLF.MeTTaIL Syntax CoreReduction ReferenceStep
open ScopedEquationExecution (Orientation orientedRule)

open RuleBinding ScopedEquationExecution in
/-- Static substitutions stay admissible after exchanging endpoint
sites, including their distinctness as addressed occurrences. -/
theorem exchange_admission {q : Equation} {b : RuleBindingSpec}
    (ok : admittedFor (orientedRule q .forward) b) :
    admittedFor (orientedRule q .reverse) (exchangeBindings b) := by
  let swap : String × RulePatternSite × List Nat → String × RulePatternSite × List Nat :=
    fun k => (k.1,exchangeSite k.2.1,k.2.2)
  have twice : Function.LeftInverse swap swap := by intro k; simp [swap]
  simp only [admittedFor,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨names,tels⟩,distinct⟩,size⟩,uses⟩,fields⟩ := ok
  refine ⟨⟨⟨⟨⟨names,tels⟩,?_⟩,size⟩,uses⟩,?_⟩
  · have transferred := distinct.map twice.injective
    simp only [exchangeBindings,List.map_map]
    rw [List.map_map] at transferred
    exact transferred
  · intro o mem
    obtain ⟨a,prior,rfl⟩ := List.mem_map.mp mem
    rw [occurrenceDeclared_exchanged,show (exchangeOccurrence a).site = exchangeSite a.site from rfl,
      occurrenceDepthAtSite?_exchanged]
    exact fields a prior

open ScopedEquationExecution in
theorem core_needs_no_assignment {l : LanguageDef.Source} {q : Equation}
    (core : coreEquation l q) (side : Orientation) :
    EquationClosure.needsAssignment .schematic (orientedRule q side) = false := by
  change coreRule l (orientedRule q .forward) = true at core
  unfold coreRule at core
  split at core
  · rename_i b bound
    simp only [Bool.and_eq_true] at core
    have allowed := core.1.1.2
    cases side
    · exact EquationClosure.needsAssignment_static bound allowed
    · exact EquationClosure.needsAssignment_static
        (congrArg (Option.map exchangeBindings) bound) (exchange_admission allowed)
  · contradiction

#print axioms exchange_admission
#print axioms core_needs_no_assignment

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations
