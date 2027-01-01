module

public import Mettapedia.GSLT.Compilation.Reachability.InterpretedRules
public import Mettapedia.GSLT.Compilation.Reachability.RhoControls
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RhoLabels
import all Mathlib.Data.List.Sort

/-!
# Asking about reflective ρ by the communication rule alone

In general one must offer every enabled rule. In ρ with the declared
parallel equations every reduction of an admitted process has a spelling
with a root communication. The rule inside a parallel context therefore
suffices to express normal-form reachability. This relies on the ρ label
theorem, including the singleton parallel equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.RhoSearch

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical (lexCanon)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedContextualStep
  (rhoRuleInterpretation rhoBasePremises)
open RuleModalities (question)

variable (env : RelationEnv) (s : Process) (t : Pattern)

/-- Listing the ρ rules in any order gives the ordinary reflective result. -/
theorem by_rules {rules : List ℕ} (allRules : ∀ i, i ∈ rules ↔ i < rhoCalc.rewrites.length) :
    (Rho.Labels.structureOf env).sat Env.closed (question rules t) s.1 ↔ Result env s t :=
  (RuleModalities.interpreted (env := env) (q := Rho.reading.equations)
    (I := rhoRuleInterpretation) (B := rhoBasePremises) allRules).trans (predicate env s t)

/-- Rule zero is COMM. Congruence adds presentations of its steps. -/
theorem by_comm :
    (Rho.Labels.structureOf env).sat Env.closed (question [0] t) s.1 ↔ Result env s t := by
  let comm : Formula 0 := .mu (.or (.and (.is t) (.necessarily (.rule 0) .bot))
    (.possibly (.rule 0) (.var 0)))
  have read : Rho.Labels.plain? comm = some (normalForm t) := by rfl
  have law := (Rho.Labels.plain_iff env read (Rho.domain_of_process (Rho.admitted_term s))).trans
    (predicate env s t)
  simpa only [comm, question, RuleModalities.boxes, RuleModalities.diamonds, Formula.conj,
    Formula.dual, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, NativeStructure.sat,
    and_true, or_false] using law

theorem decides_comm {visits : ℕ} {runnable : Bool}
    (done : status (evaluate env s visits) runnable = .complete) (target : Rho.process t = true) :
    lexCanon t ∈ (evaluate env s visits).forms ↔
      (Rho.Labels.structureOf env).sat Env.closed (question [0] t) s.1 :=
  (decides env s done target).trans (by_comm env s t).symm

namespace Controls

open Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical.Controls (zero reflectiveRedex)

theorem received :
    (Rho.Labels.structureOf world).sat Env.closed (question [0] zero) receiver.1 :=
  (by_comm world receiver _).mpr receive

/-- The receiving process can move. Asking about COMM after the rule
has been erased mistakes that very process for a normal form. -/
theorem receiver_needs_labels :
    (referenceStructure world rhoCalc Rho.reading).sat Env.closed (question [0] receiver.1) receiver.1 ∧
    ¬ (Rho.Labels.structureOf world).sat Env.closed (question [0] receiver.1) receiver.1 := by
  constructor
  · exact RuleModalities.erased (env := world) (L := rhoCalc) (q := Rho.reading.equations)
      (I := rhoRuleInterpretation) (B := rhoBasePremises)
      (Rho.state_of_admitted (Rho.admitted_term receiver)) _
  · have check := List.all_eq_true.mp channels reflectiveRedex (by simp)
    rw [Bool.and_eq_true, beq_iff_eq] at check
    have done : status (evaluate world receiver 2) true = .complete := by
      unfold evaluate receiver
      rw [Rho.termOf_pattern, complete_iff]
      exact check.1
    rw [← decides_comm world receiver receiver.1 done (Rho.admitted_term receiver)]
    unfold evaluate receiver
    rw [Rho.termOf_pattern]
    change lexCanon reflectiveRedex ∉ (run reflectiveRedex 2).forms
    rw [check.2, List.mem_singleton]
    decide +kernel

end Controls
end Mettapedia.GSLT.Compilation.Reachability.RhoSearch
