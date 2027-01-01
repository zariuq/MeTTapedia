module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls

/-! # Witnessed root returns

Every answer enumerated by the productive root program is a completed
private call walk. Conversely every completed walk enters the ordered
enumerator at a finite depth. The source descent bound then places it in
the exact closed root menu.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Hosting.Premises.CallReturn
open EvaluationPremiseMachine (Table Answers table)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)

theorem answersAt_eq_runAt (code : Table) (n : Nat) :
    Enumeration.answersAt (entries code) n = runAt code n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun request => Enumeration.scan (entries code) (Enumeration.answersAt (entries code) n) request) = _
    simp only [Enumeration.scan, runAt, scan, ih]

theorem evaluation_of_mem_at (code : Table) (n : Nat) (t : Pattern) (answer : Answer) :
    answer ∈ runAt code n t → ∃ trace, Evaluation (program code) (.call t) answer trace := by
  rw [← answersAt_eq_runAt]
  exact Enumeration.evaluated_of_mem_answersAt (entries code) n t answer

theorem eval_answer_at_least_trace {code : Table} {t : Pattern} {answer trace}
    (evaluated : Evaluation (program code) (.call t) answer trace) {n : Nat} (bound : trace.length ≤ n) :
    answer ∈ runAt code n t := by
  rw [← answersAt_eq_runAt]
  exact Enumeration.evaluated_mem_answersAt evaluated bound

/-- Finite return traces agree exactly with the emitted root table. -/
theorem closed_root_walk_iff {l : LanguageDef.Source} (source : ClosedPremises.Program l) (t : Pattern)
    (answer : Answer) :
    (∃ trace, Walk (program (table l)) ⟨.call t,[]⟩ trace ⟨.returned answer,[]⟩) ↔
      answer ∈ EvaluationPremiseMachine.run (table l) t := by
  have ordinary := ordinaryOutputs_of_source source
  constructor
  · rintro ⟨trace,ran⟩
    let depth := max (sourceHeight t) trace.length
    have eval := (walk_iff _).mp ran
    have bounded := eval_answer_at_least_trace eval (Nat.le_max_right (sourceHeight t) trace.length)
    rw [runAt_eq ordinary,
      EvaluationPremiseMachine.stable l depth (sourceHeight t) t (Nat.le_max_left ..) le_rfl] at bounded
    exact bounded
  · intro found
    change answer ∈ EvaluationPremiseMachine.runAt (table l) (sourceHeight t) t at found
    rw [←runAt_eq ordinary] at found
    obtain ⟨trace,eval⟩ := evaluation_of_mem_at (table l) (sourceHeight t) t answer found
    exact ⟨trace,(walk_iff _).mpr eval⟩

theorem scan_iff_walk {l : LanguageDef.Source} (source : ClosedPremises.Program l) (t out : Pattern)
    (proof : Witness) (env : Engine.RelationEnv) :
    (∃ trace, Walk (program (table l)) ⟨.call t,[]⟩ trace ⟨.returned (proof,out),[]⟩) ↔
      Fixed.StepValid env l t proof out :=
  (closed_root_walk_iff source t (proof,out)).trans
    (EvaluationPremiseMachine.run_iff l env source.admitted t out proof)

/-- Constructor subjects have canonical metadata. The very same
ordered occurrence is valid at the scoped source reading. -/
theorem source_occurrence_iff_walk {l : LanguageDef.Source} (source : ClosedPremises.Program l) (t out : Pattern)
    (proof : Witness) (env : Engine.RelationEnv) (clean : t.hasCanonicalBinderMetadata) :
    (∃ trace, Walk (program (table l)) ⟨.call t,[]⟩ trace ⟨.returned (proof,out),[]⟩) ↔
      StepValid env l t proof out :=
  (scan_iff_walk source t out proof env).trans
    ⟨fun h => (source.transport .schematic clean h).2,fun h => (source.transport .literal clean h).2⟩

#print axioms source_occurrence_iff_walk

end Mettapedia.GSLT.Compilation.PrivateCalls.Source.RootCalls
