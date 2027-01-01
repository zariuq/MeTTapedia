module

public import Mettapedia.GSLT.Compilation.EvaluationRootAgreement

/-! # Divergence of root-only evaluation

An infinite physical run cannot enter the returning branch: a return has
only one successor and its final state has none. Infinite runs thus take
one preparation transition and one genuine source contraction per pair
of transitions. Decoding the even states recovers the infinite source run.
The argument for fixed inputs passes to scoped steps by agreement on the
same physical states.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep)

section
variable {m : Machine} {layout : Layout} {target : LanguageDef.Source} {sort : String}
variable (checked : check m layout target sort = true) (guestEnv targetEnv : RelationEnv)
include checked

private theorem next_pair {t a b c : Pattern} (ground : Ground (alphabet m.language sort) t)
    (first : Fixed.Step targetEnv target (wire layout sort .eval t) a)
    (second : Fixed.Step targetEnv target a b) (third : Fixed.Step targetEnv target b c) :
    ∃ u, SourceStep guestEnv m.language m.spec t u ∧ a = wire layout sort .reduce t ∧
      b = wire layout sort .eval u := by
  obtain ⟨p,x,rfl,head⟩ := (step_iff checked guestEnv targetEnv ground (p := .eval) trivial _).mp first
  cases head with
  | ready active =>
    obtain ⟨q,y,rfl,middle⟩ := (step_iff checked guestEnv targetEnv ground (p := .reduce) active _).mp second
    cases middle with
    | contract step => exact ⟨_,step,rfl,rfl⟩
  | result value =>
    obtain ⟨q,y,rfl,stop⟩ := (step_iff checked guestEnv targetEnv ground (p := .returning) value _).mp second
    cases stop
    obtain ⟨q,y,_,stuck⟩ := (step_iff checked guestEnv targetEnv ground (p := .done) value _).mp third
    cases stuck

/-- Recover source states from the fixed-input physical run by decoding its
even positions. No choice of a semantic path is needed. -/
theorem fixed_infinite_projects {start : Pattern} (initialTree : Ground (alphabet m.language sort) start)
    (run : Nat → Pattern) (init : run 0 = load layout sort start)
    (moves : ∀ i, Fixed.Step targetEnv target (run i) (run (i+1))) :
    ∃ trace : Nat → Pattern, trace 0 = start ∧ ∀ i,
      SourceStep guestEnv m.language m.spec (trace i) (trace (i+1)) ∧
      run (2*i) = wire layout sort .eval (trace i) ∧ run (2*i+1) = wire layout sort .reduce (trace i) := by
  let trace := fun i => ((decode layout sort (run (2*i))).map Prod.snd).getD start
  have zero : trace 0 = start := by
    change ((decode layout sort (run 0)).map Prod.snd).getD start = start
    rw [init,show load layout sort start = wire layout sort .eval start from rfl,decode_wire]; rfl
  have even (i : Nat) : Ground (alphabet m.language sort) (trace i) ∧ run (2*i) = wire layout sort .eval (trace i) := by
    induction i with
    | zero => rw [zero]; exact ⟨initialTree,by simpa only [Nat.mul_zero,wire] using init⟩
    | succ i ih =>
      have first := moves (2*i)
      rw [ih.2] at first
      obtain ⟨u,source,_,finish⟩ := next_pair checked guestEnv targetEnv ih.1 first (moves (2*i+1)) (moves (2*i+2))
      have physical : run (2*(i+1)) = wire layout sort .eval u := by simpa only [Nat.mul_add,Nat.mul_one] using finish
      have read : trace (i+1) = u := by simp [trace,physical]
      exact ⟨read ▸ source_preserves checked guestEnv ih.1 source,physical.trans (congrArg _ read.symm)⟩
  refine ⟨trace,zero,fun i => ?_⟩
  obtain ⟨tree,ready⟩ := even i
  have first := moves (2*i)
  rw [ready] at first
  obtain ⟨u,source,middle,finish⟩ := next_pair checked guestEnv targetEnv tree first (moves (2*i+1)) (moves (2*i+2))
  have physical : run (2*(i+1)) = wire layout sort .eval u := by simpa only [Nat.mul_add,Nat.mul_one] using finish
  have eq := (wire_inj layout sort).mp ((even (i+1)).2.symm.trans physical)
  exact ⟨eq.2 ▸ source,ready,middle⟩

/-- The fixed-input evaluator realizes and reflects infinite runs. -/
theorem fixed_divergence_iff {start : Pattern} (tree : Ground (alphabet m.language sort) start) :
    (∃ run : Nat → Pattern, run 0 = load layout sort start ∧ ∀ i, Fixed.Step targetEnv target (run i) (run (i+1))) ↔
      ∃ source : Nat → Pattern, source 0 = start ∧ ∀ i, SourceStep guestEnv m.language m.spec (source i) (source (i+1)) := by
  constructor
  · rintro ⟨run,init,moves⟩
    obtain ⟨trace,zero,all⟩ := fixed_infinite_projects checked guestEnv targetEnv tree run init moves
    exact ⟨trace,zero,fun i => (all i).1⟩
  · rintro ⟨trace,zero,all⟩
    let run := fun j => wire layout sort (if j%2 = 0 then .eval else .reduce) (trace (j/2))
    have valid (i : Nat) : Ground (alphabet m.language sort) (trace i) := by
      induction i with
      | zero => rwa [zero]
      | succ i ih => exact source_preserves checked guestEnv ih (all i)
    have even (i : Nat) : run (2*i) = wire layout sort .eval (trace i) := by simp [run]
    have odd (i : Nat) : run (2*i+1) = wire layout sort .reduce (trace i) := by simp [run,Nat.add_div]
    refine ⟨run,by simp [run,zero,wire],?_⟩
    intro j
    let i := j/2
    have nonvalue := ((source_step_iff (check_parts checked).1 guestEnv).mp (all i)).1
    by_cases h : j%2 = 0
    · have eq : j = 2*i := by dsimp [i]; omega
      rw [eq,even,odd]
      exact (step_iff checked guestEnv targetEnv (valid i) (p := .eval) trivial _).mpr ⟨.reduce,_,rfl,.ready nonvalue⟩
    · have eq : j = 2*i+1 := by dsimp [i]; omega
      rw [eq,odd,show 2*i+1+1 = 2*(i+1) by omega,even]
      exact (step_iff checked guestEnv targetEnv (valid i) (p := .reduce) nonvalue _).mpr ⟨.eval,_,rfl,.contract (all i)⟩

/-- The public scoped run projects to the same source trace, retaining
the exact pair of machine states at every source index. -/
theorem infinite_projects {start : Pattern} (initialTree : Ground (alphabet m.language sort) start)
    (run : Nat → Pattern) (init : run 0 = load layout sort start)
    (moves : ∀ i, Step targetEnv target (run i) (run (i+1))) :
    ∃ trace : Nat → Pattern, trace 0 = start ∧ ∀ i,
      SourceStep guestEnv m.language m.spec (trace i) (trace (i+1)) ∧
      run (2*i) = wire layout sort .eval (trace i) ∧ run (2*i+1) = wire layout sort .reduce (trace i) := by
  exact fixed_infinite_projects checked guestEnv targetEnv initialTree run init
    ((run_reading checked guestEnv targetEnv initialTree run init).mpr moves)

/-- The scoped reference semantics realizes and reflects divergence of
the original authored strategy on every checked ranked ground tree. -/
theorem divergence_iff {start : Pattern} (tree : Ground (alphabet m.language sort) start) :
    (∃ run : Nat → Pattern, run 0 = load layout sort start ∧ ∀ i, Step targetEnv target (run i) (run (i+1))) ↔
      ∃ source : Nat → Pattern, source 0 = start ∧ ∀ i, SourceStep guestEnv m.language m.spec (source i) (source (i+1)) := by
  rw [← fixed_divergence_iff checked guestEnv targetEnv tree]
  exact exists_congr fun run => and_congr_right fun init =>
    (run_reading checked guestEnv targetEnv tree run init).symm
end

end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
