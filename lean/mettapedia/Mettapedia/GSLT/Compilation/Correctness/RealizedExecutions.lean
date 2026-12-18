module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentRun
public import Mettapedia.GSLT.Compilation.Correctness.RealizedObservations
public import Mettapedia.GSLT.Core.OperationalColimitExecutions

/-!
# Checked runs through changing signatures

At each visit the current open term is interpreted along a chosen
arrow. The receiving program checks the two conversion paths and the
middle judgment graph. Even when a stream needs infinitely many
different stages, every visit has an individual finite receipt.

A counterexample to inevitable success is an entire avoiding stream
or a finite avoiding path ending in a deadlock. A deadlock requires
absence of a successful check after *every* further interpretation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (EquationPredicate)
open Mettapedia.GSLT.ProofRelevant (StepEvidence)
open InevitableObservation (before maximal_runs_iff)
open IndexedOperational (mustReach)
open IndexedOperational.OperationalColimits (inject StageTerm project Execution advance
  execution_iff inevitability)

variable (X : IndDiagram JudgmentReduction) (p : ∀ i, (X.F.obj i).Reader)

abbrev Position := StageTerm (computation X)

def events (i : X.I) : StepEvidence ((computation X).obj i).theory where
  Evidence x y := {d : (X.F.obj i).Firing // (p i).fire.check x y d = true}
  erases_iff x y := by
    refine Iff.trans ?_ ((p i).fire.accepts x y)
    exact ⟨fun ⟨q⟩ => ⟨q.1,q.2⟩,fun ⟨d,h⟩ => ⟨⟨d,h⟩⟩⟩

abbrev Run := Execution (computation X) (events X p)

/-- The initial representative can be prescribed by the caller. -/
theorem stream_iff (x : Position X) (path : ℕ → State X) :
    (project (computation X) x = path 0 ∧ ∀ n, move X (path n) (path (n + 1))) ↔
      ∃ run : Run X p, run.state 0 = x ∧
        ∀ n, project (computation X) (run.state n) = path n :=
  (and_congr_right (fun _ => forall_congr' fun n => move_iff X (path n) (path (n+1)))).trans
    (execution_iff (computation X) (events X p) x path)

def deadlock (x : Position X) :=
  ∀ (k : X.I) (f : x.1 ⟶ k) (y : (X.F.obj k).State) (d : (X.F.obj k).Firing),
    (p k).fire.check ((X.F.map f).value x.2) y d = false

theorem deadlock_iff (x : Position X) :
    deadlock X p x ↔ ¬ ∃ y, advance (computation X) x y := by
  constructor
  · rintro none ⟨⟨k,y⟩,f,step⟩
    obtain ⟨d,yes⟩ := ((p k).fire.accepts _ _).mpr step
    exact Bool.false_ne_true ((none k f y d).symm.trans yes)
  · intro no k f y d
    by_contra miss
    exact no ⟨⟨k,y⟩,f,((p k).fire.accepts _ _).mp ⟨d,Bool.eq_true_of_not_eq_false miss⟩⟩

variable (P : EquationPredicate (ambient X)) (x : Position X)

abbrev goal (y : Position X) := P.val (project (computation X) y)

def avoids : Prop :=
  ∃ run : Run X p, run.state 0 = x ∧ ∀ n, ¬ goal X P (run.state n)

def blocked : Prop :=
  ∃ y, Relation.ReflTransGen (before (advance (computation X)) (goal X P)) x y ∧
    ¬ goal X P y ∧ deadlock X p y

theorem must_iff : mustReach P (project (computation X) x) ↔
    ¬ avoids X p P x ∧ ¬ blocked X p P x := by
  have cmp := ((readback X).toCoveredTranslation.mustReach_iff P
    (project (computation X) x)).symm
  refine cmp.trans ((inevitability (computation X) (pull X P) x.2).trans ?_)
  refine (maximal_runs_iff (step := advance (computation X)) (goal := goal X P) x).trans ?_
  refine and_congr (not_congr ?_) (not_congr ?_)
  · constructor
    · rintro ⟨v,start,next⟩
      obtain ⟨run,rfl⟩ := (Execution.exists_iff (computation X) (events X p) v).mpr
        (fun n => (next n).2)
      exact ⟨run,start,fun n => (next n).1⟩
    · rintro ⟨run,start,miss⟩
      exact ⟨run.state,start,fun n =>
        ⟨miss n,run.route n,(events X p _).erase (run.fire n)⟩⟩
  · exact exists_congr fun y => and_congr_right fun _ =>
      and_congr_right fun _ => (deadlock_iff X p y).symm

#print axioms stream_iff
#print axioms deadlock_iff
#print axioms must_iff

end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction.Realization
