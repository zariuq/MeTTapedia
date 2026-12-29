module

public import Mettapedia.OSLF.Syntax.ParallelMatchingControls
public import Mettapedia.OSLF.Syntax.QuotientModal

/-!
# Full Hennessy–Milner evaluation on the parallel quotient

Each label can choose its own rule and inspect the whole firing. A concrete
question below fixes only the retained component. Without the frame there
would be no way to satisfy the nested test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ParallelFragment.Matching

open Inventory QuotientMatching

variable {Γ : Ctx psig}

open Mettapedia.GSLT.HennessyMilner

universe a l

structure Observable (Q : Questions.{a,l} ac1 noMetas [] PSrt.proc) where
  atom : Q.Atom → Proc → Bool
  observed : ∀ i x, atom i x = true ↔ Q.observes i (cls x)
  bounded : ∀ i, Covered (Q.rule i)
  check : (i : Q.Label) → Raw (Q.rule i) → Bool
  valid : ∀ i e, check i e = true ↔ Q.test i (Firing.project ac1 e)

namespace Observable

variable {Q : Questions.{a,l} ac1 noMetas [] PSrt.proc} (O : Observable Q)

def machine : Replies Q.system :=
  Q.evaluator O.atom O.observed same same_iff (fun i => box (Q.rule i))
    (fun i => covers _ (O.bounded i)) O.check O.valid

def run (f : Formula Q.Atom Q.Label) (x : Proc) : Bool := O.machine.run f x

theorem exact (f : Formula Q.Atom Q.Label) (x : Proc) :
    O.run f x = true ↔ Q.system.classes.sat f (cls x) :=
  O.machine.classes_iff f x

theorem adequate (x y : Proc) :
    (∀ f, O.run f x = O.run f y) ↔ Q.system.classes.Bisimilar (cls x) (cls y) :=
  O.machine.adequate_classes x y

theorem invariant {x y : Proc} (h : EqClosure ac1 x y) (f : Formula Q.Atom Q.Label) :
    O.run f x = O.run f y :=
  O.machine.observes f (Q.system.bisimilar_of_equiv h)

end Observable

namespace Controls

def queries : Questions ac1 noMetas [] PSrt.proc where
  Atom := Fin 3
  Label := Fin 3
  observes i q := 0 < (read q).count i
  rule _ := drop
  test i p := p.assignment.target = cls (u i)

def observable : Observable queries where
  atom i x := decide (0 < countOut i x)
  observed i x := by
    change decide _ = true ↔ 0 < (outputs x).count (show Fin 3 from i)
    rw [decide_eq_true_eq, count_outputs]
  bounded _ := drop_covered
  check i e := same e.root.target (u i)
  valid i e := by
    change same e.root.target (u i) = true ↔
      (Assignment.project ac1 e.root).target = cls (u i)
    rw [same_iff, Assignment.target_project]
    exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-- Retain channel 0, then channel 1, ending with no output on channel 0. -/
def experiment : Formula (Fin 3) (Fin 3) := .dia 0 (.dia 1 (.neg (.atom 0)))

theorem distinguishes :
    observable.run experiment subject = true ∧
      observable.run experiment (parT (u 0) (u 0)) = false := by
  decide +kernel

theorem inequivalent :
    ¬ queries.system.classes.Bisimilar (cls subject) (cls (parT (u 0) (u 0))) := by
  intro h
  have e := (observable.adequate _ _).mpr h experiment
  rw [distinguishes.1, distinguishes.2] at e
  contradiction

theorem all_experiments (f : Formula (Fin 3) (Fin 3)) :
    observable.run f (parT nulT (parT (u 1) (u 0))) = observable.run f subject :=
  observable.invariant ((parUnitL _).trans (parComm _ _)) f

end Controls

end Mettapedia.OSLF.Binding.ParallelFragment.Matching

