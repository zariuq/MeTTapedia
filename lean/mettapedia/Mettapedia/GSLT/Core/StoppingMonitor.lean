module

public import Mettapedia.GSLT.Core.StopAtObservation
public import Mathlib.Computability.DFA

/-! # Stopping a GSLT on an observed word

The initial state is observed at time zero. Each later letter observes the
target of a source step. The product threads a deterministic observer through
these steps. Its state space can be infinite and its accepting set can be an
arbitrary predicate. Readings must respect the equations of the source.
-/


@[expose] public section

namespace Mettapedia.GSLT.StoppingMonitor

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open IndexedOperational

universe u v w
variable {S : GSLT.{u}} {A : Type v} {Q : Type w}

/-- A target-state reading has the same value on all representatives. -/
structure Reading (S : GSLT.{u}) (A : Type v) where
  read : S.Term → A
  congr : ∀ {s t}, S.Equiv s t → read s = read t

def product (r : Reading S A) (m : DFA A Q) : GSLT where
  Term := S.Term × Q
  equations :=
    ⟨fun x y => S.Equiv x.1 y.1 ∧ x.2 = y.2,
      ⟨fun x => ⟨S.equations.iseqv.refl x.1, rfl⟩,
       fun h => ⟨S.equations.iseqv.symm h.1, h.2.symm⟩,
       fun h k => ⟨S.equations.iseqv.trans h.1 k.1, h.2.trans k.2⟩⟩⟩
  rewrites x y := S.Step x.1 y.1 ∧ y.2 = m.step x.2 (r.read y.1)
  rewrites_resp_left := by
    intro x x' y eq edge
    obtain ⟨z, move, same⟩ := S.rewrites_resp_left eq.1 edge.1
    exact ⟨(z,y.2), ⟨move, by simpa only [←eq.2, ←r.congr same] using edge.2⟩, same, rfl⟩
  rewrites_resp_right := by
    intro x y z edge eq
    exact ⟨S.rewrites_resp_right edge.1 eq.1, by simpa only [←eq.2, ←r.congr eq.1] using edge.2⟩

def goal (r : Reading S A) (m : DFA A Q) : EquationPredicate (product r m) :=
  ⟨fun x => x.2 ∈ m.accept, fun {x y} eq => by change x.2 ∈ _ ↔ y.2 ∈ _; rw [eq.2]⟩

/-- Observations after the starting state, in chronological order. -/
def letters (r : Reading S A) {s t} (p : ExecutionPath S s t) : List A :=
  match p with
  | .refl _ => []
  | @Ultrainfinite.Route.cons _ _ _ mid _ _ tail => r.read mid :: letters r tail

theorem path_lifts (r : Reading S A) (m : DFA A Q) {s t : S.Term} (p : ExecutionPath S s t) (q : Q) :
    (product r m).MultiStep (s,q) (t,m.evalFrom q (letters r p)) := by
  induction p generalizing q with
  | refl => exact .refl _
  | @cons _ mid _ edge _ ih =>
    exact @GSLT.MultiStep.step (product r m) _ (mid,m.step q (r.read mid)) _ ⟨edge.down,rfl⟩ (ih _)

theorem path_projects (r : Reading S A) (m : DFA A Q) {x y : (product r m).Term}
    (p : (product r m).MultiStep x y) :
    ∃ source : ExecutionPath S x.1 y.1, m.evalFrom x.2 (letters r source) = y.2 := by
  induction p with
  | refl => exact ⟨.refl _, rfl⟩
  | @step x mid y edge _ ih =>
    obtain ⟨tail, last⟩ := ih
    refine ⟨.cons ⟨edge.1⟩ tail, ?_⟩
    change m.evalFrom (m.step x.2 (r.read mid.1)) (letters r tail) = y.2
    rwa [←edge.2]

/-- First-hit exploration of the product is exact for the existence of an
accepted finite source trace. This includes acceptance at the initial state. -/
theorem stopped_iff (r : Reading S A) (m : DFA A Q) (s : S.Term) :
    (∃ last, (StopAtObservation.stopped (goal r m)).MultiStep
      (s,m.step m.start (r.read s)) last ∧ last.2 ∈ m.accept) ↔
      ∃ (t : S.Term) (p : ExecutionPath S s t), r.read s :: letters r p ∈ m.accepts := by
  rw [show (∃ last, (StopAtObservation.stopped (goal r m)).MultiStep
        (s,m.step m.start (r.read s)) last ∧ last.2 ∈ m.accept) ↔ _ from
      StopAtObservation.target_reachable_iff (goal r m) (s,m.step m.start (r.read s))]
  constructor
  · rintro ⟨last, path, accepted⟩
    obtain ⟨p, same⟩ := path_projects r m path
    refine ⟨last.1, p, ?_⟩
    change m.evalFrom (m.step m.start (r.read s)) (letters r p) ∈ m.accept
    rw [same]
    exact accepted
  · rintro ⟨t, p, accepted⟩
    exact ⟨_, path_lifts r m p _, accepted⟩

/-- Retaining a finite history realizes any specified language of finite
observations. Memory and decidability of membership remain parameters. -/
def history (L : Set (List A)) : DFA A (List A) where
  start := []
  step past a := past ++ [a]
  accept := L

theorem eval_history (L : Set (List A)) (past word : List A) :
    (history L).evalFrom past word = past ++ word := by
  induction word generalizing past with
  | nil => simp
  | cons a w ih => simpa [history, DFA.evalFrom_cons, List.append_assoc] using ih (past ++ [a])

theorem accepts_history (L : Set (List A)) : (history L).accepts = L := by
  ext w
  change (history L).evalFrom [] w ∈ L ↔ w ∈ L
  simp [eval_history]

end Mettapedia.GSLT.StoppingMonitor
