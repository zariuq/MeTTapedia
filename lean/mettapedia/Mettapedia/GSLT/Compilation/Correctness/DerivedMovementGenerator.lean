module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementInspection

/-!
# Recognizing productive finite controllers

The data are finite tables of already checked path blocks. A control
register selects the next block. Check all connections, the whole
declared alphabet and its closure under revision. A separate bounded
test detects a recurring firing on the trajectory from the given seed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

structure Generator (X : Object) (α : Type) where
  start : α
  next : α → α
  block : α → Path X.stage

namespace Generator

variable {X : Object} {α : Type} [Fintype α] (g : Generator X α)

def register (i : ℕ) := g.next^[i] g.start
def Joins := ∀ j, (g.block j).finish = (g.block (g.next j)).start

instance : Decidable g.Joins := by unfold Joins;infer_instance

def Emits := ∀ n, ∃ i, n ≤ i ∧ ¬ Silent (g.block (g.register i)).steps

def after : Option ℕ × ℕ := Orbit.inspect g.next
  (fun a => decide (Silent (g.block a).steps)) (Fintype.card α) (g.register (Fintype.card α))

theorem productive : g.after.1.isSome ↔ g.Emits := by
  rw [Option.isSome_iff_ne_none,after,Ne,Orbit.passed,Emits,register]
  have recurring := Orbit.recurring g.next g.start (fun a => ¬ Silent (g.block a).steps)
  simp only [decide_eq_true_eq,register] at recurring ⊢
  rw [recurring]
  push Not
  rfl

theorem upper : g.after.2 ≤ Fintype.card α := (Orbit.used ..).1

def Compatible (r : Revision X) (S : Finset Command) :=
  (∀ a ∈ S, r.edit a ∈ S) ∧ ∀ j, ∀ c ∈ (g.block j).steps, c ∈ S

instance (r : Revision X) (S : Finset Command) : Decidable (g.Compatible r S) := by
  unfold Compatible
  infer_instance

variable (r : Revision X) (S : Finset Command)

def accepts : Bool := decide (g.Joins ∧ g.Compatible r S) && g.after.1.isSome

theorem recognized : g.accepts r S ↔ g.Joins ∧ g.Compatible r S ∧ g.Emits := by
  rw [accepts,Bool.and_eq_true,decide_eq_true_eq,g.productive,and_assoc]

def unfoldRun (h : g.accepts r S) : Stream X := by
  have ok := (g.recognized r S).mp h
  refine ⟨⟨fun i => (g.block (g.register i)).start,fun i => (g.block (g.register i)).steps,?_⟩,
    ok.2.2⟩
  intro i
  have linked : (g.block (g.register i)).finish = (g.block (g.register (i+1))).start := by
    rw [register,register,Function.iterate_succ_apply']
    exact ok.1 _
  rw [← linked]
  exact (g.block (g.register i)).checked

theorem covers (h : g.accepts r S) : Revision.Drawn S (g.unfoldRun r S h) :=
  fun i => ((g.recognized r S).mp h).2.1.2 (g.register i)

def shift (j : α) : Generator X α := {g with start := j}

theorem suffix (h : g.accepts r S) (n : ℕ) :
    (g.shift (g.register n)).accepts r S := by
  obtain ⟨joins,closed,alive⟩ := (g.recognized r S).mp h
  refine ((g.shift _).recognized ..).mpr ⟨joins,closed,?_⟩
  intro k
  obtain ⟨i,ge,visible⟩ := alive (k+n)
  refine ⟨i-n,by omega,?_⟩
  change ¬ Silent (g.block (g.next^[i-n] (g.next^[n] g.start))).steps
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega)]
  exact visible

theorem shift_agrees (h : g.accepts r S) (n i : ℕ) :
    ((g.shift (g.register n)).unfoldRun r S (g.suffix r S h n)).val.part i =
    (g.unfoldRun r S h).val.part (n+i) := by
  change (g.block (g.next^[i] (g.next^[n] g.start))).steps =
    (g.block (g.next^[n+i] g.start)).steps
  rw [← Function.iterate_add_apply,Nat.add_comm]

end Generator

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
