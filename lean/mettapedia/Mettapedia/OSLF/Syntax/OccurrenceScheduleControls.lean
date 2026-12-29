module

public import Mettapedia.OSLF.Syntax.OccurrenceSchedules

/-!
# Same final state, different ordered assignments

Two sites can run in either order. The first takes two steps and the
second takes one. Both sites use the very same rule. The rule labels
alone conceal which firing came second.

In this example one use of an active slot is also necessary to preserve
the exact firing. Counting outputs survives the equations and distinguishes
a single use from both duplication and erasure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.IndependentOccurrences.Controls

open ParallelFragment

abbrev Proc := Term psig [] PSrt.proc
abbrev label : Fin dropping.rules.length := ⟨0, by decide⟩
abbrev pairCtx : Ctx psig := [PSrt.proc, PSrt.proc]

def drop (x y : Proc) : dropping.LocatedStep label
    (dropping.state (parT x y)) (dropping.state x) where
  root := ⟨fun i => i.elim0, sub2 x y⟩
  location := LinearClass.ofContext ac1 .hole
  before := rfl
  after := rfl

def left : Slot pairCtx := ⟨_, .zero⟩
def right : Slot pairCtx := ⟨_, .succ .zero⟩

def shell : Term psig pairCtx PSrt.proc :=
  .op POp.par (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))

def firstJob : Job dropping PSrt.proc :=
  ⟨_, _, _,
    .cons (drop (parT (u 0) (u 1)) (u 2)) (.cons (drop (u 0) (u 1)) (.nil _))⟩

def secondJob : Job dropping PSrt.proc :=
  ⟨_, _, _, .cons (drop (u 1) (u 2)) (.nil _)⟩

def jobs : Work dropping pairCtx
  | ⟨_, .zero⟩ => firstJob
  | ⟨_, .succ .zero⟩ => secondJob
  | ⟨_, .succ (.succ v)⟩ => nomatch v

def initial := parT (parT (parT (u 0) (u 1)) (u 2)) (parT (u 1) (u 2))
def result := parT (u 0) (u 1)

theorem initial_state : fill shell (starts jobs) = dropping.state initial := by
  apply fill_eq shell (starts jobs)
    (sub2 (parT (parT (u 0) (u 1)) (u 2)) (parT (u 1) (u 2)))
  intro s v
  match v with
  | .zero => rfl
  | .succ .zero => rfl
  | .succ (.succ w) => nomatch w

theorem final_state : fill shell (finishes jobs) = dropping.state result := by
  apply fill_eq shell (finishes jobs) (sub2 (u 0) (u 1))
  intro s v
  match v with
  | .zero => rfl
  | .succ .zero => rfl
  | .succ (.succ w) => nomatch w

theorem three_orders :
    accepts shell jobs [left,left,right] = true ∧
    accepts shell jobs [left,right,left] = true ∧
    accepts shell jobs [right,left,left] = true := by decide +kernel

theorem incorrect_counts :
    accepts shell jobs [left,right] = false ∧
    accepts shell jobs [right,left,right] = false := by decide +kernel

def observations (w : List (Slot pairCtx)) :=
  (weave jobs w).map fun e => countOut 1 e.2.2.target

theorem different_evidence :
    observations [left,left,right] = [1,0,1] ∧
    observations [left,right,left] = [1,1,0] := by decide +kernel

/-- All three schedules reach the same class. The witness contains the
ordered assignments, including which of the two left firings occurred. -/
theorem runs (order : List (Slot pairCtx)) (ok : accepts shell jobs order = true) :
    ∃ p : dropping.LocatedPath ((weave jobs order).map fun e => e.2.1)
        (dropping.state initial) (dropping.state result),
      p.roots = (weave jobs order).map Prod.snd := by
  rw [← initial_state, ← final_state]
  obtain ⟨p, roots, _, _⟩ := accepted_history shell jobs order ok
  exact ⟨p, roots⟩

/-- The selected individual firing removes exactly one occurrence of the
output on channel one. Plugging into a general term multiplies the change
by its hole count. -/
theorem change : ∀ K : Term psig [PSrt.proc] PSrt.proc,
    countOut 1 (inst K (parT (u 0) (u 1))) = countOut 1 (inst K (u 0)) + holeCount K
  | .var .zero => by decide +kernel
  | .var (.succ v) => nomatch v
  | .op POp.nul .nil => rfl
  | .op (POp.out n) .nil => rfl
  | .op POp.par (.cons x (.cons y .nil)) => by
      let a := parT (u 0) (u 1)
      change countOut 1 (parT (inst x a) (inst y a)) =
        countOut 1 (parT (inst x (u 0)) (inst y (u 0))) + (holeCount x + (holeCount y + 0))
      dsimp only [a]
      rw [countOut_par, countOut_par, change x, change y]
      omega
termination_by K => termSize K
decreasing_by all_goals simp only [termSize, argsSize]; omega

/-- A sharpness test for the occurrence hypothesis. Even equality
modulo associativity, commutativity and the unit cannot make the change
of two copies into one occurrence of this assignment. -/
theorem exact_use (K : Term psig [PSrt.proc] PSrt.proc) :
    (∃ e : dropping.LocatedStep label
       (dropping.state (inst K (parT (u 0) (u 1)))) (dropping.state (inst K (u 0))),
       e.root = (drop (u 0) (u 1)).root) ↔ holeCount K = 1 := by
  constructor
  · rintro ⟨⟨root, location, before, after⟩, eq⟩
    change root = _ at eq
    subst root
    obtain ⟨L, rfl⟩ := LinearClass.representative _ location
    have old : EqClosure ac1 (inst L.toTerm (parT (u 0) (u 1))) (inst K (parT (u 0) (u 1))) :=
      Quotient.exact before
    have new : EqClosure ac1 (inst L.toTerm (u 0)) (inst K (u 0)) := Quotient.exact after
    have h := countOut_invariant 1 old
    rw [change, change, countOut_invariant 1 new, L.holeCount_toTerm] at h
    exact (Nat.add_left_cancel h).symm
  · intro one
    obtain ⟨L, rfl⟩ := LinCtx.exists_linCtx_of_holeCount K one
    exact ⟨(drop (u 0) (u 1)).place (LinearClass.ofContext ac1 L), rfl⟩

def copied : Term psig [PSrt.proc] PSrt.proc :=
  .op POp.par (.cons (.var .zero) (.cons (.var .zero) .nil))

theorem copied_cannot_fire_once :
    ¬ ∃ e : dropping.LocatedStep label
       (dropping.state (inst copied (parT (u 0) (u 1)))) (dropping.state (inst copied (u 0))),
       e.root = (drop (u 0) (u 1)).root := by
  rw [exact_use]
  decide +kernel

end Mettapedia.OSLF.Binding.IndependentOccurrences.Controls
