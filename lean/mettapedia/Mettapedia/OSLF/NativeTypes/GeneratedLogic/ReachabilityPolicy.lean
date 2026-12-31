module

public import Mettapedia.GSLT.Core.InevitableCompletions
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Inevitable

/-!
# Forcing a visit to a goal

A turn belongs either to the controller or to its environment. A policy
may keep one successor at a controller turn and must keep every reply of
the environment. The observation only distinguishes successor states.

The least fixed point below is the upper completion of a partial relation
in which exactly the environment's moves are required. The favorable
completion supplies one positional policy for the whole winning region.
Its optional moves go to earlier approximants, so the choices fit together
even on a cyclic graph. No finiteness hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.GSLT.InevitableObservation

variable {X : Type*} {n : ℕ}

/-- A partial choice of successor at each controller state. An undefined
choice outside the goal cannot witness progress. -/
structure ReachabilityPolicy (step : X → X → Prop) (ours : X → Prop) where
  play : X → X → Prop
  legal : ∀ {x y}, play x y → step x y
  replies : ∀ {x y}, ¬ours x → step x y → play x y
  single : ∀ {x y z}, ours x → play x y → play x z → y = z

/-- At our turns use a diamond. At other turns demand an enabled move
and a box, to exclude a deadlock away from the goal. -/
def Formula.canForce (label : StepLabel) (ours theirs goal : Formula n) : Formula n :=
  .mu (.or (goal.rename Fin.succ)
    (.or (.and (ours.rename Fin.succ) (.possibly label (.var 0)))
      (.and (theirs.rename Fin.succ)
        (.and (.possibly label .top) (.necessarily label (.var 0))))))

namespace NativeStructure

variable (S : NativeStructure X) (env : Env X n) (label : StepLabel)
    (ours theirs goal : Formula n)

/-- Ownership and the goal are observed in the original structure. -/
def turnBounds : Bounds X where
  required x y := ¬S.sat env ours x ∧ S.step x label y
  permitted x y := S.step x label y
  certain := S.sat env goal
  possible := S.sat env goal
  allowed e := e.2
  consistent := id

variable (turns : ∀ x y, S.step x label y → (S.sat env theirs x ↔ ¬S.sat env ours x))

include turns in
theorem sat_canForce_iff_upper (s : X) :
    S.sat env (.canForce label ours theirs goal) s ↔
      s ∈ (S.turnBounds env label ours goal).upper.lfp := by
  let B := S.turnBounds env label ours goal
  have weaken (A : Set X) (p : Formula n) (x : X) :
      S.sat (env.extend A) (p.rename Fin.succ) x ↔ S.sat env p x :=
    S.sat_rename Fin.succ p (env.extend A) x
  constructor
  · intro win
    refine win B.upper.lfp fun x body => ?_
    apply B.upper.map_lfp.le
    rcases body with hit | ⟨mine,y,e,progress⟩ | ⟨_,⟨y,e,_⟩,all⟩
    · exact .inl ((weaken _ goal x).mp hit)
    · exact .inr ⟨⟨y,e,progress⟩,fun _ a => (a.1 ((weaken _ ours x).mp mine)).elim⟩
    · exact .inr ⟨⟨y,e,all y e⟩,fun z a => all z a.2⟩
  · intro win A closed
    refine B.upper.lfp_le (a := A) (fun x entry => closed x ?_) win
    rcases entry with hit | ⟨⟨y,e,progress⟩,all⟩
    · exact .inl ((weaken A goal x).mpr hit)
    · by_cases mine : S.sat env ours x
      · exact .inr (.inl ⟨(weaken A ours x).mpr mine,y,e,progress⟩)
      · exact .inr (.inr ⟨(weaken A theirs x).mpr ((turns x y e).mpr mine),
          ⟨y,e,True.intro⟩,fun z a => all z ⟨mine,a⟩⟩)

include turns in
/-- One policy works simultaneously at all winning states, even if the
environment can make infinitely many different replies. -/
theorem uniform_reachability_policy :
    ∃ p : ReachabilityPolicy (fun x y => S.step x label y) (S.sat env ours),
      ∀ s, S.sat env (.canForce label ours theirs goal) s ↔
        Inevitable p.play (S.sat env goal) s := by
  let B := S.turnBounds env label ours goal
  refine ⟨⟨B.favorable.step, B.favorable.respects,
    fun other move => B.favorable.retains ⟨other,move⟩, ?_⟩, fun s =>
    (S.sat_canForce_iff_upper env label ours theirs goal turns s).trans B.favorable_iff.symm⟩
  intro x y z mine left right
  exact B.extra_unique x (left.resolve_left fun e => e.1 mine)
    (right.resolve_left fun e => e.1 mine)

include turns in
theorem sat_canForce_iff_policy (s : X) :
    S.sat env (.canForce label ours theirs goal) s ↔
      ∃ p : ReachabilityPolicy (fun x y => S.step x label y) (S.sat env ours),
        Inevitable p.play (S.sat env goal) s := by
  constructor
  · obtain ⟨p,good⟩ := S.uniform_reachability_policy env label ours theirs goal turns
    exact fun h => ⟨p,(good s).mp h⟩
  · rintro ⟨p,win⟩
    apply (S.sat_canForce_iff_upper env label ours theirs goal turns s).mpr
    let B := S.turnBounds env label ours goal
    let C : B.Completion :=
      { step := p.play, goal := S.sat env goal
        retains := fun h => p.replies h.1 h.2, respects := p.legal
        positive := id, negative := id }
    exact B.mem_upper C win

include turns in
/-- A losing region avoids the goal. No controller move escapes it.
At other states the environment may stay inside or be stuck. -/
theorem cannot_force_iff_trap (s : X) :
    ¬S.sat env (.canForce label ours theirs goal) s ↔
      ∃ bad : Set X, s ∈ bad ∧ ∀ x ∈ bad, ¬S.sat env goal x ∧
        ((¬S.sat env ours x ∧ ∃ y, S.step x label y ∧ y ∈ bad) ∨
          ∀ y, S.step x label y → y ∈ bad) := by
  rw [S.sat_canForce_iff_upper env label ours theirs goal turns,
    (S.turnBounds env label ours goal).refuted_iff]
  apply exists_congr
  intro bad
  apply and_congr_right
  intro _
  unfold Bounds.Obstruction
  simp only [turnBounds, and_assoc, exists_and_left]

end NativeStructure
end Mettapedia.OSLF.NativeTypes.GeneratedLogic
