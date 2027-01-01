module

public import Mettapedia.Machines.DelayedResult

/-!
# Scheduling private equations

A clause made of constructor equations can be read in several directions.
Decompose matching constructors and take the fields of an exposed input.
When a side has become known, give its value to a fresh slot or compare it
with the other known side. A cycle in the dependencies can leave the
schedule incomplete. It is never a proof of failure.

The source meaning is a system of simultaneous equations in an arbitrary
algebra. A well-ordered schedule returns exactly its visible solutions,
including when a variable occurs in multiple equations. Two admissible
orders agree on the observations they have in common. This is a result
about pure equations. Effects and ordered clause selection are separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.EquationSchedule

open ConstraintPropagation.PrivateEquations
open DelayedResult (Store fields install)

variable {Q V : Type}

inductive Step (Q V : Type) where
  | supply (x : Q) (t : Template Q V)
  | check (a b : Template Q V)

def known (inputs : List Q) (t : Template Q V) := fields t ⊆ inputs

def sameOn (inputs : List Q) (w v : Store Q V) := ∀ i ∈ inputs, w i = v i

theorem read {t : Template Q V} {inputs : List Q} {w v : Store Q V}
    (seen : known inputs t) (agree : sameOn inputs w v) : eval w t = eval v t := by
  induction t with
  | slot i => exact agree i (seen (by simp [fields]))
  | constant => rfl
  | combine f a b ia ib =>
    rw [eval, eval, ia (fun _ h => seen (List.mem_append_left _ h)),
        ib (fun _ h => seen (List.mem_append_right _ h))]

def valid : List Q → List (Step Q V) → Prop
  | _, [] => True
  | g, .supply x t :: more => x ∉ g ∧ known g t ∧ valid (x :: g) more
  | g, .check a b :: more => known g a ∧ known g b ∧ valid g more

def visible : List Q → List (Step Q V) → List Q
  | g, [] => g
  | g, .supply x _ :: more => visible (x :: g) more
  | g, .check _ _ :: more => visible g more

def satisfies (v : Store Q V) : Step Q V → Prop
  | .supply x t => v x = eval v t
  | .check a b => eval v a = eval v b

def solves (v : Store Q V) (plan : List (Step Q V)) := ∀ s ∈ plan, satisfies v s

theorem cons (v : Store Q V) (step : Step Q V) (plan : List (Step Q V)) :
    solves v (step :: plan) ↔ satisfies v step ∧ solves v plan := by
  simp [solves]

variable [DecidableEq Q] [DecidableEq V]

def execute : List (Step Q V) → Store Q V → Option (Store Q V)
  | [], w => some w
  | .supply i t :: more, w => execute more (install i t w)
  | .check a b :: more, w => if eval w a = eval w b then execute more w else none

omit [DecidableEq V] in
theorem supply_iff {g : List Q} {x : Q} {t : Template Q V}
    (fresh : x ∉ g) (ready : known g t) (w v : Store Q V) :
    sameOn (x :: g) (install x t w) v ↔ sameOn g w v ∧ v x = eval v t := by
  constructor
  · intro h
    have old : sameOn g w v := by
      intro i hi
      have ne : i ≠ x := fun e => fresh (e ▸ hi)
      exact (DelayedResult.agrees t w i ne).symm.trans (h i (List.mem_cons_of_mem _ hi))
    have current := h x (by simp)
    rw [install, Function.update_self, read ready old] at current
    exact ⟨old, current.symm⟩
  · rintro ⟨old, eq⟩ i hi
    rcases List.mem_cons.mp hi with rfl | earlier
    · rw [install, Function.update_self, read ready old, eq]
    · have ne : i ≠ x := fun e => fresh (e ▸ earlier)
      exact (DelayedResult.agrees t w i ne).trans (old i earlier)

/-- All and only the solutions of the original equations, with the
variables outside the final context left completely unconstrained. -/
theorem projection {plan : List (Step Q V)} {g : List Q} (ok : valid g plan)
    (w v : Store Q V) :
    (sameOn g w v ∧ solves v plan) ↔
      ∃ result, execute plan w = some result ∧ sameOn (visible g plan) result v := by
  induction plan generalizing w g with
  | nil => simp [execute, visible, solves]
  | cons step more ih =>
    cases step with
    | supply x t =>
      obtain ⟨fresh, ready, later⟩ := ok
      rw [cons, execute, visible, ← ih later, supply_iff fresh ready, satisfies, and_assoc]
    | check a b =>
      obtain ⟨left, right, later⟩ := ok
      rw [cons, execute, visible, satisfies]
      split
      · rename_i h
        rw [← ih later]
        exact ⟨fun z => ⟨z.1,z.2.2⟩, fun z =>
          ⟨z.1,(read left z.1).symm.trans (h.trans (read right z.1)),z.2⟩⟩
      · rename_i h
        simp only [reduceCtorEq, false_and, exists_false, iff_false]
        rintro ⟨agree, test, _⟩
        exact h ((read left agree).trans (test.trans (read right agree).symm))

theorem success {plan : List (Step Q V)} {g : List Q} (ok : valid g plan)
    (w : Store Q V) :
    (∃ result, execute plan w = some result) ↔ ∃ v, sameOn g w v ∧ solves v plan := by
  constructor
  · rintro ⟨result, done⟩
    exact ⟨result, (projection ok w result).mpr ⟨result,done,fun _ _ => rfl⟩⟩
  · rintro ⟨v,hv⟩
    obtain ⟨result,done,_⟩ := (projection ok w v).mp hv
    exact ⟨result,done⟩

theorem unique_visible {plan : List (Step Q V)} {g : List Q} (ok : valid g plan)
    {w v result : Store Q V} (done : execute plan w = some result)
    (inputs : sameOn g w v) (solution : solves v plan) :
    sameOn (visible g plan) result v := by
  obtain ⟨z, hz, eq⟩ := (projection ok w v).mp ⟨inputs,solution⟩
  obtain rfl := Option.some.inj (done.symm.trans hz)
  exact eq

theorem reorder {a b : List (Step Q V)} {g : List Q} (ha : valid g a) (hb : valid g b)
    (perm : a.Perm b) {w u v : Store Q V} (first : execute a w = some u)
    (second : execute b w = some v) : sameOn (visible g a) u v := by
  have facts := (projection hb w v).mpr ⟨v,second,fun _ _ => rfl⟩
  exact unique_visible ha first facts.1 (fun s h => facts.2 s (perm.mem_iff.mp h))

omit [DecidableEq Q] [DecidableEq V] in
theorem swap_iff (v : Store Q V) (i j : Q) :
    satisfies v (.supply i (.slot j)) ↔ satisfies v (.supply j (.slot i)) :=
  eq_comm

/- Each constructor field is forced when the constructor is injective.
Its fields may still share names with each other. -/
omit [DecidableEq Q] [DecidableEq V] in
theorem split_iff (v : Store Q V) (f : V → V → V) (inj : Function.Injective2 f)
    (x : Q) (a b c d : Template Q V) :
    (satisfies v (.supply x (.combine f a b)) ∧ satisfies v (.supply x (.combine f c d))) ↔
      satisfies v (.supply x (.combine f a b)) ∧ satisfies v (.check a c) ∧ satisfies v (.check b d) := by
  simp only [satisfies]
  rw [← field_agreement f inj]
  exact ⟨fun h => ⟨h.1,h.1.symm.trans h.2⟩, fun h => ⟨h.1,h.1.trans h.2⟩⟩

theorem forward_example :
    (execute [.supply 1 (.slot 0), .supply 2 (.slot 1), .check (.slot 2) (.constant 7)]
      (fun i : Nat => if i = 0 then 7 else 0)).map (fun r => r 2) = some 7 := by
  decide

theorem premature :
    let w : Nat → Nat := fun i => if i = 0 then 7 else 0
    execute [.supply 2 (.slot 1), .supply 1 (.slot 0)] w ≠
      execute [.supply 1 (.slot 0), .supply 2 (.slot 1)] w := by
  intro w eq
  have bad := congrFun (Option.some.inj eq) 2
  exact absurd bad (by decide)

theorem no_direction :
    ¬ valid [] ([.supply 0 (.slot 1), .supply 1 (.slot 0)] : List (Step Nat Nat)) ∧
      ∃ v, solves v ([.supply 0 (.slot 1), .supply 1 (.slot 0)] : List (Step Nat Nat)) := by
  refine ⟨?_, fun _ => 0, ?_⟩
  · intro h
    have bad : 1 ∈ ([] : List Nat) := h.2.1 (by simp [fields])
    exact List.not_mem_nil bad
  · simp [solves, satisfies, eval]

end Mettapedia.Machines.EquationSchedule
