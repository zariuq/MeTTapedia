module

public import Mettapedia.Logic.TierZero.QMetagraph.Execution

/-!
# Observations of a search graph

An edge here is one observable event. An infinite producer must supply a
single coherent run of such edges. When a system has silent transitions,
use a relation of finite segments ending in an emission for that question,
and the unabridged step relation for total termination.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Execution

open Mettapedia.Logic

universe u v w
variable {X : Type u} {E : Type v} {A : Type w} (step : X → E → X → Prop)

def Reached (x y : X) := ∃ es, Derives (Rule step) ⟨x,es,y⟩

def Stable (region : X → Prop) :=
  ∀ x e y, region x → step x e y → region y

theorem reached_stable (x : X) : Stable step (Reached step x) := by
  rintro y e z ⟨es,d⟩ h
  exact ⟨es ++ [e],derives_iff.mpr ((derives_iff.mp d).append (.next h (.idle z)))⟩

theorem safety_iff (x : X) (safe : X → Prop) :
    (∀ y, Reached step x y → safe y) ↔
      ∃ inv : X → Prop, inv x ∧ Stable step inv ∧ ∀ y, inv y → safe y := by
  constructor
  · intro h
    exact ⟨Reached step x,⟨[],derives_iff.mpr (.idle x)⟩,reached_stable step x,h⟩
  · rintro ⟨inv,start,stable,finish⟩ y ⟨es,d⟩
    apply finish
    have path := derives_iff.mp d
    clear d
    induction path with
    | idle => exact start
    | next h _ ih => exact ih (stable _ _ _ start h)

def Answer (report : X → A → Prop) (x : X) (a : A) :=
  ∃ y, Reached step x y ∧ report y a

/-- An exact answer set needs two kinds of evidence. Witnesses establish
positive results. A closed over-approximation excludes missing answers.
This set observation forgets multiplicities and order. -/
theorem exact_answers_iff (report : X → A → Prop) (x : X) (found : A → Prop) :
    (∀ a, found a ↔ Answer step report x a) ↔
      (∀ a, found a → Answer step report x a) ∧
      ∃ inv : X → Prop, inv x ∧ Stable step inv ∧
        ∀ y, inv y → ∀ a, report y a → found a := by
  rw [← safety_iff step x (fun y => ∀ a, report y a → found a)]
  constructor
  · intro h
    exact ⟨fun a => (h a).mp, fun y r a t => (h a).mpr ⟨y,r,t⟩⟩
  · rintro ⟨witness,cover⟩ a
    exact ⟨witness a, fun ⟨y,r,t⟩ => cover y r a t⟩

def Terminates (x : X) := Acc (fun y x => ∃ e, step x e y) x

def Productive (x : X) :=
  ∃ state : Nat → X, state 0 = x ∧ ∀ n, ∃ e, step (state n) e (state (n+1))

theorem termination_iff (x : X) : Terminates step x ↔ ¬ Productive step x := by
  classical
  constructor
  · intro finite
    induction finite with
    | intro x _ ih =>
      rintro ⟨s,rfl,h⟩
      exact ih _ (h 0) ⟨fun n => s (n+1),rfl,fun n => h (n+1)⟩
  · intro bounded
    by_contra fails
    let bad := {y // ¬ Terminates step y}
    have next (y : bad) : ∃ z : bad, ∃ e, step y.val e z.val := by
      by_contra none
      apply y.property
      refine Acc.intro _ fun z edge => ?_
      by_contra again
      exact none ⟨⟨z,again⟩,edge⟩
    let s (n : Nat) : bad := Nat.rec ⟨x,fails⟩ (fun _ y => (next y).choose) n
    exact bounded ⟨fun n => (s n).val,rfl,fun n => (next (s n)).choose_spec⟩

/- Finite branching is not assumed. At the root one can choose any
countdown length. Every individual execution still terminates. -/
namespace Countdown

inductive tick : Option Nat → Nat → Option Nat → Prop where
  | choose (n) : tick none n (some n)
  | count (n) : tick (some (n+1)) n (some n)

theorem stops : Terminates tick none := by
  refine Acc.intro _ ?_
  rintro y ⟨e,h⟩
  cases h with
  | choose =>
    induction e with
    | zero =>
      refine Acc.intro _ ?_
      rintro z ⟨_,h⟩
      cases h
    | succ n ih =>
      refine Acc.intro _ ?_
      rintro z ⟨_,h⟩
      cases h
      exact ih

theorem arbitrarily_long (n : Nat) :
    ∃ es, es.length = n + 1 ∧ Derives (Rule tick) ⟨none,es,some 0⟩ := by
  have aux (k : Nat) : ∃ es, List.length es = k ∧ Run tick (some k) es (some 0) := by
    induction k with
    | zero => exact ⟨[],rfl,.idle _⟩
    | succ k ih =>
      obtain ⟨es,eq,h⟩ := ih
      exact ⟨k :: es, by simp [eq], .next (.count k) h⟩
  obtain ⟨es,eq,h⟩ := aux n
  exact ⟨n :: es,by simp [eq],derives_iff.mpr (.next (.choose n) h)⟩

end Countdown
end Mettapedia.Logic.TierZero.QMetagraph.Execution
