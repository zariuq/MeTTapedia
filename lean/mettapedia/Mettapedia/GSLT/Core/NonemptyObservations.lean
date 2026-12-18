module

public import Mettapedia.GSLT.Core.InevitableObservation

/-!
# What is preserved by nonempty blocks of steps

An infinite sequence of nonempty finite paths has a refinement to
an infinite ordinary execution. The original visits are retained at
a strictly increasing sequence of times.

Inevitability is more sensitive. An entire finite path can skip the
only successful state on a run. Stopping at the goal before grouping
steps is exact for every predicate. Without such a stop it suffices
that reaching the goal is persistent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.NonemptyObservations

open Relation (TransGen ReflTransGen)
open InevitableObservation (Inevitable before cut_iff)

universe u

variable {X : Type u} {R : X → X → Prop} {x y : X}

theorem finite (p : TransGen R x y) :
    ∃ (len : Nat) (path : Nat → X), 0 < len ∧ path 0 = x ∧ path len = y ∧
      ∀ i < len, R (path i) (path (i+1)) := by
  induction p using TransGen.head_induction_on with
  | @single a step =>
    refine ⟨1,(fun i => Nat.casesOn i a (fun _ => y)),by decide,rfl,rfl,?_⟩
    intro i lt
    have : i = 0 := by omega
    subst i
    exact step
  | @head a b step _ ih =>
    obtain ⟨m,run,_,first,last,all⟩ := ih
    refine ⟨m+1,(fun i => Nat.casesOn i a run),Nat.zero_lt_succ _,rfl,last,?_⟩
    intro i lt
    cases i with
    | zero => change R a (run 0); rwa [first]
    | succ i => exact all i (Nat.lt_of_succ_lt_succ lt)

private theorem intervals {f : Nat → Nat} (start : f 0 = 0) (mono : StrictMono f) (t : Nat) :
    ∃ i, f i ≤ t ∧ t < f (i+1) := by
  induction t with
  | zero => exact ⟨0,start.le,by rw [← start]; exact mono (by omega)⟩
  | succ t ih =>
    obtain ⟨i,left,right⟩ := ih
    by_cases next : t+1 < f (i+1)
    · exact ⟨i,by omega,next⟩
    · exact ⟨i+1,by omega,lt_of_le_of_lt (by omega) (mono (Nat.lt_succ_self _))⟩

/-- All visits are realized in the same execution. The first marked
visit occurs at time zero. -/
theorem refine_stream (visits : Nat → X) (advance : ∀ i, TransGen R (visits i) (visits (i+1))) :
    ∃ (path : Nat → X) (times : Nat → Nat), StrictMono times ∧ times 0 = 0 ∧ (∀ i, path (times i) = visits i) ∧
      ∀ t : Nat, R (path t) (path (t+1)) := by
  choose len segments ok using fun i => finite (advance i)
  let time (i : Nat) := Nat.rec (motive := fun _ => Nat) 0 (fun j t => t + len j) i
  have next (i) : time (i+1) = time i + len i := rfl
  have mono : StrictMono time := strictMono_nat_of_lt_succ fun i => by
    rw [next]
    exact Nat.lt_add_of_pos_right (ok i).1
  choose atTime located using fun t => intervals (f := time) rfl mono t
  have here {i t} (lo : time i ≤ t) (hi : t < time (i+1)) : atTime t = i := by
    have left : i < atTime t + 1 := mono.lt_iff_lt.mp (lt_of_le_of_lt lo (located t).2)
    have right : atTime t < i + 1 := mono.lt_iff_lt.mp (lt_of_le_of_lt (located t).1 hi)
    omega
  let path (t) := segments (atTime t) (t - time (atTime t))
  have visits_kept (i) : path (time i) = visits i := by
    unfold path
    rw [here le_rfl (mono (Nat.lt_succ_self i)),Nat.sub_self]
    exact (ok i).2.1
  refine ⟨path,time,mono,rfl,visits_kept,?_⟩
  intro t
  let i := atTime t
  have left : time i ≤ t := (located t).1
  have right : t < time (i+1) := (located t).2
  have lenlt : t - time i < len i := by rw [next] at right;omega
  have edge := (ok i).2.2.2 (t - time i) lenlt
  change R (segments i (t - time i)) (path (t+1))
  suffices path (t+1) = segments i (t - time i + 1) by rwa [this]
  by_cases cut : t+1 = time (i+1)
  · have during : t - time i + 1 = len i := by rw [next] at cut; omega
    rw [during,(ok i).2.2.1,cut]
    exact visits_kept (i+1)
  · have same := here (le_trans left (Nat.le_succ t)) (show t+1 < time (i+1) by omega)
    simp only [path,same,show t+1 - time i = t - time i + 1 by omega]

theorem streams (x : X) :
    (∃ run : Nat → X, run 0 = x ∧ ∀ i, TransGen R (run i) (run (i+1))) ↔
      ∃ run : Nat → X, run 0 = x ∧ ∀ i, R (run i) (run (i+1)) := by
  constructor
  · rintro ⟨run,start,step⟩
    obtain ⟨path,times,_,zero,kept,adv⟩ := refine_stream run step
    exact ⟨path,by rw [← zero,kept,start],adv⟩
  · rintro ⟨run,start,step⟩
    exact ⟨run,start,fun i => .single (step i)⟩

theorem inevitable {P : X → Prop} (persistent : ∀ u v, R u v → P u → P v) :
    Inevitable (TransGen R) P x ↔ Inevitable R P x := by
  constructor
  · intro yes
    induction yes with
    | hit ok => exact .hit ok
    | progress enabled _ ih =>
      obtain ⟨y,step⟩ := enabled
      obtain ⟨z,edge,_⟩ := TransGen.head'_iff.mp step
      exact .progress ⟨z,edge⟩ fun z h => ih z (.single h)
  · intro yes
    suffices Inevitable (TransGen R) P x ∧ ∀ y, TransGen R x y → Inevitable (TransGen R) P y from
      this.1
    induction yes with
    | hit ok =>
      refine ⟨.hit ok,fun y steps => .hit ?_⟩
      induction steps with
      | single h => exact persistent _ _ h ok
      | tail _ h ih => exact persistent _ _ h ih
    | @progress z enabled _ ih =>
      obtain ⟨y,first⟩ := enabled
      have all : ∀ t, TransGen R z t → Inevitable (TransGen R) P t := by
        intro t run
        induction run using TransGen.head_induction_on with
        | single h => exact (ih _ h).1
        | head h rest _ => exact (ih _ h).2 _ rest
      exact ⟨.progress ⟨y,.single first⟩ all,all⟩

theorem stopped (P : X → Prop) (x : X) :
    Inevitable (TransGen (before R P)) P x ↔ Inevitable R P x :=
  (inevitable (fun _ _ h hit => False.elim (h.1 hit))).trans (cut_iff _)

/-- A run can cross the only successful state in one block. -/
example :
    let edge := fun i j : Nat => i < 2 ∧ j = i + 1
    Inevitable edge (· = 1) 0 ∧ ¬ Inevitable (TransGen edge) (· = 1) 0 := by
  intro edge
  have a : edge 0 1 := ⟨by decide,rfl⟩
  have b : edge 1 2 := ⟨by decide,rfl⟩
  refine ⟨.progress ⟨1,a⟩ (fun _ h => .hit h.2),?_⟩
  intro must
  cases must with
  | hit eq => contradiction
  | progress _ all =>
    have last := all 2 (.tail (.single a) b)
    cases last with
    | hit eq => contradiction
    | progress enabled _ =>
      obtain ⟨_,path⟩ := enabled
      obtain ⟨_,h,_⟩ := TransGen.head'_iff.mp path
      exact (Nat.lt_irrefl 2) h.1

#print axioms refine_stream
#print axioms inevitable
#print axioms stopped

end Mettapedia.GSLT.NonemptyObservations
