module

public import Mettapedia.Computability.FiniteIteration

/-!
# Alternation on a finite deterministic system

A report should change at each active state. Inactive states are
absorbing. A binary report works exactly in the absence of an odd
return at an active state, and it suffices to check short returns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.FiniteOrbitColouring

open Function FiniteIteration

variable {X : Type} [Finite X] (f : X → X) (active : X → Prop)

def Alternates (colour : X → Bool) : Prop :=
  ∀ x, active x → colour x ≠ colour (f x)

def ReturnsEven : Prop :=
  ∀ x, active x → ∀ n : ℕ, IsPeriodicPt f n x → n % 2 = 0

def ShortReturnsEven : Prop :=
  ∀ x, active x → ∀ n : ℕ, n ≤ Nat.card X → IsPeriodicPt f n x → n % 2 = 0

private def recurrent (x : X) : Set X :=
  {y | y ∈ periodicPts f ∧ ∃ i : ℕ, f^[i] x = y}

theorem orbit_bound (x : X) :
    ∃ a d, 0 < d ∧ a + d ≤ Nat.card X ∧ IsPeriodicPt f d (f^[a] x) :=
  orbit ⟨X,inferInstance,f,x⟩

private theorem inhabited_orbit (x : X) : (recurrent f x).Nonempty := by
  obtain ⟨a,d,pos,_,period⟩ := orbit_bound f x
  exact ⟨f^[a] x,mk_mem_periodicPts pos period,a,rfl⟩

omit [Finite X] in
private theorem recurrent_step (x : X) : recurrent f (f x) = recurrent f x := by
  ext y
  constructor
  · rintro ⟨per,i,rfl⟩
    exact ⟨per,i+1,iterate_succ_apply f i x⟩
  · rintro ⟨per,i,rfl⟩
    refine ⟨per,?_⟩
    cases i with
    | succ i => exact ⟨i,(iterate_succ_apply f i x).symm⟩
    | zero =>
      obtain ⟨_|k,pos,period⟩ := per
      · omega
      exact ⟨k, (iterate_succ_apply f k x).symm.trans period⟩

/-- Choose the same anchor for all starts on an eventual cycle. -/
private noncomputable def anchor (x : X) : X := (inhabited_orbit f x).choose

private theorem fixed_anchor (x : X) : anchor f (f x) = anchor f x := by
  unfold anchor
  have equate {A B : Set X} (s : A.Nonempty) (t : B.Nonempty) (eq : A = B) :
      s.choose = t.choose := by subst B; rfl
  exact equate _ _ (recurrent_step f x)

private theorem arrives (x : X) : ∃ n : ℕ, f^[n] x = anchor f x :=
  (inhabited_orbit f x).choose_spec.2

open Classical in
private noncomputable def distance (x : X) : ℕ := Nat.find (arrives f x)

private theorem hit (x : X) : f^[distance f x] x = anchor f x := by
  classical
  exact Nat.find_spec (arrives f x)

private theorem first (x : X) (n : ℕ) (h : f^[n] x = anchor f x) :
    distance f x ≤ n := by
  classical
  exact Nat.find_min' (arrives f x) h

private theorem distance_step (x : X) :
    distance f x = distance f (f x) + 1 ∨
      (distance f x = 0 ∧ IsPeriodicPt f (distance f (f x)+1) x) := by
  have next : f^[distance f (f x)+1] x = anchor f x := by
    rw [iterate_succ_apply,hit,fixed_anchor]
  have reaches := hit f x
  have upper := first f x _ next
  cases h : distance f x with
  | zero =>
    rw [h,iterate_zero_apply] at reaches
    exact .inr ⟨rfl,next.trans reaches.symm⟩
  | succ n =>
    rw [h,iterate_succ_apply,← fixed_anchor f x] at reaches
    have := first f (f x) n reaches
    exact .inl (by omega)

theorem exists_colour (ok : ReturnsEven f active) :
    ∃ colour, Alternates f active colour := by
  refine ⟨fun x => decide (distance f x % 2 = 1),?_⟩
  intro x hx eq
  have same := decide_eq_decide.mp eq
  rcases distance_step f x with before|⟨atAnchor,cycle⟩
  · omega
  · have := ok x hx _ cycle
    omega

omit [Finite X] in
theorem returns_even (stops : ∀ x, ¬active x → f x = x) {colour : X → Bool}
    (ok : Alternates f active colour) : ReturnsEven f active := by
  intro x hx n period
  by_cases zero : n = 0
  · rw [zero]
  have live (i : ℕ) : active (f^[i] x) := by
    by_contra silent
    have stuck : IsFixedPt f (f^[i] x) := stops _ silent
    have fixed : IsFixedPt f x :=
      isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate (mk_mem_periodicPts
        (by omega : 0 < n) period) (stuck.isPeriodicPt 1)
    exact silent ((show f^[i] x = x from fixed.isPeriodicPt i).symm ▸ hx)
  have parity (i : ℕ) : colour (f^[i] x) = colour x ↔ i % 2 = 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have change := ok _ (live i)
      rw [iterate_succ_apply']
      cases a : colour (f^[i] x) <;> cases b : colour (f (f^[i] x)) <;>
        cases c : colour x <;> simp [a,b,c] at ih change ⊢ <;> omega
  exact (parity n).mp (congrArg colour period)

theorem short_iff : ShortReturnsEven f active ↔ ReturnsEven f active := by
  refine ⟨?_,fun h x hx n _ cycle => h x hx n cycle⟩
  intro small x hx n cycle
  by_cases zero : n = 0
  · rw [zero]
  obtain ⟨a,d,pos,space,here⟩ := orbit_bound f x
  have bound := here.minimalPeriod_le pos
  rw [minimalPeriod_apply_iterate (mk_mem_periodicPts (by omega : 0 < n) cycle)] at bound
  have ev := small x hx _ (by omega : minimalPeriod f x ≤ Nat.card X)
    (isPeriodicPt_minimalPeriod f x)
  exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero ev).trans cycle.minimalPeriod_dvd)

theorem criterion (stops : ∀ x, ¬active x → f x = x) :
    (∃ colour, Alternates f active colour) ↔ ShortReturnsEven f active := by
  rw [short_iff]
  exact ⟨fun ⟨_,ok⟩ => returns_even f active stops ok, exists_colour f active⟩

section Examples

def walk : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | _ => 0

theorem no_self_edges : ∀ i, walk i ≠ i := by decide

theorem no_two_colours :
    ¬ ∃ colour, Alternates walk (fun i => walk i ≠ i) colour := by
  intro h
  have wrong := (criterion walk (fun i => walk i ≠ i) (by simp)).mp h 0 (by decide) 3
    (by rw [Nat.card_fin]) (by decide)
  exact (by decide : (3:ℕ) % 2 ≠ 0) wrong

theorem two_cycle :
    Alternates Bool.not (fun i => (!i) ≠ i) id := by
  intro x _
  cases x <;> decide

end Examples

end Mettapedia.Computability.FiniteOrbitColouring
