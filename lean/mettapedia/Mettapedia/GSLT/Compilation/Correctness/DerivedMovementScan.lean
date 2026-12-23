module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementCredit
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementSingle

/-!
# Extract the silent graph by running each listed instruction

Each row holds a checked input and a key. Failed requests yield no edge.
A silent choice contributes its edge even if other keys for the same
input are visible. The test is exact on this policy. For a larger
policy a reported cycle still witnesses a loss of progress.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Cycle

variable {X Y : Object} {κ : Type} (r : Reader X Y κ)

abbrev Plans (X : Object) (κ : Type) := List (Ticket X × κ)

def issued (t : Ticket X × κ) (ys : Word) : Prop :=
  ∃ a, r.read t.1 t.2 = some a ∧ a.steps = ys

def policy (ts : Plans X κ) : Map X Y where
  term := r.term
  sends c ys := ∃ t ∈ ts, t.1.val = c ∧ issued r t ys
  source := by rintro c _ ⟨t,_,rfl,_⟩;exact t.1.property
  image := by rintro c _ ⟨t,_,rfl,a,_,rfl⟩;exact a.checked
  quiet := by rintro c _ ⟨_,_,rfl,a,_,rfl⟩;exact a.quiet

def scan (ts : Plans X κ) : Word :=
  ts.filterMap fun t => do
    let a ← r.read t.1 t.2
    guard (Silent a.steps)
    return t.1.val

theorem covers (ts : Plans X κ) : Covers (policy r ts) (scan r ts) := by
  intro c
  rw [scan,List.mem_filterMap]
  constructor
  · rintro ⟨t,mem,hit⟩
    obtain ⟨a,yes,v⟩ := Option.bind_eq_some_iff.mp hit
    by_cases quiet : Silent a.steps
    · simp [guard,quiet] at v
      exact ⟨a.steps,⟨t,mem,v,_,yes,rfl⟩,quiet⟩
    · simp [guard,quiet] at v
  rintro ⟨_,⟨t,mem,rfl,a,yes,rfl⟩,quiet⟩
  exact ⟨t,mem,by simp [yes,guard,quiet]⟩

def safe (ts : Plans X κ) := !risk (scan r ts)

theorem exact (ts : Plans X κ) : safe r ts ↔ (policy r ts).PreservesProgress := by
  rw [safe,Bool.not_eq_true',test (covers r ts)]

theorem grow {ts : Plans X κ} {c : Command} {ys : Word}
    (seen : (policy r ts).sends c ys) : r.view.sends c ys := by
  obtain ⟨t,_,rfl,used⟩ := seen
  exact ⟨t.1.property,t.2,used⟩

theorem subrun {ts : Plans X κ} {xs ys : Word}
    (yes : (policy r ts).along xs ys) : r.view.along xs ys := by
  induction xs generalizing ys with
  | nil => exact yes
  | cons _ _ ih =>
    obtain ⟨a,b,head,tail,rfl⟩ := yes
    exact ⟨_,_,grow r head,ih tail,rfl⟩

theorem universal (ts : Plans X κ) (ok : r.view.PreservesProgress) : safe r ts := by
  apply (exact r ts).mpr
  intro x y yes
  exact ok x y ⟨yes.1,fun i => subrun r (yes.2 i)⟩

theorem if_covered (ts : Plans X κ) (complete : ∀ c, r.view.suppressed c → c ∈ scan r ts) :
    safe r ts ↔ r.view.PreservesProgress := by
  have full : Covers r.view (scan r ts) := by
    refine fun c => ⟨fun h => ?_,complete c⟩
    obtain ⟨ys,sent,quiet⟩ := (covers r ts c).mp h
    exact ⟨ys,grow r sent,quiet⟩
  rw [safe,Bool.not_eq_true',test full]

end Cycle

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
