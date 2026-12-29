module

public import Mettapedia.GSLT.Core.InevitableRanks

/-!
# Termination survives silent work even when a time bound does not

One abstract step counts down by one. An implementation may insert
arbitrarily many silent steps between consecutive ticks. Choosing a
finite delay at each tick preserves inevitability. Allowing a retry
without a decrease changes it, despite the same terminal outcomes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.InevitableObservation.Delay

inductive Tick : ℕ → ℕ → Prop where
  | tick (n : ℕ) : Tick (n+1) n

inductive Buffered : ℕ × ℕ → ℕ × ℕ → Prop where
  | wait (n k : ℕ) : Buffered (n+1,k+1) (n+1,k)
  | send (n k : ℕ) : Buffered (n+1,0) (n,k)

/-- The clock is exact before inserting delays. -/
theorem clock (n : ℕ) : Within Tick (· = 0) n n := by
  induction n with
  | zero => exact .hit rfl
  | succ n ih =>
    refine .progress ⟨n,.tick n⟩ ?_
    intro _ step
    cases step
    exact ih

theorem refines : ProgressRefinement Tick (· = 0) Buffered (fun s => s.1 = 0)
    (fun n s => s.1 = n) (fun u v => u.2 < v.2) where
  descending := InvImage.wf Prod.snd Nat.lt_wfRel.wf
  success _ _ h done := h.trans done
  enabled := by
    rintro n ⟨m,k⟩ _ miss _
    cases m with
    | zero => exact (miss rfl).elim
    | succ m =>
      cases k with
      | zero => exact ⟨_, .send m 0⟩
      | succ k => exact ⟨_, .wait m k⟩
  explain := by
    intro n u v rel _ move
    cases move with
    | wait m k => exact .inl ⟨rel,Nat.lt_succ_self k⟩
    | send m k =>
      change m+1 = n at rel
      subst n
      exact .inr ⟨m,.tick m,rfl⟩

theorem eventually (s : ℕ × ℕ) : Inevitable Buffered (fun s => s.1 = 0) s :=
  refines.transfer (clock s.1).inevitable rfl

theorem delay_le {k n : ℕ} (h : Within Buffered (fun s => s.1 = 0) n (1,k)) : k < n := by
  induction k generalizing n with
  | zero =>
    cases h with
    | hit ok => exact (Nat.one_ne_zero ok).elim
    | progress _ _ => exact Nat.zero_lt_succ _
  | succ k ih =>
    cases h with
    | hit ok => exact (Nat.one_ne_zero ok).elim
    | progress _ wins => exact Nat.succ_lt_succ (ih (wins _ (.wait 0 k)))

theorem no_bound (n : ℕ) : ¬ Within Buffered (fun s => s.1 = 0) n (2,0) := by
  intro h
  cases h with
  | hit ok => exact (Nat.succ_ne_zero 1 ok).elim
  | @progress k _ _ wins => exact Nat.lt_irrefl k (delay_le (wins _ (.send 1 k)))

theorem no_rank (r : Ranking Buffered (fun s => s.1 = 0)) : (2,0) ∉ r.region :=
  fun inside => no_bound (r.rank (2,0)) (r.within inside le_rfl)

/-- Retrying at the very same state preserves every finite endpoint. -/
def poll (n m : ℕ) : Prop := Tick n m ∨ (0 < n ∧ n = m)

theorem endpoints {s t : ℕ} :
    Relation.ReflTransGen poll s t ↔ Relation.ReflTransGen Tick s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      rcases step with real | ⟨_,rfl⟩
      · exact ih.tail real
      · exact ih
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (.inl step)

theorem terminal (s : ℕ) : (¬∃ t, poll s t) ↔ ¬∃ t, Tick s t := by
  constructor
  · rintro stuck ⟨t,h⟩
    exact stuck ⟨t,.inl h⟩
  · rintro stuck ⟨t,move⟩
    rcases move with real | ⟨pos,_⟩
    · exact stuck ⟨_,real⟩
    · cases s with
      | zero => exact (Nat.lt_irrefl 0 pos).elim
      | succ k => exact stuck ⟨k,.tick k⟩

theorem can_poll_forever : ¬Inevitable poll (· = 0) 1 := by
  intro h
  apply ((maximal_runs_iff 1).mp h).1
  exact ⟨fun _ => 1,rfl,fun _ => ⟨Nat.one_ne_zero,.inr ⟨Nat.zero_lt_succ 0,rfl⟩⟩⟩

end Mettapedia.GSLT.InevitableObservation.Delay
