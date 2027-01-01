module

public import Mettapedia.Machines.Cursor.PollingBounds

/-!
# Reusing the residual of first success

Demand can change in the middle of a traversal. First success followed
by collecting the residual provider state costs exactly the same polls
as one pass. Each drive still needs its own final inspection. The law
continues to hold when a later poll fails. It never requires the tail
to finish in order to observe the head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.Polling

variable {S A : Type} {p : Pull S A} {s u : S} {n : Nat}
    {x : A} {xs : List A} {r : Stop}

theorem Reads.uncons (h : Reads p .all s n (x::xs) r u) :
    ∃ k l t, n = k + l ∧ Reads p .first s k [x] .cut t ∧ Reads p .all t l xs r u := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    cases h with
    | item first rest => exact ⟨1,n,_,by omega,.first first,rest⟩
    | progress step tail =>
      obtain ⟨k,l,t,eq,cut,rest⟩ := ih tail
      exact ⟨k+1,l,t,by omega,.progress step cut,rest⟩

theorem Reads.continue_all {k l t}
    (cut : Reads p .first s k [x] .cut t)
    (tail : Reads p .all t l xs r u) : Reads p .all s (k+l) (x::xs) r u := by
  induction k generalizing s with
  | zero => cases cut
  | succ k ih =>
    rw [Nat.succ_add]
    cases cut with
    | first e => rw [Nat.zero_add]; exact .item e tail
    | progress e h => exact .progress e (ih h)

/-- Determinism pins down the suffix for *any* successful first
read, including one made before the caller chose its next demand. -/
theorem reuse_iff {k t}
    (cut : start p .first (k+1) s = result p .first k [x] .cut t) :
    start p .all (n+1) s = result p .all n (x::xs) r u ↔
      k ≤ n ∧ start p .all (n-k+1) t = result p .all (n-k) xs r u := by
  have win := ((finishes_iff _).mp cut).2
  simp only [finishes_iff,Nat.lt_succ_self,true_and]
  constructor
  · intro h
    obtain ⟨i,l,y,eq,head,tail⟩ := h.uncons
    obtain ⟨rfl,_,_,rfl⟩ := head.unique win
    exact ⟨by omega,by rwa [show n-i = l by omega]⟩
  · rintro ⟨le,tail⟩
    simpa only [Nat.add_sub_of_le le] using win.continue_all tail

end Mettapedia.Machines.Cursor.Polling
