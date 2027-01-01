module

public import Mettapedia.Machines.ImageWalkCost

/-!
# Exact work after a linear prefix

A traversal that starts with one comparison can wait for the first
branch before storing pairs. Thereafter an exact table must retain
all inserted pairs for the distinct-expansion bound. The visit count
also includes the outgoing edge occurrences of those expansions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {V T L State : Type}

namespace History

/-- The state before a split needs just the disabled alternative. -/
def afterSplit (V : Type) [DecidableEq V] : History V (Bool × Finset (V × V)) where
  start := (false, ∅)
  entries s := if s.1 then ↑s.2 else ∅
  empty _ := by simp
  find s q := if s.1 then if q ∈ s.2 then some q else none else none
  found := by
    intro s p q found
    split at found
    · rename_i active
      split at found
      · cases found
        rwa [ite_eq_left active]
      · contradiction
    · contradiction
  record s p next :=
    if s.1 ∨ 1 < next.length then (true, insert p (if s.1 then s.2 else ∅)) else (false, ∅)
  kept := by
    intro s p q next hit
    by_cases active : s.1
    · simpa [active] using hit
    · by_cases many : 1 < next.length
      · simp [active, many] at hit
        exact Or.inl hit
      · simp [active, many] at hit

theorem afterSplit_exact [DecidableEq V] (a b : V × V)
    (hit : (a, b) ∈ (afterSplit V).hits) : a = b := by
  obtain ⟨s, found⟩ := hit
  simp only [afterSplit] at found
  split at found
  · split at found
    · cases found; rfl
    · contradiction
  · contradiction

def retainAfterSplit (V : Type) [DecidableEq V] : (afterSplit V).Retention where
  active := Prod.fst
  hit := by
    intro s p hp
    by_cases active : s.1
    · have h : p ∈ s.2 := by simpa [afterSplit, active] using hp
      simp [afterSplit, active, h]
    · simp [afterSplit, active] at hp
  retains := by
    intro s p hp q next
    by_cases active : s.1
    · have h : p ∈ s.2 := by simpa [afterSplit, active] using hp
      simp [afterSplit, active, h]
    · simp [afterSplit, active] at hp
  arms := by
    intro s p next guard
    simp [afterSplit, guard]

theorem afterSplit_safe [DecidableEq V] (M : Machine T V L) :
    (afterSplit V).hits ⊆ M.earlyRegion := by
  rintro ⟨a, b⟩ hit
  cases afterSplit_exact a b hit
  exact M.same_images rfl rfl

end History

namespace Machine
variable {M : Machine T V L} {h : History V State} {s : State} {p q : V × V}
  {work xs : List (V × V)} {n : Nat}

/-- Every expansion reachable below a frontier is strictly below any
strict upper bound on the frontier. -/
theorem Reached.smaller_rank (path : M.Reached work q)
    (lt : ∀ a ∈ work, M.rank a < M.rank p) : M.rank q < M.rank p := by
  induction path with
  | root mem => exact lt _ mem
  | child _ step hit ih => exact (M.smaller step hit).trans ih

namespace Cost

theorem once (policy : h.Retention) (run : M.Cost h s work xs n)
    (ready : policy.active s ∨ work.length ≤ 1) :
    xs.Nodup ∧ ∀ a ∈ xs, a ∉ h.entries s := by
  induction run with
  | empty => simp
  | @hit s p old tail xs n query _ ih =>
    have possible : policy.active (h.record s p []) ∨ tail.length ≤ 1 := by
      rcases ready with active | short
      · exact Or.inl (policy.arms _ _ _ (Or.inl active)).1
      · simp at short
        simp [short]
    obtain ⟨unique, outside⟩ := ih possible
    exact ⟨unique, fun a mem before => outside a mem (policy.retains before _ _)⟩
  | @visit s p tail fresh xs n miss step rest ih =>
    have free : p ∉ h.entries s := by
      intro earlier
      have := policy.hit earlier
      simp [miss] at this
    have progress : policy.active (h.record s p fresh) ∧ p ∈ h.entries (h.record s p fresh) ∨
        (fresh.length ≤ 1 ∧ tail = []) := by
      by_cases arm : policy.active s ∨ 1 < fresh.length
      · exact Or.inl (policy.arms s p fresh arm)
      · have short := ready.resolve_left (fun u => arm (Or.inl u))
        exact Or.inr ⟨Nat.le_of_not_gt (fun many => arm (Or.inr many)), by simpa using short⟩
    have possible : policy.active (h.record s p fresh) ∨ (fresh ++ tail).length ≤ 1 := by
      rcases progress with pair | ⟨small, rfl⟩
      · exact Or.inl pair.1
      · exact Or.inr (by simpa using small)
    obtain ⟨unique, outside⟩ := ih possible
    have absent : p ∉ xs := by
      intro seen
      rcases progress with pair | ⟨_, rfl⟩
      · exact outside p seen pair.2
      · have reach := rest.within (initial := fresh) (fun u ok => .root (by simpa using ok)) p seen
        exact (Nat.lt_irrefl _) (reach.smaller_rank (p := p) (fun u mem => M.smaller step mem))
    refine ⟨List.nodup_cons.mpr ⟨absent, unique⟩, ?_⟩
    intro a hit
    rcases List.mem_cons.mp hit with rfl | later
    · exact free
    · exact fun before => outside a later (policy.retains before _ _)

theorem exact_count [DecidableEq V] (policy : h.Retention)
    (exactHit : ∀ a b, (a, b) ∈ h.hits → a = b) (run : M.Cost h h.start [p] xs n)
    (reachable : Finset (V × V)) (spec : ∀ q, q ∈ reachable ↔ M.Reached [p] q) :
    xs.length = reachable.card ∧ n = 1 + (xs.map M.edges).sum := by
  have eq : xs.toFinset = reachable := by
    ext q
    rw [List.mem_toFinset, run.visited_iff exactHit, spec]
  have once := (run.once policy (Or.inr le_rfl)).1
  exact ⟨by rw [← eq, List.toFinset_card_of_nodup once], run.visits⟩

end Cost

end Machine

end Mettapedia.Machines.ImageAgreement
