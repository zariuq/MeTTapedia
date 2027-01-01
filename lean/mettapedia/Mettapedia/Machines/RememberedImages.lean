module

public import Mettapedia.Machines.ImageReuse

/-!
# A bounded comparison using recorded pairs

A table chooses what to keep after each step. The only condition on
its hits is the one-step admission region of the image machine.
A successful traversal is conclusive at every budget, and the original
tree bound is still sufficient even for a policy that forgets everything.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {V T L State : Type}

namespace History

def hits (cache : History V State) : Set ((V × V) × (V × V)) :=
  {e | ∃ s, cache.find s e.2 = some e.1}

/-- A bounded window. The policy may keep the current pair or pass it
over, for example on a linear stretch before any branching. -/
def window (keep : V × V → List (V × V) → Bool) (bound : Nat)
    (test : V × V → V × V → Bool) : History V (List (V × V)) where
  start := []
  entries seen := {p | p ∈ seen}
  empty _ := List.not_mem_nil
  find seen q := seen.find? (fun p => test p q)
  found h := List.mem_of_find?_eq_some h
  record seen q next := if keep q next then (q :: seen).take bound else seen
  kept := by
    intro seen p q next hit
    change p ∈ (if keep q next then (q :: seen).take bound else seen) at hit
    split at hit
    · exact List.mem_cons.mp (List.mem_of_mem_take hit)
    · exact Or.inr hit

theorem window_hits (keep : V × V → List (V × V) → Bool) (bound : Nat)
    (test : V × V → V × V → Bool) :
    (window keep bound test).hits ⊆ {(p, q) | test p q = true} := by
  rintro ⟨p, q⟩ ⟨s, hit⟩
  exact List.find?_some (p := fun old => test old q) (a := p) (l := s) hit

end History

namespace Machine
variable (M : Machine T V L) (cache : History V State)
  {s : State} {p q : V × V} {tail fresh work : List (V × V)}

def schedule (s : State) (p : V × V) : Option (List (V × V)) :=
  match cache.find s p with
  | some _ => some []
  | none => M.expand p.1 p.2

def walk (space : Nat) : Nat → State → List (V × V) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, s, p :: tail =>
    match M.schedule cache s p with
    | none => false
    | some fresh =>
      if fresh.length + tail.length ≤ space then
        walk space fuel (cache.record s p fresh) (fresh ++ tail)
      else false

def Invariant (s : State) (work : List (V × V)) : Prop :=
  ∀ prior ∈ cache.entries s, M.Outstanding prior work

theorem discharge (safe : cache.hits ⊆ M.earlyRegion)
    (inv : M.Invariant cache s (q :: tail)) (step : M.schedule cache s q = some fresh) :
    M.Outstanding q (fresh ++ tail) := by
  rw [schedule] at step
  cases h : cache.find s q with
  | none => exact M.expanded (by simpa only [h] using step)
  | some prior =>
    simp only [h, Option.some.injEq] at step
    subst fresh
    exact M.bypass_iff.mp (safe (show (prior, q) ∈ cache.hits from ⟨s, h⟩)) tail
      (inv prior (cache.found h))

theorem record_invariant (inv : M.Invariant cache s (q :: tail))
    (ok : M.Outstanding q (fresh ++ tail)) :
    M.Invariant cache (cache.record s q fresh) (fresh ++ tail) := by
  intro prior present
  rcases cache.kept present with rfl | old
  · exact ok
  · exact M.replace ok (inv prior old)

theorem walk_valid (safe : cache.hits ⊆ M.earlyRegion) (space fuel : Nat)
    (inv : M.Invariant cache s work) (success : M.walk cache space fuel s work = true) :
    M.Matches work := by
  induction fuel generalizing work s with
  | zero =>
    cases work with
    | nil => simp [Matches]
    | cons => contradiction
  | succ fuel ih =>
    cases work with
    | nil => simp [Matches]
    | cons p tail =>
      rw [walk] at success
      cases h : M.schedule cache s p with
      | none => simp [h] at success
      | some new =>
        simp only [h] at success
        split at success
        · have debt := M.discharge cache safe inv h
          have done := ih (M.record_invariant cache inv debt) success
          exact M.cons.mpr ⟨M.settled debt done, (M.append.mp done).2⟩
        · contradiction

theorem available (s : State) (ok : M.read p.1 = M.read p.2) :
    ∃ new, M.schedule cache s p = some new ∧ M.Matches new ∧
      M.cost new < M.nodes (M.read p.1) := by
  rw [schedule]
  cases cache.find s p with
  | none =>
    obtain ⟨new, step⟩ := M.expand_complete ok
    obtain ⟨valid, lt⟩ := M.expand_valid step
    exact ⟨new, step, valid.mpr ok, lt⟩
  | some _ => exact ⟨[], rfl, by simp [Matches], M.positive p.1⟩

theorem walk_complete (space fuel : Nat) (room : M.cost work ≤ space)
    (time : M.cost work ≤ fuel) (valid : M.Matches work) (s : State) :
    M.walk cache space fuel s work = true := by
  induction fuel generalizing work s with
  | zero =>
    have len := Nat.le_trans (M.stack_size work) time
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len), walk]
  | succ fuel ih =>
    cases work with
    | nil => rfl
    | cons p tail =>
      obtain ⟨good, rest⟩ := M.cons.mp valid
      obtain ⟨new, step, children, smaller⟩ := M.available cache (p := p) s good
      have decreased : M.cost (new ++ tail) < M.cost (p :: tail) := by
        rw [cost_append, cost_cons]
        exact Nat.add_lt_add_right smaller _
      have fits := Nat.le_trans decreased.le room
      have len := Nat.le_trans (M.stack_size _) fits
      rw [List.length_append] at len
      simp only [walk, step, ite_eq_left len]
      exact ih fits (by omega) (M.append.mpr ⟨children, rest⟩) _

/-- All smaller caps can stop a successful walk but cannot corrupt it. -/
theorem grow {space fuel more later : Nat} (room : space ≤ more) (time : fuel ≤ later)
    (ok : M.walk cache space fuel s work = true) :
    M.walk cache more later s work = true := by
  induction fuel generalizing s work later with
  | zero =>
    cases work with
    | nil => cases later <;> rfl
    | cons => contradiction
  | succ fuel ih =>
    cases later with
    | zero => omega
    | succ later =>
      cases work with
      | nil => rfl
      | cons p tail =>
        rw [walk] at ok ⊢
        cases step : M.schedule cache s p with
        | none => simp [step] at ok
        | some fresh =>
          simp only [step] at ok ⊢
          split at ok
          · rename_i fits
            rw [ite_eq_left (fits.trans room)]
            exact ih (Nat.le_of_succ_le_succ time) ok
          · contradiction

def attempt (space fuel : Nat) (x y : V) :=
  M.walk cache space fuel cache.start [(x, y)]

theorem attempt_sound (safe : cache.hits ⊆ M.earlyRegion) {space fuel : Nat} {x y : V}
    (ok : M.attempt cache space fuel x y = true) : M.read x = M.read y :=
  M.walk_valid cache safe space fuel (fun prior h => (cache.empty prior h).elim)
    ok (x, y) List.mem_cons_self

theorem attempt_iff (safe : cache.hits ⊆ M.earlyRegion) {space fuel : Nat} {x y : V}
    (room : M.nodes (M.read x) ≤ space) (time : M.nodes (M.read x) ≤ fuel) :
    M.attempt cache space fuel x y = true ↔ M.read x = M.read y := by
  refine ⟨M.attempt_sound cache safe, fun h => ?_⟩
  apply M.walk_complete
  · simpa [cost] using room
  · simpa [cost] using time
  · simp [Matches, h]

/-- At every budget a successful positive shortcut can replace any
reflexive comparison, including one strictly coarser than syntax. -/
theorem compare_exact (safe : cache.hits ⊆ M.earlyRegion) (test : T → T → Bool)
    (refl : ∀ t, test t t = true) (space fuel : Nat) (x y : V) :
    (if M.attempt cache space fuel x y then true else test (M.read x) (M.read y)) =
      test (M.read x) (M.read y) := by
  split
  · rename_i ok
    rw [M.attempt_sound cache safe ok, refl]
  · rfl

end Machine

end Mettapedia.Machines.ImageAgreement
