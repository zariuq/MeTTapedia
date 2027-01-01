module

public import Mettapedia.GSLT.Parsing.ScopedGrammarRestoration

/-!
# Exclusivity at every visible and suspended priority table

Repeated declarations of a class may coexist. No successful
declaration can create a positive count for another class at the
same level. Undo also preserves this invariant, including after
arbitrary interleavings of nested sections and file boundaries.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ScopedGrammar

variable {N P : Type}

def Separated (t : Stacks N P) : Prop :=
  ∀ level c d, 0 < t.counts (level,c) → 0 < t.counts (level,d) → c = d

theorem blank_separated : Separated (Stacks.blank : Stacks N P) := by
  intro _ _ _ a
  exact False.elim ((Nat.lt_irrefl 0) a)

variable [DecidableEq N] {g : Limits} {t : Stacks N P} {d : Declaration N P}

theorem Separated.publish (ok : Separated t) (allowed : error g t.observe d = none) :
    Separated (ScopedGrammar.publish t d) := by
  intro key x y left right
  rw [counts] at left right
  by_cases a : d.claim = some (key,x)
  · by_cases eq : x = y
    · exact eq
    · have off : t.counts (key,y) = 0 :=
        ((admitted_iff.mp allowed).1 key x a).2 y (Ne.symm eq)
      simp [a,off,eq] at right
  by_cases b : d.claim = some (key,y)
  · by_cases eq : x = y
    · exact eq
    · have off : t.counts (key,x) = 0 :=
        ((admitted_iff.mp allowed).1 key y b).2 x eq
      simp [a,off] at left
  exact ok key x y (by simpa [a] using left) (by simpa [b] using right)

namespace Machine

/-- This predicate also governs the tables that a later End may
expose. No constraint is imposed on the order of the section names. -/
def separated (current : Stacks N P) : List (N × Patch N) → Prop
  | [] => Separated current
  | (_,log) :: rest => Separated current ∧ separated (Patch.restore current log).1 rest

def Safe (s : Machine N P) := separated s.current s.logs

variable {s z : Machine N P}

theorem Safe.now (ok : s.Safe) : Separated s.current := by
  obtain ⟨current,stack⟩ := s
  cases stack with
  | nil => exact ok
  | cons => exact ok.1

theorem Safe.add (ok : s.Safe) (allowed : error g s.current.observe d = none) : (s.add d).Safe := by
  have present := ok.now.publish allowed
  obtain ⟨current,stack⟩ := s
  cases stack with
  | nil => exact present
  | cons pair rest =>
    obtain ⟨n,old⟩ := pair
    refine ⟨?_,?_⟩
    · change Separated (Patch.capture current old d).1
      rwa [Patch.captured]
    · change separated (Patch.restore (Patch.capture current old d).1 (Patch.capture current old d).2).1 rest
      rw [Patch.previous]
      exact ok.2

theorem Safe.close (ok : s.Safe) {n : N} {cost : Nat} (closed : s.close n = .ok (z,cost)) :
    z.Safe := by
  obtain ⟨current,stack⟩ := s
  cases stack with
  | nil => contradiction
  | cons pair rest =>
    obtain ⟨name,old⟩ := pair
    by_cases h : name = n
    · simp [Machine.close,h] at closed
      obtain ⟨rfl,_⟩ := closed
      exact ok.2
    · simp [Machine.close,h] at closed

theorem Safe.step (ok : s.Safe) {e : Event N P} (success : next g s e = .ok z) : z.Safe := by
  cases e with
  | newFile => cases success; exact ok.now
  | enter name =>
    cases success
    exact ⟨ok.now,ok⟩
  | leave name =>
    rw [next] at success
    cases result : s.close name with
    | error => rw [result] at success; contradiction
    | ok pair =>
      obtain ⟨r,cost⟩ := pair
      rw [result] at success
      cases success
      exact ok.close result
  | add declaration =>
    rw [next] at success
    cases guard : error g s.current.observe declaration with
    | some => rw [guard] at success; contradiction
    | none =>
      rw [guard] at success
      cases success
      exact ok.add guard

theorem Safe.run (ok : s.Safe) {items : List (Event N P)}
    (success : ScopedGrammar.run g s items = .ok z) : z.Safe := by
  induction items generalizing s with
  | nil => cases success; exact ok
  | cons e more ih =>
    rw [ScopedGrammar.run,execute] at success
    cases h : next g s e with
    | error => rw [h] at success; contradiction
    | ok next =>
      rw [h] at success
      exact ih (ok.step h) success

end Machine
end Mettapedia.GSLT.Parsing.ScopedGrammar
