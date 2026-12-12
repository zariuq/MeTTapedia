module

public import Mettapedia.GSLT.Compilation.EvaluationGroundRules

/-!
# Read-only ground guards as evidence in a positive closure

A positive engine may query whether two instantiated arguments are apart.
Completed fact sets agree when the evidence is sound and all the requests at
the reached cutoff have been answered. This compares completed facts, not
round counts or partial runs. Absence of a stored fact is not such a guard.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.GroundRules.GuardEvidence

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationLocalWords.Frames (substitute)

abbrev Pair := Atom × Atom

def arguments (θ : String → Atom) (ab : Pair) : Pair :=
  (substitute θ ab.1, substitute θ ab.2)

def requests (rs : List Rule) (facts : Set Atom) : Set Pair :=
  {p | ∃ r ∈ rs, ∃ θ : String → Atom, (∀ a ∈ r.reads, substitute θ a ∈ facts) ∧
    ∃ ab ∈ r.apart, arguments θ ab = p}

def witness (asked : Set Pair) : Set Pair := {p | p ∈ asked ∧ p.1 ≠ p.2}

def step (rs : List Rule) (evidence : Set Pair) (facts : Set Atom) : Set Atom :=
  {v | v ∈ facts ∨ ∃ r ∈ rs, ∃ θ : String → Atom,
    (∀ a ∈ r.reads, substitute θ a ∈ facts) ∧
    (∀ a ∈ r.absent, substitute θ a ∉ facts) ∧
    (∀ ab ∈ r.apart, arguments θ ab ∈ evidence) ∧ v ∈ r.makes.map (substitute θ)}

theorem step_sound (rs : List Rule) (evidence : Set Pair) (facts : Set Atom)
    (sound : ∀ p ∈ evidence, p.1 ≠ p.2) :
    step rs evidence facts ⊆ round rs facts := by
  intro v hv
  rcases hv with old | ⟨r, hr, θ, reads, absent, guards, makes⟩
  · exact Or.inl old
  · exact Or.inr ⟨r, hr, θ, ⟨reads, absent, fun p hp => sound _ (guards p hp)⟩, makes⟩

theorem step_complete (rs : List Rule) (evidence : Set Pair) (facts : Set Atom)
    (answered : witness (requests rs facts) ⊆ evidence) :
    round rs facts ⊆ step rs evidence facts := by
  intro v hv
  rcases hv with old | ⟨r, hr, θ, ⟨reads, absent, guards⟩, makes⟩
  · exact Or.inl old
  · refine Or.inr ⟨r, hr, θ, reads, absent, ?_, makes⟩
    intro p hp
    exact answered ⟨⟨r, hr, θ, reads, p, hp, rfl⟩, guards p hp⟩

private theorem base_mono {rs : List Rule} (positive : ∀ r ∈ rs, r.absent = [])
    {a b : Set Atom} (sub : a ⊆ b) :
    round rs a ⊆ round rs b := by
  intro v hv
  rcases hv with old | ⟨r, hr, θ, ⟨reads, _, guards⟩, makes⟩
  · exact Or.inl (sub old)
  · refine Or.inr ⟨r, hr, θ, ⟨fun p hp => sub (reads p hp), ?_, guards⟩, makes⟩
    simp [positive r hr]

def roundsWith (rs : List Rule) (evidence : Set Pair) (seed : Set Atom) : Nat → Set Atom
  | 0 => seed
  | n+1 => step rs evidence (roundsWith rs evidence seed n)

/-- In the absence-free fragment, a completed run using ground test evidence
and a completed guarded run from the same seed have the same public facts. -/
theorem same_completed_facts (rs : List Rule) (evidence : Set Pair) (seed : Set Atom) (m n : Nat)
    (positive : ∀ r ∈ rs, r.absent = [])
    (sound : ∀ p ∈ evidence, p.1 ≠ p.2)
    (answered : witness (requests rs (roundsWith rs evidence seed m)) ⊆ evidence)
    (hostDone : step rs evidence (roundsWith rs evidence seed m) = roundsWith rs evidence seed m)
    (plainDone : round rs (rounds rs seed n) = rounds rs seed n) :
    roundsWith rs evidence seed m = rounds rs seed n := by
  have hostFixed : round rs (roundsWith rs evidence seed m) ⊆ roundsWith rs evidence seed m := by
    have h := step_complete rs evidence _ answered
    rw [hostDone] at h
    exact h
  have hostSeed (k : Nat) : seed ⊆ roundsWith rs evidence seed k := by
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact fun _ h => Or.inl (ih h)
  have plainSeed (k : Nat) : seed ⊆ rounds rs seed k := by
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => exact fun _ h => Or.inl (ih h)
  have toPlain (k : Nat) : roundsWith rs evidence seed k ⊆ rounds rs seed n := by
    induction k with
    | zero => exact plainSeed n
    | succ k ih =>
      have h := base_mono positive ih
      rw [plainDone] at h
      exact (step_sound rs evidence _ sound).trans h
  have toHost (k : Nat) : rounds rs seed k ⊆ roundsWith rs evidence seed m := by
    induction k with
    | zero => exact hostSeed m
    | succ k ih => exact (base_mono positive ih).trans hostFixed
  exact Set.Subset.antisymm (toPlain m) (toHost n)

private def left := Atom.symbol "left"
private def right := Atom.symbol "right"
private def delivered := Atom.symbol "delivered"
private def check (bound : Atom) : Rule := ⟨"guard",[],[],[(left,bound)],[delivered]⟩

example : delivered ∈ step [check right] (witness {(left,right)}) ∅ := by
  refine Or.inr ⟨check right,by simp,(fun _ => left),by simp [check],by simp [check],?_,?_⟩
  · intro p hp
    obtain rfl : p = (left,right) := by simpa [check] using hp
    have pair : arguments (fun _ => left) (left,right) = (left,right) := by
      simp [arguments,left,right]
    rw [pair]
    exact ⟨rfl, by simp [left,right]⟩
  · simp [check,delivered]

example : delivered ∉ step [check left] (witness {(left,left)}) ∅ := by
  rintro (old | ⟨r, hr, θ, _, _, guards, _⟩)
  · exact old
  · obtain rfl : r = check left := by simpa using hr
    have bad : arguments θ (left,left) ∈ witness {(left,left)} := guards _ (by simp [check])
    exact bad.2 rfl

#print axioms step_sound
#print axioms step_complete
#print axioms same_completed_facts

end Mettapedia.GSLT.Compilation.GroundRules.GuardEvidence
