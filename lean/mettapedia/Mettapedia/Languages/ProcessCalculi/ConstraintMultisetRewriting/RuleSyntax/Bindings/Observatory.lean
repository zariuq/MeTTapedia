module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Safety
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.WorldStep
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Worlds.PackageControls

/-!
# The nested observatory

A traveller follows the first gate, keeps the second address and carries
a return ticket containing the parent itself. A law can be replaced at
any depth. A finite search along the first branch can attest discovery
or return the frontier. The example makes no fairness claim for a
traveller who never visits the other branch.
-/
@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Observatory

inductive Gate where
  | east | west | high | low
  deriving DecidableEq

abbrev Address := List Gate

structure Law where
  price : ℕ
  first : Gate
  second : Gate

inductive City where
  | home (law : Law)
  | room (name : Address) (law : Law) (other : Address) (parent : City)

def name : City → Address
  | .home _ => []
  | .room path _ _ _ => path

def localLaw : City → Law
  | .home k => k
  | .room _ k _ _ => k

def enter (c : City) : City :=
  let k := localLaw c
  .room (k.first :: name c) k (k.second :: name c) c

def leave : City → Option City
  | .home _ => none
  | .room _ _ _ p => some p

def down (limit : ℕ) (c : City) :=
  if (localLaw c).price ≤ limit then some (enter c) else none

theorem undo (c : City) (k : ℕ) :
    (down k c).bind leave = some c ↔ (localLaw c).price ≤ k := by
  unfold down
  split <;> simp_all [enter,leave]

theorem depth (c : City) (n : ℕ) :
    (name (enter^[n] c)).length = (name c).length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (name (enter^[n] c)).length + 1 = _
    rw [ih,Nat.add_assoc]

/-- Every finite horizon misses a particular reachable city. -/
theorem beyond (c : City) (n : ℕ) :
    ∀ k ≤ n, name (enter^[k] c) ≠ name (enter^[n+1] c) := by
  intro k le eq
  have same := congrArg List.length eq
  rw [depth,depth] at same
  omega

inductive Reply where
  | found (address : Address)
  | pending (frontier : Address)

def search (goal : Address) : ℕ → City → Reply
  | 0, c => if name c = goal then .found goal else .pending (name c)
  | n+1, c => if name c = goal then .found goal else search goal n (enter c)

theorem discovery (goal : Address) (n : ℕ) (c : City) :
    search goal n c = .found goal ↔ ∃ k ≤ n, name (enter^[k] c) = goal := by
  induction n generalizing c with
  | zero => simp [search]
  | succ n ih =>
    rw [search]
    split
    · rename_i h
      exact iff_of_true rfl ⟨0,Nat.zero_le _,h⟩
    · rename_i ne
      rw [ih]
      constructor
      · rintro ⟨k,le,h⟩
        exact ⟨k+1,Nat.succ_le_succ le,h⟩
      · rintro ⟨_|k,le,h⟩
        · exact (ne h).elim
        · exact ⟨k,Nat.le_of_succ_le_succ le,h⟩

theorem one_more (n : ℕ) (c : City) :
    let goal := name (enter^[n+1] c)
    (∃ whereAt, search goal n c = .pending whereAt) ∧ search goal (n+1) c = .found goal := by
  intro goal
  have pending (a : Address) (m : ℕ) (d : City) :
      search a m d = .found a ∨ ∃ u, search a m d = .pending u := by
    induction m generalizing d with
    | zero => rw [search]; split <;> simp
    | succ m ih => rw [search]; split; exact Or.inl rfl; exact ih _
  refine ⟨(pending goal n c).resolve_left ?_, (discovery ..).mpr ⟨n+1,le_rfl,rfl⟩⟩
  intro yes
  obtain ⟨k,le,eq⟩ := (discovery ..).mp yes
  exact beyond c n k le eq

/-! An installation with an actual, consumed private rule. This uses
the ordinary held-rule system, independent of the address example. -/
section Installation

open Worlds.Packages Worlds.Packages.Example
open Examples (X Tm)

def shipment : Snapshot (Term Tm World) ℕ ℕ :=
  ⟨PUnit.unit,[],{7},fun _ => .inr source⟩

theorem received_by_variable :
    ∃ t, ((WorldStep.language .move ℕ internal (asks internal observe test false) 2 3).execution
      (extend X _)).Moves shipment t ∧
        t.erase = commit inbox install 7 8 ∧ t.label 8 = .inr installed := by
  have h := (WorldStep.correspondence (A := internal) (permit := asks internal observe test false)
    shipment .move 2 3 (commit inbox install 7 8)).mpr
      ((Receive.moves_iff ..).mpr ⟨install,7,8,rfl,can_install,rfl⟩)
  obtain ⟨t,move,eq⟩ := h
  refine ⟨t,move,eq,?_⟩
  change t.erase.label 8 = .inr installed
  rw [eq]
  exact Example.received.2.2.1

end Installation
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Observatory
