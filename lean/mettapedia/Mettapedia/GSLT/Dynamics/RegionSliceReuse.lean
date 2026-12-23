module

public import Mettapedia.GSLT.Dynamics.RegionReuse
public import Mettapedia.Machines.SliceSupport

/-!
# Exact admission of read-certified slices

The old store and the initial state range over possible executions.
A question is a budget. A full answer exposes the residual, the debit
and all reads. For every produced answer to a permitted question the
executable validation test is both sound and maximal. A consumer of
just the residual and debit can sometimes retain more.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Slices

open Mettapedia.Machines
open ReadOnlyQuery (Observation checkReads checkReads_iff run_agrees)
open Reuse

variable {Input State Key Value : Type} (M : AdaptiveSlice.Machine Input State Key Value)

abbrev Context (State Key Value : Type) := (Key → Value) × State
abbrev Reply (State Key Value : Type) (_ : Nat) := Observation Key Value (State × Nat)

def prior (i : Context State Key Value) (n : Nat) : Reply State Key Value n :=
  M.observe i.1 n i.2

variable [DecidableEq Value] (later : Key → Value)

def current (i : Context State Key Value) (n : Nat) : Reply State Key Value n :=
  M.observe later n i.2

def check (n : Nat) (r : Reply State Key Value n) := checkReads later r.reads

variable {cases : Set (Context State Key Value)} {asked : Set Nat}

theorem exact_at (i : Context State Key Value) (n : Nat) :
    check later n (prior M i n) = true ↔ current M later i n = prior M i n := by
  rw [check,checkReads_iff]
  constructor
  · exact M.validated
  · intro same
    rw [← same]
    exact run_agrees _ _

/-- Characterize the greatest policy only on entries with an origin.
An arbitrary transcript cannot establish its own validity. -/
theorem admissible_iff {i : Context State Key Value} (hi : i ∈ cases) {n : Nat}
    (hn : n ∈ asked) :
    (⟨n,prior M i n⟩ : Sigma (Reply State Key Value)) ∈
        safe (prior M) (current M later) cases asked ↔
      check later n (prior M i n) = true := by
  constructor
  · intro ok
    exact (exact_at M later i n).mpr (ok hn i hi rfl)
  · intro valid _ j _ equal
    change prior M j n = prior M i n at equal
    rw [← equal] at valid
    exact ((exact_at M later j n).mp valid).trans equal

theorem applicable (cases : Set (Context State Key Value)) (asked : Set Nat) :
    check (State := State) later ∈ available (guarded (prior M) (current M later))
      (current M later) (observe (Reply State Key Value) asked) cases := by
  rw [guard_iff]
  rintro ⟨n, r⟩ ok hn i hi origin
  change prior M i n = r at origin
  subst r
  exact (exact_at M later i n).mp ok

/-- The cut computed in one pass is exactly the greatest admissible
prefix, among the recorded attempts fitting the new allowance. -/
theorem retained_iff (i : Context State Key Value) (n m k : Nat) :
    k ≤ (M.repair later m i.2 (M.record i.1 n i.2)).kept ↔
      k ≤ (M.record i.1 n i.2).length ∧ k ≤ m ∧
        (⟨k,prior M i k⟩ : Sigma (Reply State Key Value)) ∈
          safe (prior M) (current M later) Set.univ Set.univ := by
  rw [admissible_iff M later (Set.mem_univ _) (Set.mem_univ _)]
  exact M.kept_reads_iff i.1 later n m i.2 k

section Lanes

open SupportWord SparseOccupancy

variable (lane : Lane Key) (dirty : Word) (i : Context State Key Value)

omit [DecidableEq Value] in
/-- With only the changed lanes known, disjointness is the greatest safe
acceptance rule on actual replies. Arbitrary stores inside these lanes
are possible. A more constrained theory may permit further reuse. -/
theorem mask_safe_iff [Nontrivial Value] {n : Nat} (hn : n ∈ asked) :
    (⟨n,prior M i n⟩ : Sigma (Reply State Key Value)) ∈
        safe (fun _ => prior M i) (fun u => current M u i)
          {u | Changes lane i.1 u dirty} asked ↔
      separated (footprint lane (prior M i n).reads) dirty = true := by
  rw [prior,AdaptiveSlice.Machine.observe,robust_iff]
  constructor
  · intro retained fresh change
    exact retained hn fresh change rfl
  · intro valid _ fresh change _
    exact valid fresh change

/-- After inspecting actual replies on overlap, the new plan keeps
exactly the old prefixes admitted by the full observation policy. -/
theorem mask_retained_iff (change : Changes lane i.1 later dirty) (n m k : Nat) :
    k ≤ (M.refresh lane later m i.2 dirty (M.prepare lane i.1 n i.2)).2 ↔
      k ≤ (M.record i.1 n i.2).length ∧ k ≤ m ∧
        (⟨k,prior M i k⟩ : Sigma (Reply State Key Value)) ∈
          safe (prior M) (current M later) Set.univ Set.univ := by
  rw [AdaptiveSlice.Machine.refresh_exact M lane change]
  exact retained_iff M later i n m k

end Lanes

namespace Controls

/-- The selector changes which payload is read. -/
def branch : AdaptiveSlice.Machine Nat Nat Nat Nat where
  start := id
  advance s := .read 0 fun k => .read (k+1) fun x => .pure (some (s+x))

def old : Nat → Nat
  | 0 => 0
  | 1 => 8
  | _ => 5

def edit (payload : Nat) : Nat → Nat
  | 0 => 1
  | 2 => payload
  | _ => 4

def source : Context Nat Nat Nat := (old,3)

def outcome : RegionObservations.Family.{0,0,0} ((q : Nat) → Reply Nat Nat Nat q) where
  Question := ({1} : Set Nat)
  Answer _ := Nat × Nat
  read q f := (f q.val).answer

theorem different_demands :
    Set.univ ∈ available (run (prior branch) (current branch (edit 8)))
      (current branch (edit 8)) outcome {source} ∧
    Set.univ ∉ available (run (prior branch) (current branch (edit 8)))
      (current branch (edit 8)) (observe (Reply Nat Nat Nat) {1}) {source} ∧
    Set.univ ∉ available (run (prior branch) (current branch (edit 9)))
      (current branch (edit 9)) outcome {source} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i (rfl : i = source) ⟨n,(rfl : n = 1)⟩
    change (Reuse.run (prior branch) (current branch (edit 8)) Set.univ source 1).answer = _
    simp only [Reuse.run,Set.mem_univ,ite_true]
    rfl
  · intro valid
    have same := valid (show source ∈ ({source} : Set _) from rfl) ⟨1,rfl⟩
    change Reuse.run (prior branch) (current branch (edit 8)) Set.univ source 1 = current branch (edit 8) source 1 at same
    simp only [Reuse.run,Set.mem_univ,ite_true] at same
    exact absurd (congrArg (fun r => r.reads) same)
      (by change [(0,0),(1,8)] ≠ [(0,1),(2,8)]; decide)
  · intro valid
    have same := valid (show source ∈ ({source} : Set _) from rfl) ⟨1,rfl⟩
    change (Reuse.run (prior branch) (current branch (edit 9)) Set.univ source 1).answer = (current branch (edit 9) source 1).answer at same
    simp only [Reuse.run,Set.mem_univ,ite_true] at same
    exact absurd same (by change (11,1) ≠ (12,1); decide)

end Controls
end Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability.Slices
