module

public import Mettapedia.Machines.AssignableArguments.Frontier
public import Mettapedia.Languages.MeTTa.RankedOccursCheck
public import Mathlib.Data.List.TakeWhile

/-!
# Reusing the numbers of retired variables in a ranked occurs check

The frontier for a retry is the greater of the saved position and the
position protected by lasting writes. A rank is a derived upper bound
on dependencies. It can be forgotten when its number is issued again,
provided the old bindings and retained expression keys respect that
frontier. The store and the ranks of other frames are unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AssignableArguments.RetryRanks

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var Subst vars)
open Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
open Mettapedia.Languages.MeTTa.RankedOccursCheck

variable {F : Type*} {α : Type*} [Preorder α] [OrderTop α]

/-- A number belongs to this frame. Other frames have no coordinate in it. -/
abbrev Slot := Var → Option ℕ

def afterRetry (slot : Slot) (limit : ℕ) (rank : Var → α) (x : Var) : α :=
  match slot x with
  | none => rank x
  | some i => if i < limit then rank x else ⊤

variable {slot : Slot} {rank : Var → α} {termRank : Atom → α}
         {σ : Subst} {m : Machine F} {p : Choice F × ℕ}

theorem kept_iff {x : Var} {i limit : ℕ} (here : slot x = some i) (placed : rank x ≠ ⊤) :
    afterRetry slot limit rank x = rank x ↔ i < limit := by
  by_cases lt : i < limit <;> simp [afterRetry,here,lt,Ne.symm placed]

theorem released {x : Var} {i limit : ℕ} (here : slot x = some i) (free : limit ≤ i) :
    afterRetry slot limit rank x = ⊤ := by
  simp [afterRetry,here,Nat.not_lt.mpr free]

/-- A constraint on representations, independent of how bindings and
expression keys are indexed. Every slot mentioned by either retained
source is read in the state to which the choice returns. -/
structure Retained (slot : Slot) (c : State F) (σ : Subst) (termRank : Atom → α) : Prop where
  binding : ∀ z t, σ z = some t → ∀ v ∈ vars t, ∀ i, slot v = some i → Reads c (.var i)
  expression : ∀ t, termRank t ≠ ⊤ → ∀ v ∈ vars t, ∀ i, slot v = some i → Reads c (.var i)

theorem maintained
    (bound : m.Bounded) (live : p ∈ m.live.zip m.own)
    (images : Retained slot (m.retried p.1 (max p.2 m.bar)) σ termRank)
    (old : Maintained σ rank termRank) :
    Maintained σ (afterRetry slot (max p.2 m.bar) rank) termRank := by
  have stable (v : Var)
      (read : ∀ i, slot v = some i → Reads (m.retried p.1 (max p.2 m.bar)) (.var i)) :
      afterRetry slot (max p.2 m.bar) rank v = rank v := by
    cases here : slot v with
    | none => simp [afterRetry,here]
    | some i =>
      have lt : i < max p.2 m.bar := (bound.fresh p live).read i (read i here)
      simp [afterRetry,here,lt]
  refine old.forget ?_ (fun _ => Or.inl rfl) ?_ ?_
  · intro v
    unfold afterRetry
    split
    · exact .inl rfl
    · split <;> simp
  · intro z t stored v mem changed
    exact (changed (stable v (images.binding z t stored v mem))).elim
  · intro t v mem changed
    by_contra placed
    exact changed (stable v (images.expression t placed v mem))

theorem answers
    (bound : m.Bounded) (live : p ∈ m.live.zip m.own)
    (images : Retained slot (m.retried p.1 (max p.2 m.bar)) σ termRank)
    (old : Maintained σ rank termRank) (x : Var) (t : Atom) :
    Meets (afterRetry slot (max p.2 m.bar) rank) termRank σ x t ↔
      Meets rank termRank σ x t :=
  (maintained bound live images old).reaches_iff_meets.symm.trans old.reaches_iff_meets

/-- A value avoiding the reissued slot can be installed without
walking its transitive dependencies or lowering any of their ranks. -/
theorem next_write
    (bound : m.Bounded) (live : p ∈ m.live.zip m.own)
    (images : Retained slot (m.retried p.1 (max p.2 m.bar)) σ termRank)
    (old : Maintained σ rank termRank) (safe : Acyclic σ)
    {x : Var} {i : ℕ} (here : slot x = some i) (free : max p.2 m.bar ≤ i)
    {t : Atom} (avoids : x ∉ vars t) :
    Acyclic (bind σ x t) ∧ Maintained (bind σ x t)
      (afterRetry slot (max p.2 m.bar) rank) termRank := by
  have cover : Covers (fun v => v ≠ x) σ := by
    intro z u stored v mem _ same
    subst v
    exact Nat.not_lt_of_le free ((bound.fresh p live).read i (images.binding z u stored x mem i here))
  exact ⟨bind_acyclic_of_covered safe cover (fun h => h rfl) avoids,
    (maintained bound live images old).bind_unplaced (released here free) t⟩

/-- The order table is read from the newest entry towards the oldest.
An intervening entry of a different owner ends the walk. -/
def eligible (slot : Slot) (limit issued : ℕ) (v : Var) : Bool :=
  match slot v with
  | none => false
  | some i => decide (limit ≤ i ∧ i < issued)

def prefixSlots (slot : Slot) (limit issued : ℕ) (newest : List Var) : Slot :=
  fun v => if v ∈ newest.takeWhile (eligible slot limit issued) then slot v else none

theorem prefix_exact (newest : List Var) (limit issued : ℕ) (v : Var) :
    afterRetry (prefixSlots slot limit issued newest) limit rank v =
      if v ∈ newest.takeWhile (eligible slot limit issued) then ⊤ else rank v := by
  by_cases mem : v ∈ newest.takeWhile (eligible slot limit issued)
  · have yes := List.mem_takeWhile_imp mem
    cases here : slot v with
    | none => simp [eligible,here] at yes
    | some i =>
      have atLeast : limit ≤ i := by
        simp [eligible,here] at yes
        exact yes.1
      simp [afterRetry,prefixSlots,mem,here,Nat.not_lt.mpr atLeast]
  · simp [afterRetry,prefixSlots,mem]

theorem prefix_maintained
    (bound : m.Bounded) (live : p ∈ m.live.zip m.own)
    (images : Retained slot (m.retried p.1 (max p.2 m.bar)) σ termRank)
    (old : Maintained σ rank termRank) (newest : List Var) (issued : ℕ) :
    Maintained σ (fun v =>
      if v ∈ newest.takeWhile (eligible slot (max p.2 m.bar) issued) then ⊤ else rank v)
      termRank := by
  let selected := prefixSlots slot (max p.2 m.bar) issued newest
  have found {v : Var} {i : ℕ} (h : selected v = some i) : slot v = some i := by
    unfold selected prefixSlots at h
    split at h
    · exact h
    · contradiction
  have reads : Retained selected (m.retried p.1 (max p.2 m.bar)) σ termRank :=
    ⟨fun z t stored v mem i h => images.binding z t stored v mem i (found h),
     fun t placed v mem i h => images.expression t placed v mem i (found h)⟩
  have eq := funext (prefix_exact (slot := slot) (rank := rank)
      newest (max p.2 m.bar) issued)
  rw [← eq]
  exact maintained bound live reads old

/-- At most one extra coordinate is examined beyond the retired
entries. A successful visit pays for itself from the table size. -/
def probes (ok : Var → Bool) : List Var → ℕ
  | [] => 0
  | x :: xs => if ok x then probes ok xs + 1 else 1

theorem charge (ok : Var → Bool) (xs : List Var) :
    probes ok xs + (xs.dropWhile ok).length ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [probes]
  | cons x xs ih =>
    cases h : ok x <;> simp [probes,h] <;> omega

theorem intervening_owner :
    let localSlot : Slot := fun v => if v = "outside" then none else some 4
    ["a","outside","b"].dropWhile (eligible localSlot 2 7) = ["outside","b"] := by
  decide

theorem bar_needed :
    afterRetry (fun _ => some 4) (max 3 6) (fun _ => false) "x" = false ∧
    afterRetry (fun _ => some 4) 3 (fun _ => false) "x" = true := by decide

theorem edge_needed :
    let slots : Slot := fun v => if v = "child" then some 1 else some 0
    let r := afterRetry slots 1 (fun _ => false)
    ¬ WeaklyRanked r (bind (fun _ => none) "parent" (.var "child")) := by
  intro slots r h
  have le := h "parent" _ (bind_self _ _ _) "child" (by simp [vars])
  simp [r,afterRetry,slots] at le
  exact (by decide : ¬ true ≤ false) le

theorem discarded_earlier_rank (a b : α) :
    afterRetry (fun _ => some 4) 3 (fun _ => a) "x" =
    afterRetry (fun _ => some 4) 3 (fun _ => b) "x" := by
  simp [afterRetry]

end Mettapedia.Machines.AssignableArguments.RetryRanks
