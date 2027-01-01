module

public import Mettapedia.Machines.Cursor.JointChoices

/-!
# One alternative per live scope in a joint step

The owner is an occurrence, not a result value. A local step consumes
its owner. It may read shared immutable rows and produce any number of
fresh occurrences. A local check can inspect the contents of the owner
when the alternatives are formed. There is no test of other changing
rows and no joint constraint that can enable another alternative.

Under these conditions the existing maximal search chooses one match
per enabled owner. It may run those matches in any order. If a scope
continues it returns a replacement occurrence. Closing can instead
publish the reply alone, leaving no object through which its private
pending work can be resumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

variable {A K O R : Type*} [DecidableEq A]

/-- Alternatives over one private occurrence are in competition.
Different occurrences are independent, even when their labels coincide. -/
def byOwner (owner : A → K) : Plan A where
  fits x y := owner x ≠ owner y
  swap h := h.symm
  once _ h := h rfl

def OneEach (owner : A → K) (enabled selected : Finset A) :=
  selected ⊆ enabled ∧ Set.InjOn owner selected ∧
  ∀ x ∈ enabled, ∃ y ∈ selected, owner y = owner x

theorem Plan.by_owner {p : Plan A} {owner : A → K} {enabled selected : Finset A}
    (independent : ∀ i ∈ enabled, ∀ j ∈ enabled, p.fits i j ↔ owner i ≠ owner j) :
    selected ∈ p.search enabled ∅ ↔ OneEach owner enabled selected := by
  classical
  rw [Plan.search_exact]
  constructor
  · rintro ⟨sub,ok,maximal⟩
    refine ⟨sub,?_,?_⟩
    · intro a ha b hb eq
      by_contra diff
      exact (independent a (sub ha) b (sub hb)).mp (ok a ha b hb diff) eq
    · intro a ha
      by_contra none
      apply maximal a (Finset.mem_union_left _ ha)
      intro b hb
      exact (independent a ha b (sub hb)).mpr fun same => none ⟨b,hb,same.symm⟩
  · rintro ⟨sub,unique,all⟩
    refine ⟨sub,?_,?_⟩
    · intro i hi j hj ne
      exact (independent i (sub hi) j (sub hj)).mpr fun eq => ne (unique hi hj eq)
    · intro i hi fits
      rw [Finset.union_empty] at hi
      obtain ⟨j,hj,same⟩ := all i hi
      exact (independent i hi j (sub hj)).mp (fits j hj) same.symm

theorem select (owner : A → K) (s t : Finset A) :
    t ∈ (byOwner owner).search s ∅ ↔ OneEach owner s t :=
  Plan.by_owner (fun _ _ _ _ => Iff.rfl)

omit [DecidableEq A] in
theorem one_per_scope [DecidableEq K] {owner : A → K} {s t : Finset A}
    (chosen : OneEach owner s t) : t.card = (s.image owner).card := by
  have eq : t.image owner = s.image owner := by
    refine Finset.Subset.antisymm (Finset.image_mono owner chosen.1) ?_
    intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_image.mpr (chosen.2.2 x hx)
  rw [← eq, Finset.card_image_of_injOn chosen.2.1]

variable [DecidableEq O] {label : O → R} {claim : A → Commit O R}
    {owner : A → O} {store : Finset O} {available : Finset A}

/-- The offers refer to occurrences in one snapshot. The reads
are allowed to overlap each other. -/
structure Isolated (label : O → R) (claim : A → Commit O R)
    (owner : A → O) (store : Finset O) (available : Finset A) : Prop where
  enabled : ∀ i ∈ available, Enabled label store (claim i)
  takes : ∀ i ∈ available, (claim i).taken = {owner i}
  privateRead : ∀ i ∈ available, ∀ j ∈ available, owner i ∉ (claim j).kept
  positive : ∀ i ∈ available, (claim i).Positive
  allocations : ∀ i ∈ available, ∀ j ∈ available, i ≠ j →
    Disjoint (claim i).made (claim j).made

namespace Isolated

variable (h : Isolated label claim owner store available)
include h

theorem compatibility (i : A) (hi : i ∈ available) (j : A) (hj : j ∈ available) :
    (claims label claim).fits i j ↔ owner i ≠ owner j := by
  by_cases eq : i = j
  · subst j
    exact iff_of_false ((claims label claim).once _) (fun ne => ne rfl)
  rw [conflict_test label claim eq (h.positive i hi) (h.positive j hj)
    (h.allocations i hi j hj eq), h.takes i hi,h.takes j hj]
  simp [h.privateRead i hi j hj,h.privateRead j hj i hi]

theorem maximal (chosen : Finset A) :
    chosen ∈ (claims label claim).search available ∅ ↔ OneEach owner available chosen :=
  Plan.by_owner h.compatibility

theorem any_order {chosen : Finset A} (picked : OneEach owner available chosen)
    (xs : List A) (unique : xs.Nodup) (exactly : xs.toFinset = chosen) :
    Executable label store (xs.map claim) ∧
      fireList store (xs.map claim) = fire store (effectOf (xs.map claim)) :=
  final_store label claim h.enabled ((h.maximal _).mpr picked) xs unique exactly

/-- Two active owners commute, with their actual output occurrences.
They need not be the only two owners in the world. -/
theorem square {i j : A} (hi : i ∈ available) (hj : j ∈ available)
    (diff : owner i ≠ owner j) :
    Executable label store [claim i,claim j] ∧ Executable label store [claim j,claim i] ∧
      fire (fire store (claim i)) (claim j) = fire (fire store (claim j)) (claim i) := by
  have ne : i ≠ j := fun same => diff (congrArg owner same)
  have both : (claims label claim).Feasible {i,j} := by
    have ij := (h.compatibility i hi j hj).mpr diff
    intro x hx y hy d
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (d rfl).elim
    · exact ij
    · exact (claims label claim).swap ij
    · exact (d rfl).elim
  have ready : ∀ x ∈ ({i,j} : Finset A), Enabled label store (claim x) := by
    intro x hx
    apply h.enabled
    exact (show ({i,j} : Finset A) ⊆ available by simp [Finset.insert_subset_iff,hi,hj]) hx
  have serial := (feasible_iff label claim ready).mp both
  have lr := serial [i,j] (by simp [ne]) (by simp)
  have rl := serial [j,i] (by simp [ne.symm]) (by simp [Finset.insert_subset_iff])
  have start : MatchedAt store [claim i,claim j] := by
    apply MatchedAt.of_enabled (label := label)
    intro c hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl
    · exact h.enabled _ hi
    · exact h.enabled _ hj
  exact ⟨lr,rl,fireList_perm start (List.Perm.swap _ _ [])⟩

end Isolated

end Mettapedia.Machines.Cursor.JointChoices
