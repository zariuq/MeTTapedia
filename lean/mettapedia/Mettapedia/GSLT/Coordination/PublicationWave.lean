module

public import Mettapedia.Machines.Cursor.ScopeWaves

/-!
# An absence check and a publication right

Each worker owns a draft, all check that no reply has been posted.
There is one further occurrence that can either be read or consumed.
Make the read shareable and the check still prevents two sequential
publications. Admit simultaneous writers as well and the two changes
interact. All the absence checks see the same empty entry state.

This is a local publication model. It assumes an atomic transition at
the owner. It does not construct an agreement protocol between replicas.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.PublicationWave

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

inductive Row (I : Type) where
  | draft (worker : I)
  | posted (worker : I)
  | permit
  deriving DecidableEq

open Row

variable {I : Type} [DecidableEq I]

def published : Row I → Bool
  | .posted _ => true
  | _ => false

def initial (team : Finset I) : Finset (Row I) := insert permit (team.image draft)

def submit (share : Bool) (i : I) : Commit (Row I) (Row I) where
  taken := if share then {draft i} else {draft i,permit}
  kept := if share then {permit} else ∅
  made := {posted i}
  queries := [⟨published,∅⟩]

theorem active {i : I} {team : Finset I} (member : i ∈ team) (share : Bool) :
    Enabled id (initial team) (submit share i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases share <;> simp [submit,initial,member,Finset.insert_subset_iff]
  · cases share <;> simp [submit,initial]
  · cases share <;> simp [submit]
  · simp [submit,initial]
  · intro test present
    obtain rfl := List.mem_singleton.mp present
    ext x
    rw [mem_regionOf]
    cases x <;> simp [initial,published]

/-- After a single publication the absence check fails for every
worker, even when the publication right is reusable. -/
theorem serial (team : Finset I) (i j : I) (share : Bool) :
    ¬ Enabled id (fire (initial team) (submit share i)) (submit share j) := by
  intro next
  have empty := next.queries_hold ⟨published,∅⟩ (by simp [submit])
  have seen : posted i ∈ regionOf id (fire (initial team) (submit share i)) published := by
    exact mem_regionOf.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),rfl⟩
  unfold PredicateQuery.Holds at empty
  rw [show regionOf id (fire (initial team) (submit share i)) published = ∅ from empty] at seen
  exact Finset.notMem_empty _ seen

theorem private_drafts {i j : I} (ne : i ≠ j) :
    ¬Clash (submit true i) (submit true j) := by simp [Clash,submit,ne]

theorem one_right (i j : I) : Clash (submit false i) (submit false j) := by
  left
  exact fun h => Finset.disjoint_left.mp h (show permit ∈ (submit false i).taken by simp [submit]) (by simp [submit])

/-- For any number of distinct workers, sharing the right admits
every selected submitter. Taking it admits at most one. -/
theorem synchronous (share : Bool) {team : Finset I} (xs : List I) (unique : xs.Nodup)
    (eligible : ∀ i ∈ xs, i ∈ team) :
    EveryEnabled id (initial team) (xs.map (submit share)) ↔ share ∨ xs.length ≤ 1 := by
  have enabled : ∀ c ∈ xs.map (submit share), Enabled id (initial team) c := by
    intro c mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact active (eligible i hi) _
  have apart : ∀ c ∈ xs.map (submit share), ∀ d ∈ xs.map (submit share), Disjoint c.taken d.kept := by
    intro c hc d hd
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    cases share <;> simp [submit]
  rw [everyEnabled_iff,and_iff_right enabled,and_iff_left apart,List.pairwise_map]
  cases share with
  | true => exact iff_of_true (unique.imp (fun ne => private_drafts ne)) (.inl rfl)
  | false =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        refine iff_of_false (fun h => (List.pairwise_cons.mp h).1 _ List.mem_cons_self (one_right _ _)) ?_
        simp

/-- Posting is by occurrence. The entry guard alone puts no bound on
the number of new replies in a synchronous update. -/
theorem posts (team : Finset I) (share : Bool) (xs : List I) (i : I) :
    posted i ∈ fire (initial team) (amalgamate (xs.map (submit share))) ↔ i ∈ xs := by
  simp only [fire,amalgamate,Finset.mem_union,Finset.mem_sdiff]
  have no : posted i ∉ initial team := by simp [initial]
  rw [or_iff_right (fun h => no h.1), mem_madeOf]
  constructor
  · rintro ⟨c,mem,hit⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have same : i = j := by simpa [submit] using hit
    exact same.symm ▸ hj
  · intro mem
    exact ⟨_,List.mem_map.mpr ⟨i,mem,rfl⟩,by simp [submit]⟩

end Mettapedia.GSLT.Coordination.PublicationWave
