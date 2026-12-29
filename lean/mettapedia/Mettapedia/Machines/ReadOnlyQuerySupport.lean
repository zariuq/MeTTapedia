module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mathlib.Data.List.Dedup

/-!
# Exact support of an answer in a read-only store

A certificate usually gives a sufficient set of reads. For some
observations, changing any of those coordinates also changes the
answer. A nonadaptive query then achieves a lower bound against all
adaptive programs, for each store separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

variable {K V A : Type*} [DecidableEq K]

theorem must_read_changed (f : (K → V) → A) (program : Program K V A)
    (correct : ∀ cells, (run cells program).answer = f cells)
    (cells : K → V) (key : K) (new : V)
    (changed : f (Function.update cells key new) ≠ f cells) :
    key ∈ (run cells program).reads.map Prod.fst := by
  by_contra absent
  have agree : Agrees (Function.update cells key new) (run cells program).reads := by
    intro observed member
    have different : observed.1 ≠ key := fun same =>
      absent (List.mem_map.mpr ⟨observed, member, same⟩)
    simpa [Function.update, different] using run_agrees cells program observed member
  have same := congrArg Observation.answer
    (run_eq_of_agrees cells (Function.update cells key new) program agree)
  rw [correct, correct] at same
  exact changed same

/-- Agreement on the keys both preserves and reflects answer equality.
Programs that only need a coarser observation can have smaller support. -/
def ExactSupport (f : (K → V) → A) (keys : List K) :=
  ∀ a b, f a = f b ↔ ∀ k ∈ keys, a k = b k

/-- Fill a private assignment before computing the answer. Values in
the initial assignment outside the requested keys are never read from
the external store. -/
def gather (f : (K → V) → A) (initial : K → V) : List K → Program K V A
  | [] => .pure (f initial)
  | k :: ks => .read k fun answer => gather f (Function.update initial k answer) ks

variable {f : (K → V) → A} {keys : List K}

theorem gather_reads (store initial : K → V) (f : (K → V) → A) (keys : List K) :
    (run store (gather f initial keys)).reads = samples store keys := by
  induction keys generalizing initial with
  | nil => rfl
  | cons k ks ih =>
    change (k,store k) :: (run store (gather f (Function.update initial k (store k)) ks)).reads =
      (k,store k) :: samples store ks
    rw [ih]

theorem gather_answer (store initial : K → V) (f : (K → V) → A) (keys : List K) :
    (run store (gather f initial keys)).answer =
      f (fun k => if k ∈ keys then store k else initial k) := by
  induction keys generalizing initial with
  | nil => simp [gather,run]
  | cons k ks ih =>
    change (run store (gather f (Function.update initial k (store k)) ks)).answer = _
    rw [ih]
    congr 1
    funext j
    by_cases same : j = k
    · simp [same]
    · simp [same,Function.update]

namespace ExactSupport

def query (f : (K → V) → A) (keys : List K) (initial : K → V) :=
  gather f initial keys.dedup

variable (exactOn : ExactSupport f keys)

include exactOn

theorem correct (store initial : K → V) : (run store (query f keys initial)).answer = f store := by
  rw [query,gather_answer]
  exact (exactOn _ _).mpr fun i mem => ite_eq_left (List.mem_dedup.mpr mem)

theorem required [Nontrivial V] (program : Program K V A)
    (right : ∀ cells, (run cells program).answer = f cells) (store : K → V)
    (key : K) (hit : key ∈ keys) :
    key ∈ (run store program).reads.map Prod.fst := by
  obtain ⟨other,different⟩ := exists_ne (store key)
  apply must_read_changed f program right store key other
  intro same
  have shifted := (exactOn _ _).mp same key hit
  exact different (by simpa using shifted)

theorem optimal [Nontrivial V] (program : Program K V A)
    (right : ∀ cells, (run cells program).answer = f cells) (store initial : K → V) :
    (run store (query f keys initial)).reads.length ≤ (run store program).reads.length := by
  rw [query,gather_reads,samples,List.length_map]
  have sub : keys.dedup ⊆ (run store program).reads.map Prod.fst :=
    fun {key} mem => exactOn.required program right store key (List.mem_dedup.mp mem)
  simpa only [List.length_map] using (List.nodup_dedup keys).length_le_of_subset sub

theorem reuse_iff (old fresh initial : K → V) :
    Agrees fresh (run old (query f keys initial)).reads ↔ f fresh = f old := by
  rw [query,gather_reads,agrees_samples_iff,exactOn]
  simp only [List.mem_dedup]

end ExactSupport
end Mettapedia.Machines.ReadOnlyQuery
