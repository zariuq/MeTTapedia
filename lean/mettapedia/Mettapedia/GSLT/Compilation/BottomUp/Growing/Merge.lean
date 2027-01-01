module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Postings

/-!
# Ordered candidates after incremental updates

Any number of clauses can match a key. The generic posting may
interleave with the keyed one, including between equal answers.
Each occurrence belongs to exactly one posting.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

variable {K R P X : Type*}

def newest (a b : Row P) := decide (b.1 ≤ a.1)

def candidates (db : Index K P) (k : K) :=
  (List.merge (db none) (db (some k)) newest).reverse

theorem size (db : Index K P) (k : K) :
    (candidates db k).length = (db none).length + (db (some k)).length := by
  simp [candidates]

variable [DecidableEq K] (key : R → Option K) (build : R → P)

/-- The only possible exclusions are rigid mismatches. -/
def allowed (k : K) (r : R) := key r = none ∨ key r = some k

instance (k : K) (r : R) : Decidable (allowed key k r) :=
  inferInstanceAs (Decidable (key r = none ∨ key r = some k))

theorem Before.posting {rs : Book R} {i : Nat} (old : Before i rs) (b : Option K) :
    Before i (index key build rs b) := by
  intro e member
  obtain ⟨entry,inside,generated⟩ := List.mem_filterMap.mp member
  split at generated
  · obtain rfl := Option.some.inj generated
    exact old _ inside
  · contradiction

private theorem left (l r : Book P) (e : Row P) (ord : Before e.1 r) :
    List.merge (e::l) r newest = e :: List.merge l r newest := by
  cases r with
  | nil => simp
  | cons a rest =>
    have early : newest e a = true := decide_eq_true (Nat.le_of_lt (ord a (List.mem_cons_self ..)))
    rw [List.cons_merge_cons,ite_eq_left early]

private theorem right (l r : Book P) (e : Row P) (ord : Before e.1 l) :
    List.merge l (e::r) newest = e :: List.merge l r newest := by
  cases l with
  | nil => simp
  | cons a rest =>
    have early : newest a e ≠ true := by
      rw [newest,Ne,decide_eq_true_eq]
      exact Nat.not_le.mpr (ord a (List.mem_cons_self ..))
    rw [List.cons_merge_cons,ite_eq_right early]

theorem newest_first (rs : Book R) (k : K) (ord : Ordered rs) :
    List.merge (index key build rs none) (index key build rs (some k)) newest =
      (rs.filter (fun e => decide (allowed key k e.2))).map (prepare build) := by
  induction rs with
  | nil => simp [index]
  | cons e rest ih =>
    obtain ⟨old,tail⟩ := List.pairwise_cons.mp ord
    have before : Before e.1 rest := old
    have general := Before.posting key build before none
    have specific := Before.posting key build before (some k)
    rw [← inserted,List.filter_cons]
    by_cases wild : key e.2 = none
    · simp only [insert,wild,Function.update_self,Function.update_of_ne (by simp : some k ≠ none),
        allowed,true_or,decide_true,ite_true,List.map_cons]
      rw [left _ _ _ specific,ih tail]
      rfl
    · by_cases here : key e.2 = some k
      · simp only [insert,here,Function.update_self,Function.update_of_ne (by simp : none ≠ some k),
          allowed,or_true,decide_true,ite_true,List.map_cons]
        rw [right _ _ _ general,ih tail]
        rfl
      · simp [insert,Function.update_of_ne (Ne.symm wild),Function.update_of_ne (Ne.symm here),
          allowed,wild,here,ih tail]

/-- The candidate route is sufficient as soon as every omission has
an empty segment. A retained occurrence still runs its own matcher. -/
theorem answers (rs : Book R) (ord : Ordered rs) (k : K)
    (ask : P → List X) (source : R → List X)
    (localCode : ∀ r, ask (build r) = source r)
    (cover : ∀ r, source r ≠ [] → allowed key k r) :
    (candidates (index key build rs) k).flatMap (fun e => ask e.2) =
      rs.reverse.flatMap (fun e => source e.2) := by
  unfold candidates
  rw [newest_first key build rs k ord,← List.map_reverse,← List.filter_reverse]
  generalize rs.reverse = rows
  induction rows with
  | nil => rfl
  | cons e rest ih =>
    by_cases yes : allowed key k e.2
    · simp [yes,prepare,localCode,ih]
    · have skip : source e.2 = [] := by
        by_contra ne
        exact yes (cover _ ne)
      simp [yes,skip,ih]

end Mettapedia.GSLT.Compilation.BottomUp.Growing
