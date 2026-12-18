module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Sublists
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Lattice.Union

/-!
# Which disjoint explanations survive revision?

Offers have finite supports. A selection of offers is admissible if no
support token is used twice. Scores add; no probabilistic independence
is assumed. The observation retains all highest-scoring explanations,
including distinct occurrences that happen to carry identical data.

This is weighted set packing (for background see The Limits of Local
Search for Weighted k-Set Packing, doi:10.1007/s10107-023-02026-3).
Here a representation must survive every withdrawal of support, and
must still work after more offers arrive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algorithms.RevisionPacking

variable {α ι : Type*} [DecidableEq ι]

structure Policy (α ι : Type*) where
  needs : α → Finset ι
  weight : α → ℚ

namespace Policy

variable (p : Policy α ι)

def support (xs : List α) := (xs.map p.needs).foldr (· ∪ ·) ∅

def mass (xs : List α) := (xs.map p.weight).sum

def defeats (ys xs : List α) : Bool :=
  decide (p.support ys ⊆ p.support xs ∧ p.mass xs < p.mass ys)

def eligible (pool : List (List α)) (xs : List α) : Bool :=
  !pool.any (fun ys => p.defeats ys xs)

def frontier (pool : List (List α)) := pool.filter (p.eligible pool)

def wins (pool : List (List α)) (live : Finset ι) (xs : List α) : Bool :=
  decide (p.support xs ⊆ live) &&
    !pool.any (fun ys => decide (p.support ys ⊆ live ∧ p.mass xs < p.mass ys))

def winners (pool : List (List α)) (live : Finset ι) :=
  pool.filter (p.wins pool live)

theorem wins_iff (pool : List (List α)) (live : Finset ι) (xs : List α) :
    p.wins pool live xs = true ↔ p.support xs ⊆ live ∧
      ∀ ys ∈ pool, p.support ys ⊆ live → p.mass ys ≤ p.mass xs := by
  simp [wins, List.any_eq_false]

theorem eligible_iff (pool : List (List α)) (xs : List α) :
    p.eligible pool xs = true ↔
      ∀ ys ∈ pool, p.support ys ⊆ p.support xs → p.mass ys ≤ p.mass xs := by
  simp [eligible,defeats,List.any_eq_false]

theorem wins_somewhere (pool : List (List α)) (xs : List α) :
    p.eligible pool xs = true ↔ ∃ live, p.wins pool live xs = true := by
  rw [eligible_iff]
  constructor
  · intro best
    exact ⟨p.support xs, (p.wins_iff ..).mpr ⟨le_rfl,best⟩⟩
  rintro ⟨live,win⟩
  obtain ⟨fits,best⟩ := (p.wins_iff ..).mp win
  exact fun ys mem sub => best ys mem (sub.trans fits)

theorem maximal {pool : List (List α)} {xs : List α} (member : xs ∈ pool) :
    ∃ ys ∈ p.frontier pool, p.support ys ⊆ p.support xs ∧ p.mass xs ≤ p.mass ys := by
  classical
  let choices := pool.toFinset.filter (fun ys => p.support ys ⊆ p.support xs)
  have incl (ys : List α) : ys ∈ choices ↔ ys ∈ pool ∧ p.support ys ⊆ p.support xs := by
    simp [choices]
  obtain ⟨ys,hy,best⟩ := Finset.exists_max_image choices p.mass
    ⟨xs,(incl xs).mpr ⟨member,le_rfl⟩⟩
  obtain ⟨mem,sub⟩ := (incl ys).mp hy
  refine ⟨ys,List.mem_filter.mpr ⟨mem,(p.eligible_iff ..).mpr ?_⟩,sub,
    best xs ((incl xs).mpr ⟨member,le_rfl⟩)⟩
  exact fun zs hz h => best zs ((incl zs).mpr ⟨hz,h.trans sub⟩)

theorem winner_on_frontier (pool : List (List α)) (live : Finset ι) (xs : List α) :
    p.wins (p.frontier pool) live xs = p.wins pool live xs := by
  rw [Bool.eq_iff_iff, wins_iff, wins_iff]
  constructor
  · rintro ⟨fits,best⟩
    refine ⟨fits,fun ys mem sub => ?_⟩
    obtain ⟨zs,hz,s,w⟩ := p.maximal mem
    exact w.trans (best zs hz (s.trans sub))
  rintro ⟨fits,best⟩
  exact ⟨fits,fun ys mem => best ys (List.mem_filter.mp mem).1⟩

theorem all_winners (pool : List (List α)) (live : Finset ι) :
    p.winners (p.frontier pool) live = p.winners pool live := by
  unfold winners
  simp_rw [funext (p.winner_on_frontier pool live)]
  rw [frontier,List.filter_filter]
  apply List.filter_congr
  intro xs _
  by_cases h : p.wins pool live xs = true
  · simp [h,(p.wins_somewhere pool xs).mpr ⟨live,h⟩]
  simp [h]

def permit (a : α) (xs : List α) : Bool := decide (Disjoint (p.needs a) (p.support xs))

def grow (a : α) (pool : List (List α)) :=
  pool ++ (pool.filter (p.permit a)).map (a :: ·)

theorem mem_grow (pool : List (List α)) (a : α) (ys : List α) :
    ys ∈ p.grow a pool ↔ ys ∈ pool ∨
      ∃ xs ∈ pool, Disjoint (p.needs a) (p.support xs) ∧ a::xs = ys := by
  simp [grow,permit,and_assoc]

@[simp] theorem support_cons (a : α) (xs : List α) :
    p.support (a::xs) = p.needs a ∪ p.support xs := rfl

omit [DecidableEq ι] in
@[simp] theorem mass_cons (a : α) (xs : List α) :
    p.mass (a::xs) = p.weight a + p.mass xs := by simp [mass]

theorem smaller_grow (a : α) (pool : List (List α)) :
    p.grow a (p.frontier pool) ⊆ p.grow a pool := by
  intro xs h
  rw [mem_grow] at h ⊢
  rcases h with mem | ⟨ys,hy,d,rfl⟩
  · exact Or.inl (List.mem_filter.mp mem).1
  exact Or.inr ⟨ys,(List.mem_filter.mp hy).1,d,rfl⟩

theorem improved (a : α) (pool : List (List α)) {xs : List α}
    (mem : xs ∈ p.grow a pool) :
    ∃ ys ∈ p.grow a (p.frontier pool), p.support ys ⊆ p.support xs ∧ p.mass xs ≤ p.mass ys := by
  rcases (p.mem_grow ..).mp mem with hx | ⟨zs,hz,d,rfl⟩
  · obtain ⟨ys,hy,sub,le⟩ := p.maximal hx
    exact ⟨ys,(p.mem_grow ..).mpr (Or.inl hy),sub,le⟩
  obtain ⟨ys,hy,sub,le⟩ := p.maximal hz
  refine ⟨a::ys,(p.mem_grow ..).mpr (Or.inr ⟨ys,hy,d.mono_right sub,rfl⟩),?_,?_⟩
  · exact Finset.union_subset_union le_rfl sub
  simp [le]

theorem eligible_grow (a : α) (pool : List (List α)) (xs : List α) :
    p.eligible (p.grow a (p.frontier pool)) xs = p.eligible (p.grow a pool) xs := by
  rw [Bool.eq_iff_iff, eligible_iff, eligible_iff]
  constructor
  · intro best ys hy sub
    obtain ⟨zs,mem,s,w⟩ := p.improved a pool hy
    exact w.trans (best zs mem (s.trans sub))
  exact fun best ys hy => best ys (p.smaller_grow a pool hy)

theorem incremental (a : α) (pool : List (List α)) :
    p.frontier (p.grow a (p.frontier pool)) = p.frontier (p.grow a pool) := by
  unfold frontier
  rw [show p.eligible (p.grow a (pool.filter (p.eligible pool))) =
      p.eligible (p.grow a pool) from funext (p.eligible_grow a pool)]
  simp only [grow,List.filter_append,List.filter_map,List.filter_filter]
  congr 1
  · apply List.filter_congr
    intro xs _
    by_cases h : p.eligible (p.grow a pool) xs = true
    · have kept : p.eligible pool xs = true := (p.eligible_iff ..).mpr
        fun ys hy => (p.eligible_iff ..).mp h ys ((p.mem_grow ..).mpr (Or.inl hy))
      simp [kept]
    simp [grow] at h
    simp [h]
  · congr 1
    apply List.filter_congr
    intro xs _
    simp only [Function.comp_apply]
    by_cases ok : p.permit a xs = true
    · have sep := of_decide_eq_true ok
      by_cases good : p.eligible (p.grow a pool) (a::xs) = true
      · have kept : p.eligible pool xs = true := by
          apply (p.eligible_iff ..).mpr
          intro ys hy sub
          have both := (p.eligible_iff ..).mp good (a::ys)
            ((p.mem_grow ..).mpr (Or.inr ⟨ys,hy,sep.mono_right sub,rfl⟩))
            (Finset.union_subset_union le_rfl sub)
          simpa using both
        simp [kept]
      simp [grow] at good
      simp [good]
    simp [ok]

def all : List α → List (List α)
  | [] => [[]]
  | a::xs => p.grow a (all xs)

def build : List α → List (List α)
  | [] => [[]]
  | a::xs => p.frontier (p.grow a (build xs))

theorem build_eq (offers : List α) : p.build offers = p.frontier (p.all offers) := by
  induction offers with
  | nil => simp [build,frontier,all,eligible,defeats]
  | cons a xs ih => rw [build,ih,incremental,all]

theorem exact_winners (offers : List α) (live : Finset ι) :
    p.winners (p.build offers) live = p.winners (p.all offers) live := by
  rw [build_eq,all_winners]

theorem mem_support (offers : List α) (i : ι) :
    i ∈ p.support offers ↔ ∃ a ∈ offers, i ∈ p.needs a := by
  induction offers with
  | nil => simp [support]
  | cons a xs ih => simp [ih]

def separate (a b : α) : Prop := Disjoint (p.needs a) (p.needs b)

theorem compatible (a : α) (xs : List α) :
    Disjoint (p.needs a) (p.support xs) ↔ ∀ b ∈ xs, p.separate a b := by
  simp only [separate, Finset.disjoint_left,mem_support]
  exact ⟨fun h b hb _i hi hj => h hi ⟨b,hb,hj⟩,
    fun h _i hi ⟨b,hb,hj⟩ => h b hb hi hj⟩

theorem admissible (offers xs : List α) :
    xs ∈ p.all offers ↔ xs.Sublist offers ∧ xs.Pairwise p.separate := by
  induction offers generalizing xs with
  | nil => cases xs <;> simp [all]
  | cons a offers ih =>
    rw [all,mem_grow]
    constructor
    · rintro (mem | ⟨ys,hy,sep,rfl⟩)
      · exact ⟨((ih _).mp mem).1.cons _,((ih _).mp mem).2⟩
      exact ⟨((ih _).mp hy).1.cons_cons _,  List.pairwise_cons.mpr
        ⟨(p.compatible ..).mp sep, ((ih _).mp hy).2⟩⟩
    rintro ⟨sub,apart⟩
    cases sub with
    | cons _ s => exact Or.inl ((ih _).mpr ⟨s,apart⟩)
    | cons_cons _ s =>
      obtain ⟨sep,rest⟩ := List.pairwise_cons.mp apart
      exact Or.inr ⟨_,(ih _).mpr ⟨s,rest⟩,(p.compatible ..).mpr sep,rfl⟩

end Policy

end Mettapedia.Algorithms.RevisionPacking
