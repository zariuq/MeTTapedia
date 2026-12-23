module

public import Mettapedia.GSLT.Compilation.Correctness.EffectivePaths

/-!
# Search over many representatives

For a fixed finite question, different origins can require representatives
at different indices. Allocate a total rank among the origins and a final
join. Every vector of local choices is visited at the sum of its indices.
An additional diagonal revisits every offered map with increasing work.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RepresentativeSearch

open OpenTypingSearch (Test)

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w} (offer : α → Nat → List β)

/-- Keep the positions of every origin, including equal occurrences. -/
def draw : List α → Nat → List (List β)
  | [],d => if d = 0 then [[]] else []
  | x :: xs,d => (List.range (d+1)).flatMap fun i =>
    (offer x i).flatMap fun b => (draw xs (d-i)).map (b :: ·)

/-- A tuple in origin order, with exactly the indicated total index. -/
inductive Selected : List α → List β → Nat → Prop where
  | empty : Selected [] [] 0
  | cons {x xs b bs i n} (here : b ∈ offer x i) (rest : Selected xs bs n) :
      Selected (x :: xs) (b :: bs) (i+n)

theorem exact_rank (xs : List α) (bs : List β) (d : Nat) :
    bs ∈ draw offer xs d ↔ Selected offer xs bs d := by
  induction xs generalizing bs d with
  | nil =>
    constructor
    · intro seen
      unfold draw at seen
      split at seen
      · rename_i h
        obtain rfl := List.mem_singleton.mp seen
        subst d
        exact .empty
      · contradiction
    · intro h
      cases h
      simp [draw]
  | cons x xs ih =>
    simp only [draw,List.mem_flatMap,List.mem_range,List.mem_map]
    constructor
    · rintro ⟨i,hi,b,hb,rest,hs,rfl⟩
      have chosen := Selected.cons hb ((ih _ _).mp hs)
      rwa [Nat.add_sub_of_le (by omega : i ≤ d)] at chosen
    · intro h
      cases h with
      | @cons _ _ b rest i n here tail =>
        exact ⟨i,by omega,b,here,rest,(ih _ _).mpr (by simpa using tail),rfl⟩

theorem finite_choice (xs : List α) (bs : List β) :
    (∃ d, Selected offer xs bs d) ↔ List.Forall₂ (fun x b => ∃ i, b ∈ offer x i) xs bs := by
  constructor
  · rintro ⟨d,h⟩
    induction h with
    | empty => exact .nil
    | cons h _ ih => exact .cons ⟨_,h⟩ ih
  · intro h
    induction h with
    | nil => exact ⟨0,.empty⟩
    | cons h _ ih =>
      obtain ⟨_,yes⟩ := h
      obtain ⟨_,rest⟩ := ih
      exact ⟨_,.cons yes rest⟩

variable (join : List β → Nat → List γ) (origins : List α)

def batch (d : Nat) : List γ :=
  (List.range (d+1)).flatMap fun j =>
    (draw offer origins (d-j)).flatMap fun bs => join bs j

theorem batch_iff (z : γ) (d : Nat) :
    z ∈ batch offer join origins d ↔
      ∃ bs i j, Selected offer origins bs i ∧ z ∈ join bs j ∧ i+j = d := by
  simp only [batch,List.mem_flatMap,List.mem_range,exact_rank]
  constructor
  · rintro ⟨j,hj,bs,sel,yes⟩
    exact ⟨bs,_,j,sel,yes,by omega⟩
  · rintro ⟨bs,i,j,sel,yes,rfl⟩
    exact ⟨j,by omega,bs,by simpa using sel,yes⟩

/-- Duplicate *offers of a map* do not matter to existential search.
The data inside the map, including a proof with repeated parents, are
preserved. The predicate may inspect the entire proof. -/
def search [DecidableEq γ] {P : γ → Prop} (ask : ∀ z, Test (P z)) :
    Test (∃ bs, List.Forall₂ (fun x b => ∃ i, b ∈ offer x i) origins bs ∧
      ∃ j z, z ∈ join bs j ∧ P z) :=
  (EffectivePaths.diagonal (fun d => (batch offer join origins d).dedup) ask).via (by
    simp only [List.mem_dedup,batch_iff,← finite_choice]
    constructor
    · rintro ⟨_,z,⟨bs,i,j,chosen,joined,_⟩,ok⟩
      exact ⟨bs,⟨i,chosen⟩,j,z,joined,ok⟩
    · rintro ⟨bs,⟨i,chosen⟩,j,z,joined,ok⟩
      exact ⟨_,z,⟨bs,i,j,chosen,joined,rfl⟩,ok⟩)

/-- At any starting round an earlier probe may stay undecided at every
budget. A later probe can still get as much work as a finite proof needs. -/
theorem revisit {xs : Nat → List γ} {i first required unit : Nat}
    (unit_pos : 0 < unit) {z : γ} (listed : z ∈ xs i) :
    ∃ round ≥ first, i ∈ List.range (round+1) ∧ z ∈ xs i ∧
        required ≤ unit * (1 + (round-i)) := by
  refine ⟨max first (i + required), by omega, List.mem_range.mpr (by omega),listed,?_⟩
  exact le_trans (by omega : required ≤ 1 + (max first (i + required)-i))
    (Nat.le_mul_of_pos_left _ unit_pos)

#print axioms exact_rank
#print axioms search
#print axioms revisit

end Mettapedia.GSLT.Compilation.Correctness.RepresentativeSearch
