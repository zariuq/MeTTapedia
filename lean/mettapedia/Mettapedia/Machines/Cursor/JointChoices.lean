module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Waves

/-!
# Maximal choices at a fixed store

The vertices are individual matches, including the particular copies
selected. A pair of vertices may forbid one another. Only the part of
joint admission determined by such pairwise constraints is considered
here. Shared unassigned variables and tests on the joint result can make
the graph model inapplicable.

Enumeration and charging are separate. A search that returns only maximal
choices can still be charged for exactly the nonempty admissible subsets.
Each branch either selects its first member, keeping only compatible
options, or skips the member and incurs the obligation to block it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices

variable {α : Type*}

/-- A symmetric irreflexive relation between occurrences of matches.
The relation is true for pairs that can be selected together. -/
structure Plan (α : Type*) where
  fits : α → α → Prop
  swap : ∀ {i j}, fits i j → fits j i
  once : ∀ i, ¬ fits i i

namespace Plan

variable (p : Plan α)

/-- Every distinct pair can coexist. This includes the empty partial choice. -/
def Feasible (s : Finset α) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p.fits i j

open Classical in
noncomputable def after (s : Finset α) (i : α) : Finset α :=
  s.filter (p.fits i)

@[simp] theorem mem_after {s : Finset α} {i j : α} :
    j ∈ p.after s i ↔ j ∈ s ∧ p.fits i j := by
  classical
  exact Finset.mem_filter

@[simp] theorem self_after (s : Finset α) (i : α) : i ∉ p.after s i :=
  fun h => p.once i (p.mem_after.mp h).2

theorem shrink {s : Finset α} {i : α} (hi : i ∈ s) :
    (p.after s i).card < s.card :=
  Finset.card_lt_card ⟨fun _ h => (p.mem_after.mp h).1,
    fun sub => p.self_after s i (sub hi)⟩

theorem feasible_down {s t : Finset α} (small : t ⊆ s) (h : p.Feasible s) :
    p.Feasible t :=
  fun i u j v => h i (small u) j (small v)

variable [DecidableEq α]

theorem extend {s : Finset α} {i : α} (hi : i ∉ s) :
    p.Feasible (insert i s) ↔ p.Feasible s ∧ ∀ j ∈ s, p.fits i j := by
  constructor
  · intro h
    exact ⟨p.feasible_down (Finset.subset_insert i s) h,
      fun j hj => h i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))⟩
  · rintro ⟨h, fit⟩ j hj k hk ne
    rcases Finset.mem_insert.mp hj with rfl | in_j <;>
      rcases Finset.mem_insert.mp hk with rfl | in_k
    · exact (ne rfl).elim
    · exact fit _ in_k
    · exact p.swap (fit _ in_j)
    · exact h _ in_j _ in_k ne

/-- The outstanding alternatives include skipped candidates. None may
still fit at completion. Irreflexivity accounts for the chosen ones. -/
def Completes (remaining skipped chosen : Finset α) : Prop :=
  chosen ⊆ remaining ∧ p.Feasible chosen ∧
  ∀ i ∈ remaining ∪ skipped, ¬ ∀ j ∈ chosen, p.fits i j

/-- With no prior choices, success is maximality by inclusion. -/
theorem maximal_iff (s t : Finset α) :
    p.Completes s ∅ t ↔ t ⊆ s ∧ p.Feasible t ∧
      ∀ u, t ⊆ u → u ⊆ s → p.Feasible u → u ⊆ t := by
  simp only [Completes, Finset.union_empty]
  constructor
  · rintro ⟨sub, ok, blocked⟩
    refine ⟨sub, ok, ?_⟩
    intro u more inside good i hi
    by_contra absent
    exact blocked i (inside hi) (fun j hj => good i hi j (more hj)
      (fun e => absent (e ▸ hj)))
  · rintro ⟨sub, ok, biggest⟩
    refine ⟨sub, ok, ?_⟩
    intro i hi fits
    have absent : i ∉ t := fun h => p.once i (fits i h)
    exact absent (biggest (insert i t) (Finset.subset_insert _ _)
      (Finset.insert_subset hi sub) ((p.extend absent).mpr ⟨ok, fits⟩)
      (Finset.mem_insert_self ..))

/-- Taking a member removes all the alternatives that it has blocked from
both lists. Already skipped alternatives that it missed still matter. -/
theorem choose {s x t : Finset α} {i : α} (hi : i ∈ s) (fresh : i ∉ t) :
    p.Completes s x (insert i t) ↔ p.Completes (p.after s i) (p.after x i) t := by
  constructor
  · rintro ⟨sub, ok, blocked⟩
    obtain ⟨good, fits⟩ := (p.extend fresh).mp ok
    refine ⟨fun j hj => p.mem_after.mpr ⟨sub (Finset.mem_insert_of_mem hj), fits j hj⟩,
      good, ?_⟩
    intro j hj viable
    have both : j ∈ s ∪ x ∧ p.fits i j := by
      simpa only [Finset.mem_union, mem_after, or_and_right] using hj
    apply blocked j both.1
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | ink
    · exact p.swap both.2
    · exact viable k ink
  · rintro ⟨sub, ok, blocked⟩
    refine ⟨Finset.insert_subset hi (fun j h => (p.mem_after.mp (sub h)).1),
      (p.extend fresh).mpr ⟨ok, fun j h => (p.mem_after.mp (sub h)).2⟩, ?_⟩
    intro j hj viable
    have pair : p.fits i j := p.swap (viable i (Finset.mem_insert_self ..))
    have both : j ∈ p.after s i ∪ p.after x i := by
      simpa only [Finset.mem_union, mem_after, or_and_right] using And.intro hj pair
    exact blocked j both (fun k hk => viable k (Finset.mem_insert_of_mem hk))

theorem skip {s x t : Finset α} {i : α} (hi : i ∈ s) (fresh : i ∉ t) :
    p.Completes s x t ↔ p.Completes (s.erase i) (insert i x) t := by
  have same : s.erase i ∪ insert i x = s ∪ x := by
    ext a
    by_cases h : a = i
    · subst a
      simp [hi]
    · simp [h]
  have sub : t ⊆ s.erase i ↔ t ⊆ s := by
    constructor
    · exact fun h => Finset.Subset.trans h (Finset.erase_subset _ _)
    · exact fun h a ha => Finset.mem_erase.mpr ⟨fun e => fresh (e ▸ ha), h ha⟩
  simp only [Completes, sub, same]

theorem blocked {s x : Finset α} {i : α} (hi : i ∈ x)
    (compatible : ∀ j ∈ s, p.fits i j) (t : Finset α) :
    ¬ p.Completes s x t := by
  rintro ⟨sub, -, endgame⟩
  exact endgame i (Finset.mem_union_right _ hi) (fun j hj => compatible j (sub hj))

@[simp] theorem no_choices (x t : Finset α) :
    p.Completes ∅ x t ↔ t = ∅ ∧ x = ∅ := by
  by_cases e : t = ∅
  · subst t
    simp [Completes, Feasible, Finset.eq_empty_iff_forall_notMem]
  · simp [Completes, e]

/- All feasible subfamilies, including the empty one. Used for accounting.
Enumerating this powerset is unnecessary even for the charge. -/
open Classical in
noncomputable def family (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter p.Feasible

omit [DecidableEq α] in
@[simp] theorem mem_family {s t : Finset α} :
    t ∈ p.family s ↔ t ⊆ s ∧ p.Feasible t := by
  classical
  simp [family]

theorem decomposition {s : Finset α} {i : α} (hi : i ∈ s) :
    p.family s = p.family (s.erase i) ∪
      (p.family (p.after s i)).image (insert i) := by
  ext t
  rw [mem_family, Finset.mem_union, mem_family, Finset.mem_image]
  constructor
  · rintro ⟨sub, ok⟩
    by_cases h : i ∈ t
    · right
      refine ⟨t.erase i, p.mem_family.mpr ⟨?_, p.feasible_down (Finset.erase_subset _ _) ok⟩,
        Finset.insert_erase h⟩
      intro j hj
      obtain ⟨ne, inside⟩ := Finset.mem_erase.mp hj
      exact p.mem_after.mpr ⟨sub inside, ok i h j inside ne.symm⟩
    · exact .inl ⟨fun _ ha => Finset.mem_erase.mpr ⟨fun e => h (e ▸ ha), sub ha⟩, ok⟩
  · rintro (⟨sub, ok⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨Finset.Subset.trans sub (Finset.erase_subset _ _), ok⟩
    · obtain ⟨sub, ok⟩ := p.mem_family.mp ha
      have fresh : i ∉ a := fun h => p.self_after s i (sub h)
      exact ⟨Finset.insert_subset hi (fun _ h => (p.mem_after.mp (sub h)).1),
        (p.extend fresh).mpr ⟨ok, fun _ h => (p.mem_after.mp (sub h)).2⟩⟩

theorem count_split {s : Finset α} {i : α} (hi : i ∈ s) :
    (p.family s).card = (p.family (s.erase i)).card + (p.family (p.after s i)).card := by
  rw [p.decomposition hi, Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · intro a ha b hb eq
    have fresh {t} (ht : t ∈ p.family (p.after s i)) : i ∉ t :=
      fun h => p.self_after s i ((p.mem_family.mp ht).1 h)
    simpa [Finset.erase_insert (fresh ha), Finset.erase_insert (fresh hb)] using
      congrArg (fun t : Finset α => t.erase i) eq
  · apply Finset.disjoint_left.mpr
    intro t ht hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.notMem_erase i s ((p.mem_family.mp ht).1 (Finset.mem_insert_self ..))

/-- The accounting does not visit the proper subfamilies of an independent
group. All of them are feasible, but there is just one maximal answer. -/
theorem independent {s : Finset α} (ok : p.Feasible s) :
    (p.family s).card = 2 ^ s.card ∧ ∀ t, p.Completes s ∅ t ↔ t = s := by
  have full : p.family s = s.powerset := by
    ext t
    simp only [mem_family, Finset.mem_powerset]
    exact ⟨And.left, fun sub => ⟨sub, p.feasible_down sub ok⟩⟩
  rw [full, Finset.card_powerset]
  refine ⟨rfl, fun t => ?_⟩
  rw [p.maximal_iff]
  constructor
  · rintro ⟨sub, -, max⟩
    exact Finset.Subset.antisymm sub (max s sub (Finset.Subset.refl _) ok)
  · rintro rfl
    exact ⟨Finset.Subset.refl _, ok, fun _ _ inside _ => inside⟩

/- Branch on a candidate in both searches. The count takes the sum of
the two child counts. The answers must also account for skipped choices.
The early exit avoids traversing every subset of an independent group. -/
open Classical in
noncomputable def search (s x : Finset α) : Finset (Finset α) :=
  if ∃ i ∈ x, ∀ j ∈ s, p.fits i j then ∅
  else if h : s.Nonempty then
    let i := h.choose
    (search (p.after s i) (p.after x i)).image (insert i) ∪
      search (s.erase i) (insert i x)
  else {∅}
termination_by s.card
decreasing_by
  · exact p.shrink h.choose_spec
  · exact Finset.card_erase_lt_of_mem h.choose_spec

theorem search_exact (s x t : Finset α) : t ∈ p.search s x ↔ p.Completes s x t := by
  classical
  rw [search]
  split
  · rename_i blocked
    obtain ⟨i, hi, all⟩ := blocked
    simp [p.blocked hi all t]
  split
  · rename_i h
    let i := h.choose
    have hi : i ∈ s := h.choose_spec
    have yes := search_exact (p.after s i) (p.after x i) (t.erase i)
    have no := search_exact (s.erase i) (insert i x) t
    rw [Finset.mem_union, Finset.mem_image, no]
    constructor
    · rintro (⟨a, ha, eq⟩ | skip_i)
      · have included := search_exact (p.after s i) (p.after x i) a
        have answer := included.mp ha
        have fresh : i ∉ a := fun h => p.self_after s i (answer.1 h)
        rw [← eq]
        exact (p.choose hi fresh).mpr answer
      · exact (p.skip hi (fun h => Finset.notMem_erase i s (skip_i.1 h))).mpr skip_i
    · intro answer
      by_cases it : i ∈ t
      · exact .inl ⟨_, yes.mpr ((p.choose hi (Finset.notMem_erase i t)).mp
          (by rwa [Finset.insert_erase it])), Finset.insert_erase it⟩
      · exact .inr ((p.skip hi it).mp answer)
  · rename_i good h
    have em : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have none : x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      good ⟨i, hi, by simp [em]⟩
    simp [em, none]
termination_by s.card
decreasing_by
  · exact p.shrink hi
  · exact Finset.card_erase_lt_of_mem hi
  · exact p.shrink hi

/-- Number of charged selections, before testing maximality. -/
noncomputable def charge (s : Finset α) : ℕ := (p.family s).card - 1

omit [DecidableEq α] in
theorem family_pos (s : Finset α) : 0 < (p.family s).card :=
  Finset.card_pos.mpr ⟨∅, p.mem_family.mpr ⟨Finset.empty_subset _, by simp [Feasible]⟩⟩

theorem charge_split {s : Finset α} {i : α} (hi : i ∈ s) :
    p.charge s = p.charge (s.erase i) + 1 + p.charge (p.after s i) := by
  unfold charge
  rw [p.count_split hi]
  have := p.family_pos (s.erase i)
  have := p.family_pos (p.after s i)
  omega

/-- All subsets can be accounted for by a single doubling when the pivot
commutes with every other member. -/
theorem charge_free {s : Finset α} {i : α} (hi : i ∈ s)
    (free : ∀ j ∈ s, i ≠ j → p.fits i j) :
    p.charge s = 2 * p.charge (s.erase i) + 1 := by
  have eq : p.after s i = s.erase i := by
    ext j
    rw [mem_after, Finset.mem_erase]
    exact ⟨fun h => ⟨fun e => p.once i (e ▸ h.2), h.1⟩,
      fun h => ⟨h.2, free j h.2 h.1.symm⟩⟩
  rw [p.charge_split hi, eq]
  omega

/-- Noninteracting components may be charged independently, even when
members compete within either component. -/
theorem components (s t : Finset α)
    (apart : ∀ i ∈ s, ∀ j ∈ t, p.fits i j) :
    (p.family (s ∪ t)).card = (p.family s).card * (p.family t).card := by
  let join := fun z : Finset α × Finset α => z.1 ∪ z.2
  have separate : Disjoint s t :=
    Finset.disjoint_left.mpr fun i hi hj => p.once i (apart i hi i hj)
  have project {z : Finset α × Finset α} (member : z ∈ p.family s ×ˢ p.family t) :
      (join z ∩ s, join z ∩ t) = z := by
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp member
    have left := (p.mem_family.mp hl).1
    have right := (p.mem_family.mp hr).1
    apply Prod.ext
    · change join z ∩ s = z.1
      ext i
      simp only [Finset.mem_inter, join, Finset.mem_union]
      exact ⟨fun h => h.1.elim id fun o =>
          (Finset.disjoint_left.mp separate h.2 (right o)).elim,
        fun o => ⟨.inl o, left o⟩⟩
    · change join z ∩ t = z.2
      ext i
      simp only [Finset.mem_inter, join, Finset.mem_union]
      exact ⟨fun h => h.1.elim (fun o =>
          (Finset.disjoint_left.mp separate (left o) h.2).elim) id,
        fun o => ⟨.inr o, right o⟩⟩
  have eq : p.family (s ∪ t) = (p.family s ×ˢ p.family t).image join := by
    ext a
    rw [mem_family, Finset.mem_image]
    constructor
    · rintro ⟨sub, ok⟩
      refine ⟨(a ∩ s, a ∩ t), Finset.mk_mem_product
        (p.mem_family.mpr ⟨Finset.inter_subset_right, p.feasible_down Finset.inter_subset_left ok⟩)
        (p.mem_family.mpr ⟨Finset.inter_subset_right, p.feasible_down Finset.inter_subset_left ok⟩), ?_⟩
      change a ∩ s ∪ a ∩ t = a
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr sub]
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨left, oka⟩ := p.mem_family.mp ha
      obtain ⟨right, okb⟩ := p.mem_family.mp hb
      refine ⟨Finset.union_subset_union left right, ?_⟩
      intro i hi j hj ne
      rcases Finset.mem_union.mp hi with il | ir <;>
        rcases Finset.mem_union.mp hj with jl | jr
      · exact oka i il j jl ne
      · exact apart i (left il) j (right jr)
      · exact p.swap (apart j (left jl) i (right ir))
      · exact okb i ir j jr ne
  rw [eq, Finset.card_image_of_injOn, Finset.card_product]
  intro a ha b hb joined
  exact (project ha).symm.trans ((congrArg (fun u => (u ∩ s, u ∩ t)) joined).trans (project hb))

theorem charge_components (s t : Finset α)
    (apart : ∀ i ∈ s, ∀ j ∈ t, p.fits i j) :
    p.charge (s ∪ t) = p.charge s * p.charge t + p.charge s + p.charge t := by
  have plus (u : Finset α) : (p.family u).card = p.charge u + 1 := by
    unfold charge
    have := p.family_pos u
    omega
  have product := p.components s t apart
  rw [plus, plus, plus] at product
  rw [add_mul, mul_add, mul_one, one_mul, ← add_assoc] at product
  exact Nat.add_right_cancel product

/-- A compatible sample suffices to rule out a budget, even in a family
too large for a dense table of pairwise conflicts. -/
theorem lower_bound {s t : Finset α} (sub : t ⊆ s) (ok : p.Feasible t) :
    2 ^ t.card - 1 ≤ p.charge s := by
  have incl : p.family t ⊆ p.family s := by
    intro u hu
    obtain ⟨inside, good⟩ := p.mem_family.mp hu
    exact p.mem_family.mpr ⟨Finset.Subset.trans inside sub, good⟩
  rw [← (p.independent ok).1]
  exact Nat.sub_le_sub_right (Finset.card_le_card incl) 1

/-- Stop inside the first branch that will not fit. The successor
bound accounts for the singleton pivot, even if it has no partners. -/
theorem split_budget {s : Finset α} {i : α} (member : i ∈ s) (room : ℕ) :
    p.charge s ≤ room ↔
      0 < room ∧ p.charge (s.erase i) ≤ room - 1 ∧
      p.charge (p.after s i) ≤ room - 1 - p.charge (s.erase i) := by
  rw [p.charge_split member]
  omega

theorem free_budget {s : Finset α} {i : α} (member : i ∈ s)
    (free : ∀ j ∈ s, i ≠ j → p.fits i j) (room : ℕ) :
    p.charge s ≤ room ↔ 0 < room ∧ p.charge (s.erase i) ≤ (room - 1) / 2 := by
  rw [p.charge_free member free]
  omega

/-- Two disconnected components. Before multiplying, assign the left
component the largest allowance possible when the right is nonempty.
The unused capacity determines the second allowance by division. -/
theorem component_budget (s t : Finset α)
    (apart : ∀ i ∈ s, ∀ j ∈ t, p.fits i j) (other : t.Nonempty) (room : ℕ) :
    p.charge (s ∪ t) ≤ room ↔ 0 < room ∧
      p.charge s ≤ (room - 1) / 2 ∧
      p.charge t ≤ (room - p.charge s) / (p.charge s + 1) := by
  have pos : 1 ≤ p.charge t := by
    obtain ⟨i, hi⟩ := other
    rw [p.charge_split hi]
    omega
  have grows := Nat.mul_le_mul_left (p.charge s) pos
  rw [Nat.mul_one] at grows
  rw [p.charge_components s t apart, Nat.le_div_iff_mul_le (Nat.succ_pos (p.charge s)),
    Nat.mul_succ, Nat.mul_comm (p.charge t) (p.charge s)]
  omega

end Plan

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

variable {O R : Type*} [DecidableEq O] (label : O → R) (claim : α → Commit O R)

/-- Matches are indexed. Equal commits under different keys can be
different matches, for example two readers with the same observations. -/
def claims : Plan α where
  fits i j := i ≠ j ∧ Independent label (claim i) (claim j)
  swap h := ⟨Ne.symm h.1, h.2.symm⟩
  once _ h := h.1 rfl

/-- If products are assigned distinct fresh identities and there are no
predicate queries, the entire conflict test is on the physical operands. -/
theorem conflict_test {i j : α} (diff : i ≠ j)
    (left : (claim i).Positive) (right : (claim j).Positive)
    (fresh : Disjoint (claim i).made (claim j).made) :
    (claims label claim).fits i j ↔
      Disjoint (claim i).taken (claim j).taken ∧
      Disjoint (claim i).taken (claim j).kept ∧
      Disjoint (claim j).taken (claim i).kept := by
  unfold Commit.Positive at left right
  simp [claims, Independent, Clash, Spoils, WritesInto, left, right, diff, fresh]

variable [DecidableEq α]

def InAnyOrder (store : Finset O) (chosen : Finset α) : Prop :=
  ∀ xs : List α, xs.Nodup → xs.toFinset ⊆ chosen → Executable label store (xs.map claim)

/-- Under a common snapshot, pairwise compatibility characterizes exactly
the sets whose members, or any of their subfamilies, can run in any order. -/
theorem feasible_iff {store : Finset O} {s : Finset α}
    (ready : ∀ i ∈ s, Enabled label store (claim i)) :
    (claims label claim).Feasible s ↔ InAnyOrder label claim store s := by
  constructor
  · intro ok xs distinct sub
    apply executable_of_pairwise_independent
    · intro c member
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
      exact ready i (sub (List.mem_toFinset.mpr hi))
    · apply List.pairwise_map.mpr
      exact distinct.imp_of_mem fun {i j} hi hj different =>
        (ok i (sub (List.mem_toFinset.mpr hi)) j (sub (List.mem_toFinset.mpr hj)) different).2
  · intro all i hi j hj ne
    have ij := all [i, j] (by simp [ne]) (by simp [Finset.insert_subset_iff, hi, hj])
    have ji := all [j, i] (by simp [ne.symm]) (by simp [Finset.insert_subset_iff, hi, hj])
    exact ⟨ne, (independent_iff_both_orders (ready i hi) (ready j hj)).mpr
      ⟨(executable_cons_iff.mp (executable_cons_iff.mp ij).2).1,
       (executable_cons_iff.mp (executable_cons_iff.mp ji).2).1⟩⟩

theorem maximal_claims {store : Finset O} {s t : Finset α}
    (ready : ∀ i ∈ s, Enabled label store (claim i)) :
    t ∈ (claims label claim).search s ∅ ↔
      t ⊆ s ∧ InAnyOrder label claim store t ∧
        ∀ u, t ⊆ u → u ⊆ s → InAnyOrder label claim store u → u ⊆ t := by
  rw [Plan.search_exact, Plan.maximal_iff]
  constructor
  · rintro ⟨sub, ok, max⟩
    refine ⟨sub, (feasible_iff label claim (fun i h => ready i (sub h))).mp ok, ?_⟩
    exact fun u inner outer any => max u inner outer
      ((feasible_iff label claim (fun i h => ready i (outer h))).mpr any)
  · rintro ⟨sub, ok, max⟩
    refine ⟨sub, (feasible_iff label claim (fun i h => ready i (sub h))).mpr ok, ?_⟩
    exact fun u inner outer any => max u inner outer
      ((feasible_iff label claim (fun i h => ready i (outer h))).mp any)

/-- Every returned schedule reaches the same store as its joint update. -/
theorem final_store {store : Finset O} {s t : Finset α}
    (ready : ∀ i ∈ s, Enabled label store (claim i))
    (picked : t ∈ (claims label claim).search s ∅)
    (xs : List α) (distinct : xs.Nodup) (used : xs.toFinset = t) :
    Executable label store (xs.map claim) ∧
    fireList store (xs.map claim) = fire store (effectOf (xs.map claim)) := by
  obtain ⟨sub, all, -⟩ := (maximal_claims label claim ready).mp picked
  have runs := all xs distinct used.subset
  refine ⟨runs, fireList_eq_fire_effectOf (MatchedAt.of_enabled (label := label) ?_)⟩
  intro c member
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
  exact ready i (sub (used ▸ List.mem_toFinset.mpr hi))

namespace Controls

/-- Two readers, both eligible, competing with a taker of the same copy. -/
def alternatives (i : ℕ) : Commit ℕ ℕ :=
  if i = 0 then Commit.takeOne 8 else Commit.keepOne 8

theorem two_readers :
    {1, 2} ∈ (claims id alternatives).search {0, 1, 2} ∅ := by
  rw [Plan.search_exact]
  simp [Plan.Completes, Plan.Feasible, claims, alternatives, Independent, Clash,
    Spoils, WritesInto]

theorem one_taker :
    {0} ∈ (claims id alternatives).search {0, 1, 2} ∅ := by
  rw [Plan.search_exact]
  simp [Plan.Completes, Plan.Feasible, claims, alternatives, Independent, Clash,
    Spoils, WritesInto]

theorem incompatible :
    {0, 1} ∉ (claims id alternatives).search {0, 1, 2} ∅ := by
  rw [Plan.search_exact]
  intro bad
  have pair := bad.2.1 0 (by simp) 1 (by simp) (by decide)
  simp [claims, alternatives, Independent, Spoils] at pair

theorem unfinished :
    {1} ∉ (claims id alternatives).search {0, 1, 2} ∅ := by
  rw [Plan.search_exact]
  intro bad
  apply bad.2.2 2 (by simp)
  simp [claims, alternatives, Independent, Clash, Spoils, WritesInto]

end Controls

end Mettapedia.Machines.Cursor.JointChoices
