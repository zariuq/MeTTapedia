module

public import Mettapedia.Languages.Lean.Spec.LevelMaxima
public import Mettapedia.Machines.Cursor.KeyedFrontier

/-!
# Keyed antichains of guarded universe summands

The parameter of a nonconstant summand is unbounded on its guard.
Only that parameter can cover it. A constant has no such key: a
guarded variable can already supply the required amount. Thus one may
merge disjoint parameter groups without any comparisons between them,
provided the constants can still see the entire variable frontier.

The frontier is reduced at each connective. In particular the guards
used by an imax can themselves come from a reduced frontier. Its
comparison is complete for all assignments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelFrontier

open Lean4Lean (VLevel)
open LevelMaxima
open Mettapedia.Machines.Cursor

def order : KeyedFrontier.Order Summand Nat where
  key := Summand.base
  covers b a := decide (b.Covers a)
  refl a := decide_eq_true (Summand.Covers.refl a)
  trans h g := decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true g))
  locate := by
    intro b a i h key
    have tall := (of_decide_eq_true h).2
    rw [key] at tall
    exact tall.1

abbrev Frontier := List Summand
abbrev Keeps := order.Reduces

variable {xs ys us vs : Frontier} {a b : Summand}

theorem cover : order.covers b a = true ↔ b.Covers a :=
  decide_eq_true_eq |>.to_iff

theorem witness (h : Keeps xs ys) (inside : a ∈ xs) :
    ∃ b ∈ ys, b.Covers a := by
  obtain ⟨b, hb, ba⟩ := h.total _ inside
  exact ⟨b, hb, cover.mp ba⟩

theorem skip_other_parameters {i : Nat} (key : a.base = some i)
    (past : ∀ b ∈ xs, ∃ j, b.base = some j ∧ j ≠ i) (current : Frontier) :
    order.put a (xs ++ current) = xs ++ order.put a current :=
  order.skip_keys key past current

/-- Raising offsets preserves coverage even when the covered
summand is a constant and the covering one has a variable. -/
theorem raised (h : Keeps xs ys) :
    Keeps (xs.flatMap fun a => [a.raise]) (ys.flatMap fun a => [a.raise]) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp ha
    exact List.mem_flatMap.mpr ⟨b, h.subset hb, mem⟩
  · intro a ha
    obtain ⟨b, hb, mem⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hc, cb⟩ := witness h hb
    rw [List.mem_singleton.mp mem]
    exact ⟨c.raise, List.mem_flatMap.mpr ⟨c, hc, List.mem_singleton_self _⟩,
      cover.mpr cb.raise⟩

def restrictAll (left right : Frontier) : Frontier :=
  right.flatMap fun b => left.flatMap fun a => [a.restrict b.guard]

theorem restricted : a ∈ restrictAll xs us ↔
    ∃ u ∈ us, ∃ x ∈ xs, a = x.restrict u.guard := by
  simp only [restrictAll, List.mem_flatMap, List.mem_singleton]

theorem distribute (l : Keeps xs ys) (r : Keeps us vs) :
    Keeps (restrictAll xs us) (restrictAll ys vs) := by
  constructor
  · intro a ha
    obtain ⟨v, hv, y, hy, eq⟩ := restricted.mp ha
    exact restricted.mpr ⟨v, r.subset hv, y, l.subset hy, eq⟩
  · intro a ha
    obtain ⟨u, hu, x, hx, rfl⟩ := restricted.mp ha
    obtain ⟨v, hv, vu⟩ := witness r hu
    obtain ⟨y, hy, yx⟩ := witness l hx
    exact ⟨_, restricted.mpr ⟨v, hv, y, hy, rfl⟩, cover.mpr (yx.restrict vu.1)⟩

def positive (xs : Frontier) : Bool := xs.any fun a => decide (a.guard = ∅)

/-- A guard that holds everywhere makes every copy of a restricted
summand redundant except the original one. -/
theorem unguarded (pos : positive ys) : Keeps (restrictAll xs ys) xs := by
  obtain ⟨v, hv, empty⟩ := List.any_eq_true.mp pos
  have eg := of_decide_eq_true empty
  constructor
  · intro a ha
    exact restricted.mpr ⟨v, hv, a, ha, by simp [Summand.restrict, eg]⟩
  · intro a ha
    obtain ⟨u, _, x, hx, rfl⟩ := restricted.mp ha
    have h := (Summand.Covers.refl x).restrict (Finset.empty_subset u.guard)
    exact ⟨x, hx, cover.mpr (by simpa [Summand.restrict] using h)⟩

def conditional (xs ys : Frontier) : Frontier :=
  if positive ys then ys ++ xs else ys ++ restrictAll xs ys

theorem distributes (l : Keeps xs ys) (r : Keeps us vs) :
    Keeps (us ++ restrictAll xs us) (conditional ys vs) := by
  rw [conditional]
  split
  · rename_i h
    exact r.append ((distribute l r).thenKeep (unguarded h))
  · exact r.append (distribute l r)

/-- Unlike full expansion followed by pruning once, every recursive
step sees only the retained witnesses. -/
def frontier : VLevel → Frontier
  | .zero => []
  | .param i => [Summand.param i]
  | .succ u => order.reduce ([Summand.one] ++ (frontier u).flatMap fun a => [a.raise])
  | .max u v => order.reduce (frontier u ++ frontier v)
  | .imax u v => order.reduce (conditional (frontier u) (frontier v))

theorem retains (u : VLevel) : Keeps (normal u) (frontier u) := by
  induction u with
  | zero => exact order.unchanged []
  | param i => exact order.unchanged [Summand.param i]
  | succ u ih =>
    exact ((order.unchanged [Summand.one]).append (raised ih)).thenKeep (order.reduce_reduces _)
  | max u v l r => exact (l.append r).thenKeep (order.reduce_reduces _)
  | imax u v l r => exact (distributes l r).thenKeep (order.reduce_reduces _)

theorem irredundant (u : VLevel) : (frontier u).Pairwise order.Apart := by
  cases u with
  | zero => exact .nil
  | param i => simp [frontier]
  | _ => exact order.reduce_apart _

theorem value (u : VLevel) (ls : List Nat) : sup ls (frontier u) = u.eval ls := by
  rw [eval_eq]
  apply Nat.le_antisymm
  · exact sup_le_iff.mpr fun _ h => value_le_sup ((retains u).subset h)
  · refine sup_le_iff.mpr ?_
    intro a ha
    obtain ⟨b, hb, ba⟩ := witness (retains u) ha
    exact (ba.value_le (normal_valid u b ((retains u).subset hb)) ls).trans (value_le_sup hb)

def atMost (u v : VLevel) := order.below (frontier u) (frontier v)

theorem atMost_iff (u v : VLevel) : atMost u v ↔ u ≤ v := by
  rw [atMost, (retains u).compare (retains v)]
  simp only [cover, le_iff]

theorem equality (u v : VLevel) : u ≈ v ↔ atMost u v ∧ atMost v u := by
  rw [atMost_iff, atMost_iff, VLevel.le_antisymm_iff]


theorem guard_test (u : VLevel) : positive (frontier u) ↔ 0 < u.eval [] := by
  rw [← value u [], positive, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, always⟩
    have empty := of_decide_eq_true always
    have valid := normal_valid u a ((retains u).subset ha)
    exact lt_of_lt_of_le ((Summand.value_pos valid).mpr (by simp [Summand.Active, empty]))
      (value_le_sup ha)
  · intro nonzero
    obtain ⟨a, ha, pos⟩ := (le_sup_iff (ls := []) (n := 1) Nat.one_pos).mp nonzero
    have valid := normal_valid u a ((retains u).subset ha)
    have active := (Summand.value_pos valid).mp pos
    refine ⟨a, ha, decide_eq_true ?_⟩
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have := active i hi
    simp [List.getD] at this

theorem always (u : VLevel) : positive (frontier u) ↔ ∀ ls, 0 < u.eval ls := by
  constructor
  · intro yes ls
    obtain ⟨a, ha, test⟩ := List.any_eq_true.mp yes
    have valid := normal_valid u a ((retains u).subset ha)
    have empty := of_decide_eq_true test
    rw [← value]
    exact lt_of_lt_of_le ((Summand.value_pos valid).mpr (by simp [Summand.Active, empty]))
      (value_le_sup ha)
  · exact fun h => (guard_test u).mpr (h [])

/-- To ask only about positivity, no guarded maximum need be built.
With parameters off the observation is universal, with them on it
is existential. The first input of imax never affects either question. -/
def sign (params : Bool) : VLevel → Bool
  | .zero => false
  | .param _ => params
  | .succ _ => true
  | .max u v => sign params u || sign params v
  | .imax _ v => sign params v

theorem imax_positive (u v : VLevel) (ls : List Nat) :
    0 < (VLevel.imax u v).eval ls ↔ 0 < v.eval ls := by
  have eq := size_imax u v ls
  unfold size at eq
  rw [eq]
  split <;> omega

theorem sign_off (u : VLevel) : sign false u ↔ positive (frontier u) := by
  rw [guard_test]
  induction u with
  | zero => simp [sign, VLevel.eval]
  | param n => simp [sign, VLevel.eval, List.getD]
  | succ u => simp [sign, VLevel.eval]
  | max u v l r => simp [sign, VLevel.eval, l, r, lt_max_iff]
  | imax u v _ r => exact r.trans (imax_positive u v []).symm

theorem sign_on (u : VLevel) : sign true u ↔ ∃ ls, 0 < u.eval ls := by
  induction u with
  | zero => simp [sign, VLevel.eval]
  | param n =>
    refine ⟨fun _ => ⟨List.replicate (n+1) 1, ?_⟩, fun _ => rfl⟩
    simp [VLevel.eval, List.getD]
  | succ u => exact ⟨fun _ => ⟨[], Nat.succ_pos _⟩, fun _ => rfl⟩
  | max u v l r => simp [sign, VLevel.eval, l, r, lt_max_iff, exists_or]
  | imax u v _ r => simp only [sign, imax_positive, r]

/-- The extra constant in the successor rule can be omitted exactly
when the original level is positive at the all-zero assignment. -/
theorem one_covered (u : VLevel) :
    (∃ a ∈ frontier u, a.raise.Covers Summand.one) ↔ sign false u := by
  rw [sign_off, positive, List.any_eq_true]
  constructor
  · rintro ⟨a, ha, covers⟩
    exact ⟨a, ha, decide_eq_true (Finset.subset_empty.mp covers.1)⟩
  · rintro ⟨a, ha, test⟩
    refine ⟨a, ha, ?_⟩
    have empty := of_decide_eq_true test
    cases a with
    | mk guard base n =>
      cases base <;> simp [Summand.Covers, Summand.raise, Summand.one, Summand.least] at empty ⊢ <;>
        simp [empty]

/-- Two aliases of a summand must not affect the truth of a query. -/
theorem repeated (u : VLevel) : atMost (.max u u) u := by
  rw [atMost_iff, le_iff]
  intro a ha
  have inside : a ∈ normal u := by simpa [normal] using ha
  exact ⟨a, inside, Summand.Covers.refl _⟩

namespace Controls

/-- A constant has no preferred parameter. A parameter on an active
guard supplies its first unit, even with no explicit offset. -/
theorem cross_group :
    let a := Summand.one.restrict {7}
    order.below [a] [Summand.param 7] = true ∧
    order.below [a] [Summand.param 8] = false ∧
    order.below [Summand.one] [Summand.param 7] = false := by
  decide

theorem imax_zero :
    let u := VLevel.imax (.succ .zero) (.param 0)
    sign true u ∧ ¬ sign false u ∧ ¬ atMost (.succ .zero) u := by
  refine ⟨rfl, by decide, ?_⟩
  rw [atMost_iff, le_iff]
  simp [normal, Summand.Covers, Summand.param, Summand.one, Summand.restrict]

end Controls

end Mettapedia.Languages.Lean.Spec.LevelFrontier
