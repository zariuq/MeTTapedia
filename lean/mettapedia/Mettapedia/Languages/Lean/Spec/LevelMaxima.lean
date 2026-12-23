module

import all Lean.Level
public import Lean4Lean.Theory.VLevel
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort

/-!
# Universe levels as maxima of guarded summands

A universe level is a maximum of finitely many summands. A summand is a parameter, or nothing, with a
number added to it. It has a **guard**, a set of parameters, and counts only while all of them are
positive; the empty maximum is zero. Guards express `imax u v`, which is zero when `v` is zero and
`max u v` otherwise: the summands of `v`, and each summand of `u` restricted to the guard of a summand
of `v`. So one normal form covers all the cases in which some parameters are zero, and none of them has
to be listed (`eval_eq`).

**The order of levels is read off the normal forms** (`le_iff`): `u ≤ v` for every assignment exactly
when each summand of `u` is covered by a single summand of `v`, one that counts whenever it does and is
then at least as large. A maximum of summands cannot cover a summand jointly (`exists_covers`): give one
to the parameters in its guard, zero to all others, and to its own parameter a number beyond every
offset in the maximum. Then only a summand with the same parameter keeps up.

The criterion holds for any two finite maxima (`sup_le_sup_iff`), so summands that others cover may be
left out without changing an answer (`sup_erase`).

The normal form can be exponentially longer than the level. When each `cᵢ` is a maximum of parameters,
`imax (… (imax 2 c₁) …) cₙ` has a summand `2` for every way of choosing one parameter from each `cᵢ`. Some
such growth has to be expected, because unsatisfiability of propositional formulas reduces to the order of
levels in linear size (`le_iff_unsat` and `size_big` in `Lean4Lean.Theory.LevelSat`).

Controls: `imax 1 p` is `p`; `max p q` is not below `imax p q`, which is zero at `q = 0`; and no summand
of `p` covers `p + 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelMaxima

open Lean4Lean (VLevel)

/-! ## Summands -/

/-- A summand of a level: a parameter, or nothing, with a number added to it. It counts only while every
parameter in its guard is positive. -/
@[ext] structure Summand where
  guard : Finset ℕ
  base : Option ℕ
  offset : ℕ
  deriving DecidableEq

namespace Summand

/-- The parameters in the guard are all positive. -/
def Active (ls : List ℕ) (a : Summand) : Prop := ∀ i ∈ a.guard, 0 < ls.getD i 0

instance (ls : List ℕ) (a : Summand) : Decidable (a.Active ls) := Finset.decidableDforallFinset

/-- The value of a summand, which is zero when the summand does not count. -/
def value (ls : List ℕ) (a : Summand) : ℕ :=
  if a.Active ls then a.base.elim 0 (ls.getD · 0) + a.offset else 0

/-- The guard contains the summand's own parameter, and a constant is positive. Then a summand is
positive whenever it counts. -/
def Valid (a : Summand) : Prop :=
  match a.base with
  | none => 0 < a.offset
  | some i => i ∈ a.guard

/-- The least value of a summand that counts. -/
def least (a : Summand) : ℕ :=
  match a.base with
  | none => a.offset
  | some _ => a.offset + 1

/-- `b.Covers a`: `b` counts whenever `a` does, and is then at least as large. A constant needs a lower
bound; a parameter is unbounded, so it needs the same parameter. -/
def Covers (b a : Summand) : Prop :=
  b.guard ⊆ a.guard ∧
    match a.base with
    | none => a.offset ≤ b.least
    | some _ => b.base = a.base ∧ a.offset ≤ b.offset

instance (b a : Summand) : Decidable (b.Covers a) := by
  unfold Covers
  cases a.base <;> exact inferInstance

/-- The parameter `i`. -/
def param (i : ℕ) : Summand := ⟨{i}, some i, 0⟩

/-- The constant one. -/
def one : Summand := ⟨∅, none, 1⟩

/-- One more, whenever the summand counts. -/
def raise (a : Summand) : Summand := { a with offset := a.offset + 1 }

/-- The summand, counting only while the given parameters are positive too. -/
def restrict (a : Summand) (guard : Finset ℕ) : Summand := { a with guard := a.guard ∪ guard }

theorem param_valid (i : ℕ) : (param i).Valid := Finset.mem_singleton_self i

theorem one_valid : one.Valid := Nat.one_pos

theorem Valid.raise {a : Summand} (valid : a.Valid) : a.raise.Valid := by
  obtain ⟨guard, _ | i, offset⟩ := a
  · exact Nat.succ_pos _
  · exact valid

theorem Valid.restrict {a : Summand} (valid : a.Valid) (guard : Finset ℕ) : (a.restrict guard).Valid := by
  obtain ⟨own, _ | i, offset⟩ := a
  · exact valid
  · exact Finset.mem_union_left _ valid

theorem value_of_active {ls : List ℕ} {a : Summand} (active : a.Active ls) :
    a.value ls = a.base.elim 0 (ls.getD · 0) + a.offset := by
  simp [value, active]

theorem value_of_inactive {ls : List ℕ} {a : Summand} (inactive : ¬ a.Active ls) : a.value ls = 0 := by
  simp [value, inactive]

/-- A summand that counts is at least its least value. -/
theorem least_le_value {ls : List ℕ} {a : Summand} (valid : a.Valid) (active : a.Active ls) :
    a.least ≤ a.value ls := by
  rw [value_of_active active]
  obtain ⟨guard, _ | i, offset⟩ := a
  · simp [least]
  · have positive := active i valid
    simp only [least, Option.elim_some]
    omega

theorem least_pos {a : Summand} (valid : a.Valid) : 0 < a.least := by
  obtain ⟨guard, _ | i, offset⟩ := a
  · exact valid
  · exact Nat.succ_pos _

theorem value_pos {ls : List ℕ} {a : Summand} (valid : a.Valid) : 0 < a.value ls ↔ a.Active ls := by
  constructor
  · intro positive
    by_contra inactive
    rw [value_of_inactive inactive] at positive
    exact absurd positive (lt_irrefl 0)
  · exact fun active => (least_pos valid).trans_le (least_le_value valid active)

/-- A summand that covers another is at least as large under every assignment. -/
theorem Covers.value_le {b a : Summand} (covers : b.Covers a) (valid : b.Valid) (ls : List ℕ) :
    a.value ls ≤ b.value ls := by
  by_cases active : a.Active ls
  · have bActive : b.Active ls := fun i member => active i (covers.1 member)
    obtain ⟨guard, base, offset⟩ := a
    cases base with
    | none =>
      rw [value_of_active active]
      simpa using covers.2.trans (least_le_value valid bActive)
    | some i =>
      rw [value_of_active active, value_of_active bActive, covers.2.1]
      exact Nat.add_le_add_left covers.2.2 _
  · rw [value_of_inactive active]
    exact Nat.zero_le _

theorem Covers.refl (a : Summand) : a.Covers a := by
  obtain ⟨guard, _ | i, offset⟩ := a
  · exact ⟨Finset.Subset.refl _, le_refl _⟩
  · exact ⟨Finset.Subset.refl _, rfl, le_refl _⟩

theorem Covers.trans {a b c : Summand} (first : c.Covers b) (second : b.Covers a) : c.Covers a := by
  obtain ⟨aGuard, aBase, aOffset⟩ := a
  obtain ⟨bGuard, bBase, bOffset⟩ := b
  obtain ⟨cGuard, cBase, cOffset⟩ := c
  obtain ⟨firstGuard, first⟩ := first
  obtain ⟨secondGuard, second⟩ := second
  refine ⟨firstGuard.trans secondGuard, ?_⟩
  cases aBase with
  | none =>
    cases bBase with
    | none => exact le_trans second first
    | some j =>
      obtain ⟨same, first⟩ := first
      dsimp only at same first
      subst same
      exact le_trans second (Nat.succ_le_succ first)
  | some i =>
    obtain ⟨same, second⟩ := second
    dsimp only at same
    subst same
    exact ⟨first.1, le_trans second first.2⟩

theorem Covers.raise {a b : Summand} (covers : b.Covers a) : b.raise.Covers a.raise := by
  obtain ⟨aGuard, _ | i, aOffset⟩ := a
  · obtain ⟨bGuard, _ | j, bOffset⟩ := b
    · exact ⟨covers.1, Nat.succ_le_succ covers.2⟩
    · exact ⟨covers.1, Nat.succ_le_succ covers.2⟩
  · exact ⟨covers.1, covers.2.1, Nat.succ_le_succ covers.2.2⟩

theorem Covers.restrict {a b : Summand} (covers : b.Covers a) {small large : Finset ℕ} (guards : small ⊆ large) :
    (b.restrict small).Covers (a.restrict large) := by
  obtain ⟨aGuard, _ | i, aOffset⟩ := a
  · obtain ⟨bGuard, _ | j, bOffset⟩ := b
    · exact ⟨Finset.union_subset_union covers.1 guards, covers.2⟩
    · exact ⟨Finset.union_subset_union covers.1 guards, covers.2⟩
  · exact ⟨Finset.union_subset_union covers.1 guards, covers.2⟩

/-! ### An assignment at which a summand stands alone -/

/-- One for the parameters in the guard of `a`, zero for the others, and `n` for the parameter of `a`. -/
def point (a : Summand) (n : ℕ) : List ℕ :=
  (List.range (a.guard.sup id + 1)).map fun i =>
    if i ∈ a.guard then if a.base = some i then n else 1 else 0

theorem point_getD (a : Summand) (n i : ℕ) :
    (a.point n).getD i 0 = if i ∈ a.guard then if a.base = some i then n else 1 else 0 := by
  by_cases inside : i < a.guard.sup id + 1
  · simp [point, List.getD_eq_getElem?_getD, inside]
  · have outside : i ∉ a.guard := fun member =>
      inside (Nat.lt_succ_of_le (Finset.le_sup (f := id) member))
    simp [point, List.getD_eq_getElem?_getD, inside, outside]

/-- At that assignment exactly the summands with a smaller guard count. -/
theorem active_point {a b : Summand} {n : ℕ} (positive : 0 < n) :
    b.Active (a.point n) ↔ b.guard ⊆ a.guard := by
  constructor
  · intro active i member
    have here := active i member
    rw [point_getD] at here
    by_contra outside
    simp [outside] at here
  · intro smaller i member
    rw [point_getD, ite_eq_left (smaller member)]
    split
    · exact positive
    · exact Nat.one_pos

end Summand

/-! ## Finite maxima -/

/-- The maximum of finitely many summands, zero if none counts. -/
def sup (ls : List ℕ) (summands : List Summand) : ℕ :=
  summands.foldr (fun a rest => max (a.value ls) rest) 0

@[simp] theorem sup_nil (ls : List ℕ) : sup ls [] = 0 := rfl

@[simp] theorem sup_cons (ls : List ℕ) (a : Summand) (rest : List Summand) :
    sup ls (a :: rest) = max (a.value ls) (sup ls rest) := rfl

theorem sup_append (ls : List ℕ) (first second : List Summand) :
    sup ls (first ++ second) = max (sup ls first) (sup ls second) := by
  induction first with
  | nil => simp
  | cons a rest ih => simp [ih, max_assoc]

theorem sup_le_iff {ls : List ℕ} {summands : List Summand} {n : ℕ} :
    sup ls summands ≤ n ↔ ∀ a ∈ summands, a.value ls ≤ n := by
  induction summands with
  | nil => simp
  | cons a rest ih => simp [ih]

theorem value_le_sup {ls : List ℕ} {summands : List Summand} {a : Summand} (member : a ∈ summands) :
    a.value ls ≤ sup ls summands :=
  sup_le_iff.mp (le_refl _) a member

/-- A positive number is below a maximum exactly when it is below one of the summands. -/
theorem le_sup_iff {ls : List ℕ} {summands : List Summand} {n : ℕ} (positive : 0 < n) :
    n ≤ sup ls summands ↔ ∃ a ∈ summands, n ≤ a.value ls := by
  induction summands with
  | nil => simp only [sup_nil, List.not_mem_nil, false_and, exists_false, iff_false]; omega
  | cons a rest ih => simp [ih]

/-- **A maximum covers no summand jointly**: if a summand is below a finite maximum under every
assignment, one summand of the maximum covers it. -/
theorem exists_covers {a : Summand} (valid : a.Valid) {summands : List Summand}
    (below : ∀ ls, a.value ls ≤ sup ls summands) : ∃ b ∈ summands, b.Covers a := by
  let n := summands.foldr (fun b rest => max b.offset rest) 0 + 2
  have bound : ∀ b ∈ summands, b.offset + 2 ≤ n := by
    intro b member
    refine Nat.add_le_add_right ?_ 2
    clear below n
    induction summands with
    | nil => cases member
    | cons c rest ih =>
      rcases List.mem_cons.mp member with rfl | later
      · exact le_max_left _ _
      · exact (ih later).trans (le_max_right _ _)
  have positive : 0 < n := Nat.succ_pos _
  have active : a.Active (a.point n) := (Summand.active_point positive).mpr (Finset.Subset.refl _)
  have aPositive := (Summand.value_pos valid).mpr active
  obtain ⟨b, member, large⟩ := (le_sup_iff aPositive).mp (below (a.point n))
  have bActive : b.Active (a.point n) := by
    by_contra inactive
    rw [Summand.value_of_inactive inactive] at large
    omega
  have smaller := (Summand.active_point positive).mp bActive
  refine ⟨b, member, smaller, ?_⟩
  have offsets := bound b member
  rw [Summand.value_of_active active, Summand.value_of_active bActive] at large
  obtain ⟨aGuard, aBase, aOffset⟩ := a
  obtain ⟨bGuard, bBase, bOffset⟩ := b
  dsimp only at offsets large
  cases aBase with
  | none =>
    cases bBase with
    | none => simpa [Summand.least] using large
    | some j =>
      simp only [Option.elim_none, Option.elim_some, Summand.point_getD, reduceCtorEq, ite_false] at large
      simp only [Summand.least]
      split at large <;> omega
  | some i =>
    have own : i ∈ aGuard := valid
    simp only [Option.elim_some, Summand.point_getD, own, ite_true] at large
    cases bBase with
    | none => simp only [Option.elim_none] at large; omega
    | some j =>
      simp only [Option.elim_some, Option.some.injEq] at large
      by_cases same : i = j
      · subst same
        simp only [own, ite_true] at large
        exact ⟨rfl, show aOffset ≤ bOffset by omega⟩
      · simp only [same, ite_false] at large
        split at large <;> omega

/-- **The order of finite maxima**: one is below another under every assignment exactly when each of its
summands is covered by a summand of the other. -/
theorem sup_le_sup_iff {first second : List Summand} (firstValid : ∀ a ∈ first, a.Valid)
    (secondValid : ∀ b ∈ second, b.Valid) :
    (∀ ls, sup ls first ≤ sup ls second) ↔ ∀ a ∈ first, ∃ b ∈ second, b.Covers a := by
  constructor
  · exact fun below a member =>
      exists_covers (firstValid a member) fun ls => (value_le_sup member).trans (below ls)
  · intro covered ls
    refine sup_le_iff.mpr fun a member => ?_
    obtain ⟨b, inside, covers⟩ := covered a member
    exact (covers.value_le (secondValid b inside) ls).trans (value_le_sup inside)

/-- A summand that another one covers can be left out. -/
theorem sup_erase {a b : Summand} {rest : List Summand} (valid : b.Valid) (member : b ∈ rest)
    (covers : b.Covers a) (ls : List ℕ) : sup ls (a :: rest) = sup ls rest :=
  max_eq_right ((covers.value_le valid ls).trans (value_le_sup member))

/-! ## The normal form of a level -/

/-- The summands of a level. -/
def normal : VLevel → List Summand
  | .zero => []
  | .param i => [Summand.param i]
  | .succ u => [Summand.one] ++ (normal u).flatMap fun a => [a.raise]
  | .max u v => normal u ++ normal v
  | .imax u v =>
    normal v ++ (normal v).flatMap fun b => (normal u).flatMap fun a => [a.restrict b.guard]

theorem normal_valid : ∀ (u : VLevel), ∀ a ∈ normal u, a.Valid
  | .zero, _, member => by cases member
  | .param i, a, member => by
    rw [List.mem_singleton.mp member]
    exact Summand.param_valid i
  | .succ u, a, member => by
    simp only [normal, List.singleton_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | ⟨b, inside, rfl⟩
    · exact Summand.one_valid
    · exact (normal_valid u b inside).raise
  | .max u v, a, member => by
    rcases List.mem_append.mp member with left | right
    · exact normal_valid u a left
    · exact normal_valid v a right
  | .imax u v, a, member => by
    simp only [normal, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with right | ⟨b, _, c, inside, rfl⟩
    · exact normal_valid v a right
    · exact (normal_valid u c inside).restrict _

theorem sup_raise (ls : List ℕ) (summands : List Summand) :
    max 1 (sup ls (summands.flatMap fun a => [a.raise])) = sup ls summands + 1 := by
  induction summands with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.singleton_append, sup_cons]
    have raised : a.raise.value ls = if a.Active ls then a.value ls + 1 else 0 := by
      by_cases active : a.Active ls
      · rw [ite_eq_left active, Summand.value_of_active active, Summand.value_of_active (a := a.raise) active]
        rfl
      · rw [ite_eq_right active, Summand.value_of_inactive (a := a.raise) active]
    rw [raised]
    by_cases active : a.Active ls
    · rw [ite_eq_left active]; omega
    · rw [ite_eq_right active, Summand.value_of_inactive active]; omega

/-- Restricting to a guard that holds changes nothing, and to one that fails leaves nothing. -/
theorem value_restrict (ls : List ℕ) (a b : Summand) :
    (a.restrict b.guard).value ls = if b.Active ls then a.value ls else 0 := by
  have both : (a.restrict b.guard).Active ls ↔ a.Active ls ∧ b.Active ls := by
    simp only [Summand.Active, Summand.restrict, Finset.mem_union]
    exact ⟨fun all => ⟨fun i inside => all i (.inl inside), fun i inside => all i (.inr inside)⟩,
      fun ⟨left, right⟩ i inside => inside.elim (left i) (right i)⟩
  by_cases second : b.Active ls
  · by_cases first : a.Active ls
    · rw [ite_eq_left second, Summand.value_of_active (both.mpr ⟨first, second⟩), Summand.value_of_active first]
      rfl
    · rw [ite_eq_left second, Summand.value_of_inactive fun all => first (both.mp all).1,
        Summand.value_of_inactive first]
  · rw [ite_eq_right second, Summand.value_of_inactive fun all => second (both.mp all).2]

/-- **A level is the maximum of its summands**, under every assignment of its parameters. -/
theorem eval_eq (ls : List ℕ) : ∀ u : VLevel, u.eval ls = sup ls (normal u)
  | .zero => rfl
  | .param i => by
    simp only [VLevel.eval, normal, sup_cons, sup_nil, Nat.max_zero]
    by_cases positive : 0 < ls.getD i 0
    · rw [Summand.value_of_active (by simpa [Summand.param, Summand.Active] using positive)]
      rfl
    · rw [Summand.value_of_inactive (by simpa [Summand.param, Summand.Active] using positive)]
      omega
  | .succ u => by
    simp only [VLevel.eval, normal, List.singleton_append, sup_cons, eval_eq ls u]
    rw [← sup_raise ls (normal u)]
    rfl
  | .max u v => by
    simp only [VLevel.eval, normal, sup_append, eval_eq ls u, eval_eq ls v]
  | .imax u v => by
    simp only [VLevel.eval, normal, sup_append, eval_eq ls u, eval_eq ls v, _root_.Lean.Nat.imax]
    have valid := normal_valid v
    by_cases some : ∃ b ∈ normal v, b.Active ls
    · obtain ⟨b, inside, active⟩ := some
      have positive := ((Summand.value_pos (valid b inside)).mpr active).trans_le (value_le_sup inside)
      rw [ite_eq_right (by omega), max_comm]
      congr 1
      refine le_antisymm ?_ ?_
      · refine sup_le_iff.mpr fun a member => ?_
        have here : a.value ls = (a.restrict b.guard).value ls := by rw [value_restrict, ite_eq_left active]
        rw [here]
        exact value_le_sup (List.mem_flatMap.mpr ⟨b, inside, List.mem_flatMap.mpr
          ⟨a, member, List.mem_singleton_self _⟩⟩)
      · refine sup_le_iff.mpr fun c member => ?_
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
        obtain ⟨d, _, a, member, rfl⟩ := member
        rw [value_restrict]
        split
        · exact value_le_sup member
        · exact Nat.zero_le _
    · have none : ∀ b ∈ normal v, ¬ b.Active ls := fun b inside active => some ⟨b, inside, active⟩
      have zero : sup ls (normal v) = 0 := Nat.le_zero.mp <| sup_le_iff.mpr fun b inside => by
        rw [Summand.value_of_inactive (none b inside)]
      rw [ite_eq_left zero, zero]
      refine (Nat.le_zero.mp <| max_le (le_refl 0) <| sup_le_iff.mpr fun c member => ?_).symm
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
      obtain ⟨d, inside, a, _, rfl⟩ := member
      rw [value_restrict, ite_eq_right (none d inside)]

/-! ## The order of levels -/

/-- **The order of levels is read off their normal forms.** -/
theorem le_iff (u v : VLevel) : u ≤ v ↔ ∀ a ∈ normal u, ∃ b ∈ normal v, b.Covers a := by
  rw [← sup_le_sup_iff (normal_valid u) (normal_valid v)]
  exact forall_congr' fun ls => by rw [eval_eq, eval_eq]

/-! ### The summands below a level

The normal form is one finite representation of a level. The level itself determines the set of all
summands below it, and this set obeys the clauses of the normal form. -/

/-- The summands that are below a function of the parameters. -/
def below (size : List ℕ → ℕ) : Set Summand := {a | a.Valid ∧ ∀ ls, a.value ls ≤ size ls}

/-- Below a summand are those that it covers. -/
theorem mem_below_value {a b : Summand} (valid : b.Valid) :
    a ∈ below (fun ls => b.value ls) ↔ a.Valid ∧ b.Covers a := by
  refine and_congr_right fun aValid => ⟨fun small => ?_, fun covers ls => covers.value_le valid ls⟩
  obtain ⟨c, inside, covers⟩ := exists_covers aValid (summands := [b]) fun ls => by simpa using small ls
  rwa [List.mem_singleton.mp inside] at covers

/-- The value of a level as a function of its parameters. -/
def size (u : VLevel) (ls : List ℕ) : ℕ := u.eval ls

theorem size_imax (u v : VLevel) (ls : List ℕ) :
    size (.imax u v) ls = if size v ls = 0 then 0 else max (size u ls) (size v ls) := by
  simp only [size, VLevel.eval, _root_.Lean.Nat.imax]
  rfl

/-- Below a level are the summands that its normal form covers. -/
theorem mem_below {a : Summand} {u : VLevel} :
    a ∈ below (size u) ↔ a.Valid ∧ ∃ b ∈ normal u, b.Covers a := by
  refine and_congr_right fun valid => ⟨fun small => exists_covers valid fun ls =>
    (small ls).trans (eval_eq ls u).le, ?_⟩
  rintro ⟨b, inside, covers⟩ ls
  exact (covers.value_le (normal_valid u b inside) ls).trans ((value_le_sup inside).trans (eval_eq ls u).ge)

theorem normal_below {a : Summand} {u : VLevel} (inside : a ∈ normal u) : a ∈ below (size u) :=
  mem_below.mpr ⟨normal_valid u a inside, a, inside, .refl a⟩

theorem below_zero : below (size .zero) = ∅ := by
  ext a
  simp [mem_below, normal]

theorem below_param (i : ℕ) : below (size (.param i)) = below fun ls => (Summand.param i).value ls := by
  ext a
  simp [mem_below, mem_below_value (Summand.param_valid i), normal]

theorem below_succ (u : VLevel) : below (size (.succ u)) =
    below (fun ls => Summand.one.value ls) ∪ ⋃ a ∈ below (size u), below fun ls => a.raise.value ls := by
  ext c
  simp only [mem_below, normal, List.singleton_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false, Set.mem_union, Set.mem_iUnion, mem_below_value Summand.one_valid]
  constructor
  · rintro ⟨valid, _, rfl | ⟨a, inside, rfl⟩, covers⟩
    · exact .inl ⟨valid, covers⟩
    · exact .inr ⟨a, ⟨normal_valid u a inside, a, inside, .refl a⟩,
        (mem_below_value (normal_valid u a inside).raise).mpr ⟨valid, covers⟩⟩
  · rintro (⟨valid, covers⟩ | ⟨a, ⟨aValid, b, inside, larger⟩, small⟩)
    · exact ⟨valid, _, .inl rfl, covers⟩
    · obtain ⟨valid, covers⟩ := (mem_below_value aValid.raise).mp small
      exact ⟨valid, _, .inr ⟨b, inside, rfl⟩, larger.raise.trans covers⟩

theorem below_max (u v : VLevel) : below (size (.max u v)) = below (size u) ∪ below (size v) := by
  ext c
  simp only [mem_below, normal, List.mem_append, Set.mem_union, ← and_or_left, ← exists_or, or_and_right]

theorem below_imax (u v : VLevel) : below (size (.imax u v)) = below (size v) ∪
    ⋃ b ∈ below (size v), ⋃ a ∈ below (size u), below fun ls => (a.restrict b.guard).value ls := by
  ext c
  simp only [mem_below, normal, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨valid, d, inside | ⟨b, bInside, a, aInside, rfl⟩, covers⟩
    · exact .inl ⟨valid, d, inside, covers⟩
    · exact .inr ⟨b, ⟨normal_valid v b bInside, b, bInside, .refl b⟩, a,
        ⟨normal_valid u a aInside, a, aInside, .refl a⟩,
        (mem_below_value ((normal_valid u a aInside).restrict _)).mpr ⟨valid, covers⟩⟩
  · rintro (⟨valid, d, inside, covers⟩ | ⟨b, ⟨_, b', bInside, bCovers⟩, a, ⟨aValid, a', aInside, aCovers⟩, small⟩)
    · exact ⟨valid, d, .inl inside, covers⟩
    · obtain ⟨valid, covers⟩ := (mem_below_value (aValid.restrict _)).mp small
      exact ⟨valid, _, .inr ⟨b', bInside, a', aInside, rfl⟩, (aCovers.restrict bCovers.1).trans covers⟩

/-- The order of levels, by the summands below them. -/
theorem le_iff_below (u v : VLevel) :
    u ≤ v ↔ ∀ a ∈ below (size u), ∃ b ∈ below (size v), b.Covers a := by
  constructor
  · exact fun smaller a inside => ⟨a, ⟨inside.1, fun ls => (inside.2 ls).trans (smaller ls)⟩, .refl a⟩
  · refine fun covered => (le_iff u v).mpr fun a inside => ?_
    obtain ⟨b, small, covers⟩ := covered a (normal_below inside)
    obtain ⟨_, c, member, larger⟩ := mem_below.mp small
    exact ⟨c, member, larger.trans covers⟩

/-- The decision of `u ≤ v` by comparing summands. -/
def atMost (u v : VLevel) : Bool :=
  (normal u).all fun a => (normal v).any fun b => decide (b.Covers a)

theorem atMost_iff {u v : VLevel} : atMost u v = true ↔ u ≤ v := by
  simp [atMost, le_iff]

/-- Two levels are equal under every assignment when each is at most the other. -/
theorem equiv_iff {u v : VLevel} : u ≈ v ↔ atMost u v = true ∧ atMost v u = true := by
  rw [atMost_iff, atMost_iff, VLevel.le_antisymm_iff]

/-! ## Controls -/

section Controls

/-- `imax 1 p` is `p`. -/
example : VLevel.imax (.succ .zero) (.param 0) ≤ .param 0 ∧
    VLevel.param 0 ≤ .imax (.succ .zero) (.param 0) :=
  ⟨atMost_iff.mp (by decide), atMost_iff.mp (by decide)⟩

/-- `imax` distributes over `max` on the right. -/
example : VLevel.imax (.param 0) (.max (.param 1) (.param 2)) ≤
    .max (.imax (.param 0) (.param 1)) (.imax (.param 0) (.param 2)) :=
  atMost_iff.mp (by decide)

/-- `max p q` is not below `imax p q`: the second is zero at `q = 0`. -/
example : ¬ VLevel.max (.param 0) (.param 1) ≤ .imax (.param 0) (.param 1) :=
  fun below => absurd (atMost_iff.mpr below) (by decide)

/-- `p + 1` is not below `p`. -/
example : ¬ VLevel.succ (.param 0) ≤ .param 0 :=
  fun below => absurd (atMost_iff.mpr below) (by decide)

end Controls

end Mettapedia.Languages.Lean.Spec.LevelMaxima
