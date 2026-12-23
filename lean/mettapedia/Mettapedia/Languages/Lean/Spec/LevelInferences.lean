module

public import Mettapedia.Languages.Lean.Spec.LevelEquality
public import Batteries.Logic
import Mathlib.Tactic.Choose

/-!
# The equality of universe levels, by inferences

A universe level is a natural number that depends on parameters, and two levels are equal when they
have the same value for all values of the parameters (`≈`). `LevelEquality` decides this. Here it is
derived (`Equal`), from what an expert would say about levels:

* the maximum is a join, and zero is its least element;
* the successor keeps joins and is never below its argument;
* `imax l m` is zero when `m` is zero, and `max l m` when `m` is a successor;
* an equation holds when it holds with zero in the place of a parameter and with a successor.

`equal_iff`: this derives exactly the equations that hold for all values. Without the last inference
`imax l l = l` could not be derived. The first two lines alone are the theory of join-semilattices
with an inflationary endomorphism, and they are complete where no `imax` occurs (`flat_complete`).

The parameters are declared: `Equal U` speaks of those below `U`, and a level equals itself only
when its parameters are among them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.LevelInferences

open Lean4Lean VLevel

/-- The level with `n` in the place of the parameter `k`. -/
def put (k : Nat) (n : VLevel) : VLevel → VLevel
  | .zero => .zero
  | .succ l => .succ (put k n l)
  | .max l m => .max (put k n l) (put k n m)
  | .imax l m => .imax (put k n l) (put k n m)
  | .param i => if i = k then n else .param i

/-- **Equal levels, by inferences**, over the parameters below `U`. -/
inductive Equal (U : Nat) : VLevel → VLevel → Prop
  | param {i : Nat} : i < U → Equal U (.param i) (.param i)
  | symm {l m : VLevel} : Equal U l m → Equal U m l
  | trans {l m n : VLevel} : Equal U l m → Equal U m n → Equal U l n
  | zero : Equal U .zero .zero
  | succ {l m : VLevel} : Equal U l m → Equal U (.succ l) (.succ m)
  | max {l m u v : VLevel} : Equal U l m → Equal U u v → Equal U (.max l u) (.max m v)
  | imax {l m u v : VLevel} : Equal U l m → Equal U u v → Equal U (.imax l u) (.imax m v)
  | maxZero {l : VLevel} : Equal U l l → Equal U (.max l .zero) l
  | maxSelf {l : VLevel} : Equal U l l → Equal U (.max l l) l
  | maxSwap {l m : VLevel} : Equal U l l → Equal U m m → Equal U (.max l m) (.max m l)
  | maxRegroup {l m n : VLevel} : Equal U l l → Equal U m m → Equal U n n →
      Equal U (.max (.max l m) n) (.max l (.max m n))
  | succMax {l m : VLevel} : Equal U l l → Equal U m m →
      Equal U (.succ (.max l m)) (.max (.succ l) (.succ m))
  | succAbove {l : VLevel} : Equal U l l → Equal U (.max l (.succ l)) (.succ l)
  | imaxZero {l : VLevel} : Equal U l l → Equal U (.imax l .zero) .zero
  | imaxSucc {l m : VLevel} : Equal U l l → Equal U m m →
      Equal U (.imax l (.succ m)) (.max l (.succ m))
  | cases {l m : VLevel} {k : Nat} : k < U → Equal U (put k .zero l) (put k .zero m) →
      Equal U (put k (.succ (.param k)) l) (put k (.succ (.param k)) m) → Equal U l m

/-! ## Derived equations hold -/

/-- The value of a level depends on the values of the parameters alone. -/
theorem eval_congr {ls ks : List Nat} (same : ∀ i, ls.getD i 0 = ks.getD i 0) :
    ∀ l : VLevel, l.eval ls = l.eval ks
  | .zero => rfl
  | .succ l => congrArg (· + 1) (eval_congr same l)
  | .max l m => congrArg₂ Nat.max (eval_congr same l) (eval_congr same m)
  | .imax l m => congrArg₂ Lean.Nat.imax (eval_congr same l) (eval_congr same m)
  | .param i => same i

theorem eval_put {ls ks : List Nat} {k : Nat} {n : VLevel}
    (changed : ∀ i, ks.getD i 0 = if i = k then n.eval ls else ls.getD i 0) :
    ∀ l : VLevel, (put k n l).eval ls = l.eval ks
  | .zero => rfl
  | .succ l => congrArg (· + 1) (eval_put changed l)
  | .max l m => congrArg₂ Nat.max (eval_put changed l) (eval_put changed m)
  | .imax l m => congrArg₂ Lean.Nat.imax (eval_put changed l) (eval_put changed m)
  | .param i => by
    show (if i = k then n else VLevel.param i).eval ls = ks.getD i 0
    rw [changed i]
    split <;> rfl

/-- An assignment with another value for one parameter. -/
theorem exists_changed (ls : List Nat) (k v : Nat) :
    ∃ ks : List Nat, ∀ i, ks.getD i 0 = if i = k then v else ls.getD i 0 := by
  refine LevelEquality.exists_assignment _ (Max.max ls.length (k + 1)) fun i high => ?_
  have outside : ls.length ≤ i := by omega
  have other : i ≠ k := by omega
  simp [other, List.getD_eq_getElem?_getD, outside]

theorem put_congr {l m : VLevel} (same : l ≈ m) (k : Nat) (n : VLevel) : put k n l ≈ put k n m := by
  refine equiv_def.mpr fun ls => ?_
  obtain ⟨ks, changed⟩ := exists_changed ls k (n.eval ls)
  rw [eval_put changed, eval_put changed]
  exact equiv_def.mp same ks

theorem put_wf {U k : Nat} {n : VLevel} (wfn : n.WF U) : ∀ {l : VLevel}, l.WF U → (put k n l).WF U
  | .zero, _ => trivial
  | .succ l, wf => put_wf (l := l) wfn wf
  | .max _ _, wf => ⟨put_wf wfn wf.1, put_wf wfn wf.2⟩
  | .imax _ _, wf => ⟨put_wf wfn wf.1, put_wf wfn wf.2⟩
  | .param i, wf => by
    show (if i = k then n else VLevel.param i).WF U
    split
    · exact wfn
    · exact wf

theorem wf_of_put {U k : Nat} {n : VLevel} (inside : k < U) :
    ∀ {l : VLevel}, (put k n l).WF U → l.WF U
  | .zero, _ => trivial
  | .succ l, wf => wf_of_put (l := l) inside wf
  | .max _ _, wf => ⟨wf_of_put inside wf.1, wf_of_put inside wf.2⟩
  | .imax _ _, wf => ⟨wf_of_put inside wf.1, wf_of_put inside wf.2⟩
  | .param i, wf => by
    by_cases same : i = k
    · exact same ▸ inside
    · simpa [put, same] using wf

/-- Equal levels are levels over the declared parameters. -/
theorem Equal.wf {U : Nat} {l m : VLevel} (equal : Equal U l m) : l.WF U ∧ m.WF U := by
  induction equal with
  | param inside => exact ⟨inside, inside⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ first second => exact ⟨first.1, second.2⟩
  | zero => exact ⟨trivial, trivial⟩
  | succ _ ih => exact ih
  | max _ _ first second => exact ⟨⟨first.1, second.1⟩, first.2, second.2⟩
  | imax _ _ first second => exact ⟨⟨first.1, second.1⟩, first.2, second.2⟩
  | maxZero _ ih => exact ⟨⟨ih.1, trivial⟩, ih.1⟩
  | maxSelf _ ih => exact ⟨ih, ih.1⟩
  | maxSwap _ _ first second => exact ⟨⟨first.1, second.1⟩, second.1, first.1⟩
  | maxRegroup _ _ _ first second third =>
    exact ⟨⟨⟨first.1, second.1⟩, third.1⟩, first.1, second.1, third.1⟩
  | succMax _ _ first second => exact ⟨⟨first.1, second.1⟩, first.1, second.1⟩
  | succAbove _ ih => exact ⟨ih, ih.1⟩
  | imaxZero _ ih => exact ⟨⟨ih.1, trivial⟩, trivial⟩
  | imaxSucc _ _ first second => exact ⟨⟨first.1, second.1⟩, first.1, second.1⟩
  | cases inside _ _ ih _ => exact ⟨wf_of_put inside ih.1, wf_of_put inside ih.2⟩

/-- **Derived equations hold for all values of the parameters.** -/
theorem Equal.holds {U : Nat} {l m : VLevel} (equal : Equal U l m) : l ≈ m := by
  induction equal with
  | param _ => exact equiv_def.mpr fun _ => rfl
  | symm _ ih => exact equiv_def.mpr fun ls => (equiv_def.mp ih ls).symm
  | trans _ _ first second =>
    exact equiv_def.mpr fun ls => (equiv_def.mp first ls).trans (equiv_def.mp second ls)
  | zero => exact equiv_def.mpr fun _ => rfl
  | succ _ ih => exact succ_congr ih
  | max _ _ first second => exact max_congr first second
  | imax _ _ first second => exact imax_congr first second
  | maxZero _ _ => exact equiv_def.mpr fun ls => Nat.max_eq_left (Nat.zero_le _)
  | maxSelf _ _ => exact VLevel.max_self
  | maxSwap _ _ _ _ => exact max_comm
  | maxRegroup _ _ _ _ _ _ => exact equiv_def.mpr fun ls => Nat.max_assoc _ _ _
  | succMax _ _ _ _ => exact equiv_def.mpr fun ls => (Nat.succ_max_succ _ _).symm
  | succAbove _ _ => exact equiv_def.mpr fun ls => Nat.max_eq_right (Nat.le_succ _)
  | imaxZero _ _ => exact imax_zero
  | imaxSucc _ _ _ _ => exact IsNeverZero.imax_eq_max fun _ => Nat.succ_ne_zero _
  | @cases l m k _ _ _ atZero above =>
    refine equiv_def.mpr fun ls => ?_
    match value : ls.getD k 0 with
    | 0 =>
      have changed : ∀ i, ls.getD i 0 = if i = k then VLevel.zero.eval ls else ls.getD i 0 := by
        intro i
        by_cases same : i = k
        · simpa [same, VLevel.eval] using value
        · simp [same]
      exact ((eval_put changed l).symm.trans (equiv_def.mp atZero ls)).trans (eval_put changed m)
    | v + 1 =>
      obtain ⟨ks, changed⟩ := exists_changed ls k v
      have back : ∀ i,
          ls.getD i 0 = if i = k then (VLevel.succ (.param k)).eval ks else ks.getD i 0 := by
        intro i
        by_cases same : i = k
        · have here : ks.getD k 0 = v := by simpa using changed k
          simp only [same, ↓reduceIte]
          exact value.trans (congrArg (· + 1) here.symm)
        · simpa [same] using (changed i).symm
      exact ((eval_put back l).symm.trans (equiv_def.mp above ks)).trans (eval_put back m)

/-- A level over the declared parameters equals itself. -/
theorem refl {U : Nat} : ∀ {l : VLevel}, l.WF U → Equal U l l
  | .zero, _ => .zero
  | .succ l, wf => .succ (refl (l := l) wf)
  | .max _ _, wf => .max (refl wf.1) (refl wf.2)
  | .imax _ _, wf => .imax (refl wf.1) (refl wf.2)
  | .param _, wf => .param wf

/-! ## The order -/

/-- One level is below another when their maximum is the other. -/
def Below (U : Nat) (l m : VLevel) : Prop := Equal U (.max l m) m

section Order

variable {U : Nat} {l m n : VLevel}

theorem Below.left (below : Below U l m) : l.WF U := below.wf.1.1

theorem Below.right (below : Below U l m) : m.WF U := below.wf.2

theorem below_refl (wf : l.WF U) : Below U l l := Equal.maxSelf (refl wf)

theorem Below.trans (first : Below U l m) (second : Below U m n) : Below U l n :=
  have l' := refl first.left
  have m' := refl first.right
  have n' := refl second.right
  Equal.trans (.max l' (.symm second))
    (.trans (.symm (.maxRegroup l' m' n')) (.trans (.max first n') second))

theorem zero_below (wf : m.WF U) : Below U .zero m :=
  Equal.trans (.maxSwap .zero (refl wf)) (.maxZero (refl wf))

theorem max_below (first : Below U l n) (second : Below U m n) : Below U (.max l m) n :=
  Equal.trans (.maxRegroup (refl first.left) (refl second.left) (refl first.right))
    (.trans (.max (refl first.left) second) first)

theorem below_max_left (first : l.WF U) (second : m.WF U) : Below U l (.max l m) :=
  Equal.trans (.symm (.maxRegroup (refl first) (refl first) (refl second)))
    (.max (.maxSelf (refl first)) (refl second))

theorem below_of_equal (equal : Equal U l m) : Below U l m :=
  Equal.trans (.max equal (refl equal.wf.2)) (.maxSelf (refl equal.wf.2))

theorem below_max_right (first : l.WF U) (second : m.WF U) : Below U m (.max l m) :=
  (below_max_left second first).trans (below_of_equal (.maxSwap (refl second) (refl first)))

theorem Below.succ (below : Below U l m) : Below U (.succ l) (.succ m) :=
  Equal.trans (.symm (.succMax (refl below.left) (refl below.right))) (.succ below)

theorem Below.antisymm (first : Below U l m) (second : Below U m l) : Equal U l m :=
  .trans (.symm second) (.trans (.maxSwap (refl first.right) (refl first.left)) first)

end Order

/-! ## Levels without `imax` -/

/-- No `imax` occurs. -/
def Flat : VLevel → Prop
  | .zero => True
  | .succ l => Flat l
  | .max l m => Flat l ∧ Flat m
  | .imax _ _ => False
  | .param _ => True

/-- The level raised `k` times. -/
def up : Nat → VLevel → VLevel
  | 0, l => l
  | k + 1, l => .succ (up k l)

theorem up_succ (l : VLevel) : ∀ k : Nat, up k (.succ l) = up (k + 1) l
  | 0 => rfl
  | k + 1 => congrArg VLevel.succ (up_succ l k)

theorem eval_up (ls : List Nat) (l : VLevel) : ∀ k : Nat, (up k l).eval ls = l.eval ls + k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (eval_up ls l k)

theorem up_wf {U : Nat} {l : VLevel} (wf : l.WF U) : ∀ k : Nat, (up k l).WF U
  | 0 => wf
  | k + 1 => up_wf wf k

theorem up_below_up {U : Nat} {l : VLevel} (wf : l.WF U) :
    ∀ {j k : Nat}, j ≤ k → Below U (up j l) (up k l)
  | j, 0, less => by
    obtain rfl : j = 0 := Nat.le_zero.mp less
    exact below_refl wf
  | j, k + 1, less => by
    by_cases same : j = k + 1
    · exact same ▸ below_refl (up_wf wf _)
    · exact (up_below_up wf (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne less same))).trans
        (Equal.succAbove (refl (up_wf wf k)))

theorem up_max {U : Nat} {l m : VLevel} (first : l.WF U) (second : m.WF U) :
    ∀ k : Nat, Equal U (up k (.max l m)) (.max (up k l) (up k m))
  | 0 => refl (l := .max l m) ⟨first, second⟩
  | k + 1 => .trans (.succ (up_max first second k))
      (.succMax (refl (up_wf first k)) (refl (up_wf second k)))

/-- A number is below a level without `imax` when it is at most its least value. -/
theorem number_below {U : Nat} : ∀ {m : VLevel}, Flat m → m.WF U → ∀ {k : Nat}, k ≤ m.eval [] →
    Below U (up k .zero) m
  | .zero, _, wf, k, less => by
    obtain rfl : k = 0 := Nat.le_zero.mp less
    exact zero_below wf
  | .succ m, _, wf, 0, _ => zero_below (m := .succ m) wf
  | .succ m, flat, wf, k + 1, less =>
    (number_below (m := m) flat wf (Nat.le_of_succ_le_succ less)).succ
  | .max a b, flat, wf, k, less => by
    rcases Nat.le_total (a.eval []) (b.eval []) with order | order
    · have value : (VLevel.max a b).eval [] = b.eval [] := Nat.max_eq_right order
      exact (number_below flat.2 wf.2 (value ▸ less)).trans (below_max_right wf.1 wf.2)
    · have value : (VLevel.max a b).eval [] = a.eval [] := Nat.max_eq_left order
      exact (number_below flat.1 wf.1 (value ▸ less)).trans (below_max_left wf.1 wf.2)
  | .param i, _, wf, k, less => by
    have none : (VLevel.param i).eval [] = 0 := by simp [VLevel.eval]
    obtain rfl : k = 0 := Nat.le_zero.mp (none ▸ less)
    exact zero_below wf

/-- The value of a level as one parameter `i` grows and the others are zero: a number `c`, or the
maximum of `c` and `N + j`. In the second case the parameter raised `j` times is below the level. -/
theorem exists_growth {U i : Nat} {at_ : Nat → List Nat}
    (value : ∀ N j, (at_ N).getD j 0 = if j = i then N else 0) :
    ∀ {m : VLevel}, Flat m → m.WF U →
      (∃ c, ∀ N, m.eval (at_ N) = c) ∨
      ∃ c j, (∀ N, m.eval (at_ N) = Max.max c (N + j)) ∧ Below U (up j (.param i)) m
  | .zero, _, _ => .inl ⟨0, fun _ => rfl⟩
  | .succ m, flat, wf => by
    rcases exists_growth value (m := m) flat wf with ⟨c, constant⟩ | ⟨c, j, grows, below⟩
    · exact .inl ⟨c + 1, fun N => congrArg (· + 1) (constant N)⟩
    · refine .inr ⟨c + 1, j + 1, fun N => ?_, below.succ⟩
      show m.eval (at_ N) + 1 = _
      rw [grows N]
      omega
  | .max a b, flat, wf => by
    have both (N : Nat) :
        (VLevel.max a b).eval (at_ N) = Max.max (a.eval (at_ N)) (b.eval (at_ N)) := rfl
    rcases exists_growth value flat.1 wf.1 with ⟨c, constant⟩ | ⟨c, j, grows, below⟩ <;>
      rcases exists_growth value flat.2 wf.2 with ⟨c', constant'⟩ | ⟨c', j', grows', below'⟩
    · exact .inl ⟨Max.max c c', fun N => by rw [both, constant, constant']⟩
    · exact .inr ⟨Max.max c c', j', fun N => by rw [both, constant, grows']; omega,
        below'.trans (below_max_right wf.1 wf.2)⟩
    · exact .inr ⟨Max.max c c', j, fun N => by rw [both, grows, constant']; omega,
        below.trans (below_max_left wf.1 wf.2)⟩
    · rcases Nat.le_total j j' with order | order
      · exact .inr ⟨Max.max c c', j', fun N => by rw [both, grows, grows']; omega,
          below'.trans (below_max_right wf.1 wf.2)⟩
      · exact .inr ⟨Max.max c c', j, fun N => by rw [both, grows, grows']; omega,
          below.trans (below_max_left wf.1 wf.2)⟩
  | .param k, _, wf => by
    by_cases same : k = i
    · refine .inr ⟨0, 0, fun N => ?_, same ▸ below_refl (l := .param k) wf⟩
      show (at_ N).getD k 0 = _
      rw [value, ite_eq_left same]
      omega
    · exact .inl ⟨0, fun N => (value N k).trans (ite_eq_right same)⟩

/-- **The order of levels without `imax` is derived.** -/
theorem below_of_le {U : Nat} {m : VLevel} (flat : Flat m) (wf : m.WF U) :
    ∀ {l : VLevel}, Flat l → l.WF U → ∀ k : Nat, up k l ≤ m → Below U (up k l) m
  | .zero, _, _, k, less => number_below flat wf (by simpa [eval_up, VLevel.eval] using less [])
  | .succ l, flat', wf', k, less => by
    rw [up_succ] at less ⊢
    exact below_of_le flat wf (l := l) flat' wf' (k + 1) less
  | .max a b, flat', wf', k, less => by
    have split := up_max (U := U) wf'.1 wf'.2 k
    have values (ls : List Nat) := equiv_def.mp split.holds ls
    have whole (ls : List Nat) := Nat.le_trans (Nat.le_of_eq (values ls).symm) (less ls)
    have first := below_of_le flat wf flat'.1 wf'.1 k fun ls =>
      Nat.le_trans (Nat.le_max_left _ _) (whole ls)
    have second := below_of_le flat wf flat'.2 wf'.2 k fun ls =>
      Nat.le_trans (Nat.le_max_right _ _) (whole ls)
    exact (below_of_equal split).trans (max_below first second)
  | .param i, _, wf', k, less => by
    have single (N : Nat) : ∃ ks : List Nat, ∀ j, ks.getD j 0 = if j = i then N else 0 := by
      obtain ⟨ks, changed⟩ := exists_changed [] i N
      exact ⟨ks, fun j => (changed j).trans (by simp)⟩
    choose at_ value using single
    have bound (N : Nat) : N + k ≤ m.eval (at_ N) := by
      have := less (at_ N)
      rw [eval_up] at this
      have here : (VLevel.param i).eval (at_ N) = N := (value N i).trans (ite_eq_left rfl)
      rwa [here] at this
    rcases exists_growth value flat wf with ⟨c, constant⟩ | ⟨c, j, grows, below⟩
    · have := bound (c + 1)
      rw [constant] at this
      omega
    · have := bound (c + 1)
      rw [grows] at this
      exact (up_below_up (l := .param i) wf' (by omega)).trans below

/-- **Without `imax` the laws of the join and of the successor are complete.** -/
theorem flat_complete {U : Nat} {l m : VLevel} (flat : Flat l) (flat' : Flat m) (wf : l.WF U)
    (wf' : m.WF U) (same : l ≈ m) : Equal U l m :=
  (below_of_le flat' wf' flat wf 0 fun ls => Nat.le_of_eq (equiv_def.mp same ls)).antisymm
    (below_of_le flat wf flat' wf' 0 fun ls => Nat.le_of_eq (equiv_def.mp same ls).symm)

/-! ## Cases -/

/-- The parameters outside `S` occur only in `succ (param i)`. -/
def Split (S : Nat → Prop) : VLevel → Prop
  | .zero => True
  | .succ (.param _) => True
  | .succ l => Split S l
  | .max l m => Split S l ∧ Split S m
  | .imax l m => Split S l ∧ Split S m
  | .param i => S i

/-- The level is zero, or the successor of a level without `imax`. -/
def Decided (U : Nat) (l : VLevel) : Prop :=
  Equal U l .zero ∨ ∃ l', Flat l' ∧ Equal U l (.succ l')

theorem Decided.max {U : Nat} {l m : VLevel} (first : Decided U l) (second : Decided U m) :
    Decided U (.max l m) := by
  rcases first with first | ⟨a, flat, first⟩ <;> rcases second with second | ⟨b, flat', second⟩
  · exact .inl (.trans (.max first second) (.maxZero .zero))
  · exact .inr ⟨b, flat', .trans (.max first second) (zero_below second.wf.2)⟩
  · exact .inr ⟨a, flat, .trans (.max first second) (.maxZero (refl first.wf.2))⟩
  · exact .inr ⟨.max a b, ⟨flat, flat'⟩, .trans (.max first second)
      (.symm (.succMax (refl (l := a) first.wf.2) (refl (l := b) second.wf.2)))⟩

/-- When every parameter is a successor, every level is zero or a successor. -/
theorem decided_of_split {U : Nat} : ∀ {l : VLevel}, l.WF U → Split (fun _ => False) l → Decided U l
  | .zero, _, _ => .inl .zero
  | .succ (.param i), wf, _ => .inr ⟨.param i, trivial, refl (l := .succ (.param i)) wf⟩
  | .succ .zero, _, _ => .inr ⟨.zero, trivial, .succ .zero⟩
  | .succ (.succ l), wf, split => successor (decided_of_split (l := .succ l) wf split)
  | .succ (.max a b), wf, split => successor (decided_of_split (l := .max a b) wf split)
  | .succ (.imax a b), wf, split => successor (decided_of_split (l := .imax a b) wf split)
  | .max a b, wf, split => (decided_of_split wf.1 split.1).max (decided_of_split wf.2 split.2)
  | .imax a b, wf, split => by
    rcases decided_of_split wf.2 split.2 with none | ⟨c, flat, some⟩
    · exact .inl (.trans (.imax (refl wf.1) none) (.imaxZero (refl wf.1)))
    · have step : Equal U (.imax a b) (.max a (.succ c)) :=
        .trans (.imax (refl wf.1) some) (.imaxSucc (refl wf.1) (refl (l := c) some.wf.2))
      rcases (decided_of_split wf.1 split.1).max (.inr ⟨c, flat, refl some.wf.2⟩) with
        none | ⟨d, flat', some'⟩
      · exact .inl (.trans step none)
      · exact .inr ⟨d, flat', .trans step some'⟩
where
  successor {l : VLevel} : Decided U l → Decided U (.succ l)
    | .inl void => .inr ⟨.zero, trivial, .succ void⟩
    | .inr ⟨l', flat, above⟩ => .inr ⟨.succ l', flat, .succ above⟩

theorem split_put {S : Nat → Prop} {k : Nat} {n : VLevel} (free : ∀ T : Nat → Prop, Split T n) :
    ∀ {l : VLevel}, Split (fun i => i = k ∨ S i) l → Split S (put k n l)
  | .zero, _ => trivial
  | .succ (.param i), _ => by
    by_cases same : i = k
    · have value : put k n (.succ (.param i)) = .succ n := by simp [put, same]
      rw [value]
      cases n with
      | param j => trivial
      | zero => trivial
      | succ m => exact free S
      | max a b => exact free S
      | imax a b => exact free S
    · have value : put k n (.succ (.param i)) = .succ (.param i) := by simp [put, same]
      rw [value]
      trivial
  | .succ .zero, _ => trivial
  | .succ (.succ l), split => split_put (l := .succ l) free split
  | .succ (.max a b), split => split_put (l := .max a b) free split
  | .succ (.imax a b), split => split_put (l := .imax a b) free split
  | .max _ _, split => ⟨split_put free split.1, split_put free split.2⟩
  | .imax _ _, split => ⟨split_put free split.1, split_put free split.2⟩
  | .param i, split => by
    by_cases same : i = k
    · have value : put k n (.param i) = n := by simp [put, same]
      rw [value]
      exact free S
    · have value : put k n (.param i) = .param i := by simp [put, same]
      rw [value]
      exact split.resolve_left same

/-- Every level is split when no parameter has to be. -/
theorem split_all {S : Nat → Prop} {U : Nat} (all : ∀ i, i < U → S i) :
    ∀ {l : VLevel}, l.WF U → Split S l
  | .zero, _ => trivial
  | .succ (.param _), _ => trivial
  | .succ .zero, _ => trivial
  | .succ (.succ l), wf => split_all (l := .succ l) all wf
  | .succ (.max a b), wf => split_all (l := .max a b) all wf
  | .succ (.imax a b), wf => split_all (l := .imax a b) all wf
  | .max _ _, wf => ⟨split_all all wf.1, split_all all wf.2⟩
  | .imax _ _, wf => ⟨split_all all wf.1, split_all all wf.2⟩
  | .param i, wf => all i wf

theorem split_mono {S T : Nat → Prop} (more : ∀ i, S i → T i) :
    ∀ {l : VLevel}, Split S l → Split T l
  | .zero, _ => trivial
  | .succ (.param _), _ => trivial
  | .succ .zero, _ => trivial
  | .succ (.succ l), split => split_mono (l := .succ l) more split
  | .succ (.max a b), split => split_mono (l := .max a b) more split
  | .succ (.imax a b), split => split_mono (l := .imax a b) more split
  | .max _ _, split => ⟨split_mono more split.1, split_mono more split.2⟩
  | .imax _ _, split => ⟨split_mono more split.1, split_mono more split.2⟩
  | .param i, split => more i split

/-- Equal levels are derived to be equal, by cases on the parameters `ks`. -/
theorem complete_of_split {U : Nat} :
    ∀ (ks : List Nat), (∀ k ∈ ks, k < U) → ∀ {l m : VLevel}, l.WF U → m.WF U →
      Split (· ∈ ks) l → Split (· ∈ ks) m → l ≈ m → Equal U l m
  | [], _, l, m, wf, wf', split, split', same => by
    have none : ∀ i, i ∈ ([] : List Nat) → False := fun _ h => nomatch h
    have values := equiv_def.mp same
    rcases decided_of_split wf (split_mono none split) with first | ⟨a, flat, first⟩ <;>
      rcases decided_of_split wf' (split_mono none split') with second | ⟨b, flat', second⟩
    · exact .trans first (.symm second)
    · exact absurd (((equiv_def.mp first.holds []).symm.trans (values [])).trans
        (equiv_def.mp second.holds [])) (Nat.succ_ne_zero _).symm
    · exact absurd (((equiv_def.mp first.holds []).symm.trans (values [])).trans
        (equiv_def.mp second.holds [])) (Nat.succ_ne_zero _)
    · have inner : a ≈ b := equiv_def.mpr fun ls => Nat.succ.inj
        (((equiv_def.mp first.holds ls).symm.trans (values ls)).trans
          (equiv_def.mp second.holds ls))
      exact .trans first
        (.trans (.succ (flat_complete flat flat' first.wf.2 second.wf.2 inner)) (.symm second))
  | k :: ks, inside, l, m, wf, wf', split, split', same => by
    have here : k < U := inside k (by simp)
    have rest : ∀ j ∈ ks, j < U := fun j mem => inside j (by simp [mem])
    have either : ∀ i, i ∈ k :: ks → i = k ∨ i ∈ ks := fun i mem => List.mem_cons.mp mem
    have parts {n : VLevel} (wfn : n.WF U) (free : ∀ T : Nat → Prop, Split T n) :
        Equal U (put k n l) (put k n m) :=
      complete_of_split ks rest (put_wf wfn wf) (put_wf wfn wf')
        (split_put free (split_mono either split)) (split_put free (split_mono either split'))
        (put_congr same k n)
    exact .cases here (parts trivial fun _ => trivial)
      (parts (n := .succ (.param k)) here fun _ => trivial)

/-- **The inferences derive exactly the equations that hold for all values of the declared
parameters.** -/
theorem equal_iff {U : Nat} {l m : VLevel} : Equal U l m ↔ l.WF U ∧ m.WF U ∧ l ≈ m := by
  refine ⟨fun equal => ⟨equal.wf.1, equal.wf.2, equal.holds⟩, fun ⟨wf, wf', same⟩ => ?_⟩
  have all : ∀ i, i < U → i ∈ List.range U := fun i less => List.mem_range.mpr less
  exact complete_of_split (List.range U) (fun k mem => List.mem_range.mp mem) wf wf'
    (split_all all wf) (split_all all wf') same

/-! ## Controls -/

/-- `imax u u = u` is derived, and so is the level of a product of propositions. `imax u v` and
`max u v` are not equal, and a parameter that is not declared does not even equal itself. -/
theorem controls :
    Equal 1 (.imax (.param 0) (.param 0)) (.param 0) ∧
    Equal 1 (.imax (.param 0) .zero) .zero ∧
    ¬ Equal 2 (.imax (.param 0) (.param 1)) (.max (.param 0) (.param 1)) ∧
    ¬ Equal 1 (.param 1) (.param 1) := by
  refine ⟨equal_iff.mpr ⟨by decide, by decide, imax_self⟩,
    equal_iff.mpr ⟨by decide, by decide, imax_zero⟩,
    fun equal => ?_, fun equal => absurd equal.wf.1 (by decide)⟩
  exact LevelEquality.imax_cases.1 equal.holds

end Mettapedia.Languages.Lean.Spec.LevelInferences
