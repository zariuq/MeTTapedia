module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic

/-!
# Where a chase leads to

Laws can move each other again and again: with `X > Y`, `Y > X` and `X > 0` the low ends of both sets rise for ever. With
`2 * X ≥ Y + 1000000` and `Y ≥ X` they come nearer to a million, by half the way each time. Such a chase need not be
followed step by step.

A high end counts with the other sign, so that ends only rise. The laws have **lines** for their ends: `scale * e i` is at
least `base + ∑ j, by j * e j` in every solution, where `by j` is not negative (`sum_line`, `product_line`,
`quotient_line`).

**The moves are gone through once more**, in any order. The first value of each end is left open. When an end moves again,
its line and what is known about the others give a **form**: `scale * e i ≥ base + by * e o`, where `o` is the end whose
first value this one comes from, its origin. Ends of another origin count as they are now. All forms hold in every
solution (`replay_holds`).

**Origins lead into a circle** (`goes_round`), and the forms along it make one from an end to itself (`along_holds`). If
it moves this end and `by` is not less than `scale`, there is no solution (`Form.no_solution`). If `by` is less, every
solution is at the limit `base / (scale - by)` at least, and so is every value at which the form has nothing more to add
(`Form.limit_le`, `Form.jump`).

**Differences** `x ≥ y + c` are always decided so, whatever the order in which the laws came: if some end of the circle has
moved after its first move, they have no solution (`differences_decided`). A chase without an end has always such a circle
(`only_first_moves`).

**Only what has no solution goes on for ever** (`chase_ends`): among integers each step is at least one, and no end passes
a solution.

What is not decided: ends that feed each other by shares which make one together (`Examples.shares`), and a chase that goes
on only because numbers are rounded (`Examples.even_and_odd`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.Chases

/-- `scale` times one end is at least `base` and `by` times another one. -/
structure Form where
  scale : ℤ
  base : ℤ
  «by» : ℤ

namespace Form

def Holds (f : Form) (x y : ℤ) : Prop := f.base + f.by * y ≤ f.scale * x

/-- An end over itself. -/
def same : Form := ⟨1, 0, 1⟩

/-- An end as it is now. -/
def fixed (now : ℤ) : Form := ⟨1, now, 0⟩

theorem same_holds (x : ℤ) : same.Holds x x := by simp [Holds, same]

theorem fixed_holds {now x : ℤ} (known : now ≤ x) (y : ℤ) : (fixed now).Holds x y := by simpa [Holds, fixed] using known

/-- From the end of `f` to the origin of `g`. -/
def comp (f g : Form) : Form := ⟨f.scale * g.scale, f.base * g.scale + f.by * g.base, f.by * g.by⟩

theorem holds_comp {f g : Form} {x y z : ℤ} (passes : 0 ≤ f.by) (positive : 0 ≤ g.scale)
    (first : f.Holds x y) (second : g.Holds y z) : (f.comp g).Holds x z := by
  unfold Holds comp at *
  dsimp only
  have one := mul_le_mul_of_nonneg_right first positive
  have two := mul_le_mul_of_nonneg_left second passes
  linarith [mul_assoc f.by g.by z, mul_comm f.by g.scale, mul_right_comm f.scale x g.scale,
    mul_assoc f.by y g.scale, mul_comm y g.scale, mul_left_comm f.by g.scale y]

/-- A form over itself that does not lose on its way: it has moved the end `b`, and nothing from `b` on is a solution. -/
theorem no_solution {f : Form} {b x : ℤ} (steep : f.scale ≤ f.by) (moves : f.scale * b < f.base + f.by * b)
    (known : b ≤ x) : ¬ f.Holds x x := by
  intro holds
  unfold Holds at holds
  nlinarith [mul_le_mul_of_nonneg_left known (sub_nonneg.mpr steep)]

/-- The end that a form over itself comes to if it loses on its way. -/
def limit (f : Form) : ℤ := ⌈(f.base : ℚ) / (f.scale - f.by)⌉

/-- Where such a form holds, or has nothing more to add, one is at the limit at least. -/
theorem limit_le {f : Form} {x : ℤ} (loses : f.by < f.scale) (holds : f.Holds x x) : f.limit ≤ x := by
  unfold Holds at holds
  have positive : (0 : ℚ) < f.scale - f.by := by exact_mod_cast sub_pos.mpr loses
  refine Int.ceil_le.mpr ((div_le_iff₀ positive).mpr ?_)
  have bound : f.base ≤ x * (f.scale - f.by) := by linarith [mul_comm x f.scale, mul_comm x f.by, mul_sub x f.scale f.by]
  exact_mod_cast bound

/-- From `b` on and from the limit on, the form has nothing to add at the same ends. -/
theorem jump {f : Form} (loses : f.by < f.scale) (b : ℤ) :
    {x | b ≤ x ∧ f.Holds x x} = {x | max b f.limit ≤ x ∧ f.Holds x x} := by
  ext x
  simp only [Set.mem_ofPred_eq, max_le_iff]
  exact ⟨fun ⟨above, holds⟩ => ⟨⟨above, limit_le loses holds⟩, holds⟩, fun ⟨above, holds⟩ => ⟨above.1, holds⟩⟩

/-- `f` is about a sum. The sum gets `b` times an end more, about which `g` says something over the same origin. -/
def add (f : Form) (b : ℤ) (g : Form) : Form :=
  ⟨f.scale * g.scale, f.base * g.scale + f.scale * b * g.base, f.by * g.scale + f.scale * b * g.by⟩

theorem add_holds {f g : Form} {b sum x y : ℤ} (fScale : 0 ≤ f.scale) (gScale : 0 ≤ g.scale) (passes : 0 ≤ b)
    (first : f.Holds sum y) (second : g.Holds x y) : (f.add b g).Holds (sum + b * x) y := by
  unfold Holds add at *
  dsimp only
  have one := mul_le_mul_of_nonneg_right first gScale
  have two := mul_le_mul_of_nonneg_left second (mul_nonneg fScale passes)
  nlinarith

end Form

section Replay

variable {End : Type*}

/-- `scale` times the end `of` is at least `base` and `by j` times each end `j` of the list. -/
structure Line (End : Type*) where
  of : End
  scale : ℤ
  base : ℤ
  others : List (End × ℤ)
  positive : 0 < scale
  passes : ∀ p ∈ others, 0 ≤ p.2

def Line.Holds (l : Line End) (e : End → ℤ) : Prop := l.base + (l.others.map fun p => p.2 * e p.1).sum ≤ l.scale * e l.of

/-- What the line makes of forms for the other ends, one after the other. -/
def makeForm (l : Line End) (forms : End → Form) : Form :=
  let sum := l.others.foldl (fun f p => f.add p.2 (forms p.1)) (Form.fixed l.base)
  ⟨sum.scale * l.scale, sum.base, sum.by⟩

theorem sum_holds (forms : End → Form) (e : End → ℤ) (y : ℤ) (others : List (End × ℤ)) (passes : ∀ p ∈ others, 0 ≤ p.2)
    (positive : ∀ p ∈ others, 0 < (forms p.1).scale) (hold : ∀ p ∈ others, (forms p.1).Holds (e p.1) y)
    (f : Form) (scale : 0 < f.scale) (sum : ℤ) (start : f.Holds sum y) :
    0 < (others.foldl (fun f p => f.add p.2 (forms p.1)) f).scale ∧
      (others.foldl (fun f p => f.add p.2 (forms p.1)) f).Holds (sum + (others.map fun p => p.2 * e p.1).sum) y := by
  induction others generalizing f sum with
  | nil => simpa using ⟨scale, start⟩
  | cons p rest next =>
      have here := List.mem_cons_self (a := p) (l := rest)
      have later : ∀ q ∈ rest, q ∈ p :: rest := fun q mem => List.mem_cons_of_mem p mem
      have := next (fun q mem => passes q (later q mem)) (fun q mem => positive q (later q mem))
        (fun q mem => hold q (later q mem)) (f.add p.2 (forms p.1)) (mul_pos scale (positive p here)) (sum + p.2 * e p.1)
        (Form.add_holds scale.le (positive p here).le (passes p here) start (hold p here))
      simpa [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using this

theorem makeForm_holds {l : Line End} {forms : End → Form} {e : End → ℤ} {y : ℤ} (line : l.Holds e)
    (positive : ∀ p ∈ l.others, 0 < (forms p.1).scale) (hold : ∀ p ∈ l.others, (forms p.1).Holds (e p.1) y) :
    0 < (makeForm l forms).scale ∧ (makeForm l forms).Holds (e l.of) y := by
  obtain ⟨scale, sum⟩ := sum_holds forms e y l.others l.passes positive hold (Form.fixed l.base) (by simp [Form.fixed])
    l.base (Form.fixed_holds le_rfl y)
  refine ⟨mul_pos scale l.positive, ?_⟩
  unfold Form.Holds at sum ⊢
  have := mul_le_mul_of_nonneg_left line scale.le
  simp only [makeForm]
  nlinarith

/-- A replay of moves by lines of `laws`, for ends that are at least `now`. It has a form and an origin for each end. -/
inductive Replayed [DecidableEq End] (laws : Set (Line End)) (now : End → ℤ) : (End → Form × End) → Prop
  | start : Replayed laws now fun i => (Form.same, i)
  /-- The value of `i` is left open from here on. -/
  | «open» {known} (i : End) (before : Replayed laws now known) :
      Replayed laws now (Function.update known i (Form.same, i))
  /-- A line moves its end. Of the others, those with the origin `o` count by their forms, and the rest as they are. -/
  | move {known} (l : Line End) (o : End) (forms : End → Form) (law : l ∈ laws) (before : Replayed laws now known)
      (uses : ∀ p ∈ l.others, forms p.1 = Form.fixed (now p.1) ∨ (known p.1).2 = o ∧ forms p.1 = (known p.1).1) :
      Replayed laws now (Function.update known l.of (makeForm l forms, o))

/-- Whatever a replay says holds in every solution. -/
theorem replay_holds [DecidableEq End] {laws : Set (Line End)} {now : End → ℤ} {known : End → Form × End}
    (replayed : Replayed laws now known) {e : End → ℤ} (above : now ≤ e) (solves : ∀ l ∈ laws, l.Holds e) (i : End) :
    0 < (known i).1.scale ∧ (known i).1.Holds (e i) (e (known i).2) := by
  induction replayed generalizing i with
  | start => exact ⟨by simp [Form.same], Form.same_holds _⟩
  | «open» j _ before =>
      by_cases here : i = j
      · subst here
        simpa using ⟨by simp [Form.same], Form.same_holds _⟩
      · simpa [Function.update_of_ne here] using before i
  | move l o forms law _ uses before =>
      by_cases here : i = l.of
      · subst here
        have each : ∀ p ∈ l.others, 0 < (forms p.1).scale ∧ (forms p.1).Holds (e p.1) (e o) := by
          intro p mem
          rcases uses p mem with same | ⟨origin, same⟩
          · rw [same]
            exact ⟨by simp [Form.fixed], Form.fixed_holds (above p.1) _⟩
          · rw [same, ← origin]
            exact before p.1
        simpa using makeForm_holds (solves l law) (fun p mem => (each p mem).1) fun p mem => (each p mem).2
      · simpa [Function.update_of_ne here] using before i

/-- The forms from an end to its origin, from there to the origin of that one, and so on, `k` times. -/
def along (forms : End → Form) (origin : End → End) : ℕ → End → Form
  | 0, _ => Form.same
  | k + 1, i => (forms i).comp (along forms origin k (origin i))

theorem along_holds {forms : End → Form} {origin : End → End} {e : End → ℤ} (passes : ∀ i, 0 ≤ (forms i).by)
    (hold : ∀ i, 0 < (forms i).scale ∧ (forms i).Holds (e i) (e (origin i))) (k : ℕ) (i : End) :
    0 < (along forms origin k i).scale ∧ (along forms origin k i).Holds (e i) (e (origin^[k] i)) := by
  induction k generalizing i with
  | zero => exact ⟨by simp [along, Form.same], Form.same_holds _⟩
  | succ k before =>
      obtain ⟨scale, holds⟩ := before (origin i)
      exact ⟨mul_pos (hold i).1 scale, Form.holds_comp (passes i) scale.le (hold i).2 holds⟩

/-- Among finitely many ends the origins lead into a circle. -/
theorem goes_round [Finite End] (origin : End → End) (i : End) : ∃ j k, 0 < k ∧ origin^[k] (origin^[j] i) = origin^[j] i := by
  obtain ⟨r, s, different, same⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => origin^[k] i
  rcases lt_or_gt_of_ne different with before | after
  · refine ⟨r, s - r, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel before.le]
    exact same.symm
  · refine ⟨s, r - s, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel after.le]
    exact same

end Replay

section Differences

variable {End : Type*} {origin : End → End} {c first last : End → ℤ} {i : End} {k : ℕ}

/-- Around a circle the differences add up to what its ends have moved after their first moves. -/
theorem sum_around (exact : ∀ j, last j = first (origin j) + c j) (circle : origin^[k] i = i) :
    ∑ m ∈ Finset.range k, c (origin^[m] i) =
      ∑ m ∈ Finset.range k, (last (origin^[m] i) - first (origin^[m] i)) := by
  have shift : ∑ m ∈ Finset.range k, first (origin^[m + 1] i) = ∑ m ∈ Finset.range k, first (origin^[m] i) := by
    have one := Finset.sum_range_succ (fun m => first (origin^[m] i)) k
    have two := Finset.sum_range_succ' (fun m => first (origin^[m] i)) k
    simp only [Function.iterate_zero, id_eq, circle] at one two
    linarith
  have each : ∀ m, c (origin^[m] i) = last (origin^[m] i) - first (origin^[m + 1] i) := by
    intro m
    rw [Function.iterate_succ_apply', exact]
    ring
  rw [Finset.sum_congr rfl fun m _ => each m, Finset.sum_sub_distrib, Finset.sum_sub_distrib, shift]

/-- If some end of the circle has moved after its first move, the differences have no solution. -/
theorem differences_decided (exact : ∀ j, last j = first (origin j) + c j) (rises : ∀ j, first j ≤ last j)
    (circle : origin^[k] i = i) (moved : ∃ m < k, first (origin^[m] i) < last (origin^[m] i)) (e : End → ℤ) :
    ¬ ∀ j, e (origin j) + c j ≤ e j := by
  intro holds
  have gain : 0 < ∑ m ∈ Finset.range k, c (origin^[m] i) := by
    rw [sum_around exact circle]
    obtain ⟨m, below, more⟩ := moved
    exact Finset.sum_pos' (fun m _ => sub_nonneg.mpr (rises _)) ⟨m, Finset.mem_range.mpr below, sub_pos.mpr more⟩
  have back : ∑ m ∈ Finset.range k, c (origin^[m] i) ≤ 0 := by
    have around := sum_around (last := e) (first := e) (c := fun j => e j - e (origin j)) (fun j => by ring) circle
    simp only [sub_self, Finset.sum_const_zero] at around
    rw [← around]
    exact Finset.sum_le_sum fun m _ => by linarith [holds (origin^[m] i)]
  exact absurd gain (not_lt.mpr back)

/-- A circle in which no end has moved again tells nothing: all its ends have their first values. So the last value of
whoever leads there has come from first values only. -/
theorem only_first_moves (exact : ∀ j, last j = first (origin j) + c j) (rises : ∀ j, first j ≤ last j)
    (circle : origin^[k] i = i) (still : ∑ m ∈ Finset.range k, c (origin^[m] i) ≤ 0) {m : ℕ} (below : m < k) :
    last (origin^[m] i) = first (origin^[m] i) := by
  rw [sum_around exact circle] at still
  have zero := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sub_nonneg.mpr (rises (origin^[m] i))).mp
    (le_antisymm still (Finset.sum_nonneg fun m _ => sub_nonneg.mpr (rises (origin^[m] i))))
  linarith [zero m (Finset.mem_range.mpr below)]

/-- An integer that rises again and again passes every number. So with a solution, which no end passes, each chase
ends. -/
theorem chase_ends (ends : ℕ → ℤ) (rises : ∀ t, ends t < ends (t + 1)) (solution : ℤ) : ∃ t, solution < ends t := by
  have far : ∀ t : ℕ, ends 0 + t ≤ ends t := by
    intro t
    induction t with
    | zero => simp
    | succ t before =>
        have := rises t
        push_cast
        omega
  refine ⟨(solution - ends 0).toNat + 1, ?_⟩
  have := far ((solution - ends 0).toNat + 1)
  push_cast at this
  omega

end Differences

section Laws

/-- A sum that is at most zero has a line for each of its terms. -/
theorem sum_line {ι : Type*} [Fintype ι] [DecidableEq ι] (term : ι → ℤ) (constant : ℤ) (holds : constant + ∑ k, term k ≤ 0)
    (i : ι) : constant + ∑ k ∈ Finset.univ.erase i, term k ≤ -term i := by
  have all := Finset.add_sum_erase Finset.univ term (Finset.mem_univ i)
  linarith

/-- The sizes of a product, from both sides. -/
theorem product_line {x y : ℤ} {low high : ℤ} (above : low ≤ |y|) (below : |y| ≤ high) :
    low * |x| ≤ |x * y| ∧ |x * y| ≤ high * |x| := by
  rw [abs_mul, mul_comm |x|]
  exact ⟨mul_le_mul_of_nonneg_right above (abs_nonneg x), mul_le_mul_of_nonneg_right below (abs_nonneg x)⟩

/-- A quotient that is rounded down. -/
theorem quotient_line {x d : ℤ} (positive : 0 < d) : d * (x / d) ≤ x ∧ x - (d - 1) ≤ d * (x / d) := by
  have whole := Int.mul_ediv_add_emod x d
  have rest := Int.emod_nonneg x positive.ne'
  have small := Int.emod_lt_of_pos x positive
  constructor <;> linarith

end Laws

namespace Examples

/-- `X ≥ Y + 1` and `Y ≥ X + 1`: the form of `X` over itself is `X ≥ X + 2`. -/
theorem above_each_other : (Form.mk 1 1 1).comp (Form.mk 1 1 1) = Form.mk 1 2 1 := by simp [Form.comp]

theorem no_such_numbers {x : ℤ} : ¬ (Form.mk 1 2 1).Holds x x :=
  Form.no_solution (b := x) (by decide) (by dsimp only; linarith) le_rfl

/-- `2 * X ≥ Y + 1000000` and `Y ≥ X`: the way to a million takes one step. -/
theorem halves : ((Form.mk 2 1000000 1).comp (Form.mk 1 0 1)).limit = 1000000 := by
  norm_num [Form.comp, Form.limit]

/-- `X ≥ Y + Z`, `3 * Y ≥ 2 * X`, `3 * Z ≥ 2 * X`: no path alone gains, but together they do: `9 * X ≥ 12 * X`. -/
theorem two_paths :
    makeForm (Line.mk (0 : Fin 3) 1 0 [(1, 1), (2, 1)] (by decide) (by decide)) (fun _ => Form.mk 3 0 2) =
      Form.mk 9 0 12 := by
  simp [makeForm, Form.add, Form.fixed]

/-- `2 * U ≥ U + V + 2` and `2 * V ≥ U + V + 2` have no solution. But whatever `V` is, the first one has: with `V` as it is
now, the form of `U` over itself only leads to `V + 2`. -/
theorem shares {u v : ℤ} (one : u + v + 2 ≤ 2 * u) (two : u + v + 2 ≤ 2 * v) : False := by linarith

theorem one_share (v : ℤ) : (Form.mk 2 (v + 2) 1).limit = v + 2 ∧ (Form.mk 2 (v + 2) 1).Holds (v + 2) (v + 2) := by
  constructor
  · norm_num [Form.limit]
  · unfold Form.Holds
    dsimp only
    linarith

/-- Rounding is not in a line. `X = 2 * Y` and `X = 2 * Z + 1` have no solution, but the forms of `X` over itself have
nothing to add anywhere. -/
theorem even_and_odd {x y z : ℤ} (even : x = 2 * y) (odd : x = 2 * z + 1) : False := by omega

theorem lines_of_even_and_odd (b : ℤ) :
    ((Form.mk 1 0 2).comp (Form.mk 2 0 1)).Holds b b ∧ ((Form.mk 1 1 2).comp (Form.mk 2 (-1) 1)).Holds b b := by
  constructor <;> · unfold Form.Holds Form.comp; dsimp only; linarith

end Examples

end Mettapedia.Machines.ConstraintPropagation.Chases
