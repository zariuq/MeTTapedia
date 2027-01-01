module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Set.Piecewise

/-!
# What all answers of a conjunction come to, part by part

A question with several conditions, such as `(, (R $x $y) (S $y $z) (T $w))`, is answered by nested
loops: choose a fact for the first condition, then one for the second that fits it, and so on.
Somebody who only wants to know how many answers there are, or what weights given to the facts come
to, need not go through them. At each moment of the loops the conditions that are left fall into
parts that share no variable without a value. The parts can be counted one by one, and their numbers
multiply. A part that comes again with the same values of its variables has the same number as
before, so it is counted once.

`FoldsOverJoins` and `GSLT.Dynamics.JoinAggregation` prove this for two conditions, for three in a
row, and `GSLT.Dynamics.ChainAggregation` for any number in a row. Here **the conditions are any
number, in any shape**. A fact is what it says about the variables: a set of valuations. So a
condition may have nested terms or name a variable twice, and facts may hold variables themselves.

## What is proved

The weights lie in a commutative semiring. With all weights `1` the total is the number of answers
(`total_one`).

* `total_perm`: the order of the conditions does not matter.
* `total_append`: **parts multiply**, if what is known so far leaves them independent.
* `total_congr`: **a part's total depends only on what is known of the variables that it reads.**

While each fact gives values to all variables of its condition, what is known is a table of values
(`values`, `values_inter`). Then:

* `total_append_values`: two parts are independent if all variables that they share have values.
* `total_congr_values`: a part's total depends only on the values of its variables. They are the key
  under which it may be kept.
* `total_unread`: a value that no condition left reads need not be noted.

## Controls

* `Controls.apart`: two conditions without a common variable.
* `Controls.shared`: with a common variable that has no value, the totals of the parts do not
  multiply.
* `Controls.key_matters`: a part has different totals for different values of its variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Algebra.Collections.JoinsByParts

variable {Var Val K : Type*}

/-- A condition: its facts, each as what it says about the variables, with a weight. -/
abbrev Condition (Var Val K : Type*) := List (Set (Var → Val) × K)

/-- The fact, or what is known, says something about the variables in `V` only. -/
def Reads (V : Set Var) (F : Set (Var → Val)) : Prop :=
  ∀ ⦃f g : Var → Val⦄, Set.EqOn f g V → f ∈ F → g ∈ F

/-- All facts of these conditions say something about the variables in `V` only. -/
def AllRead (V : Set Var) (conditions : List (Condition Var Val K)) : Prop :=
  ∀ c ∈ conditions, ∀ fact ∈ c, Reads V fact.1

/-- Both leave the same possibilities for the variables in `V`. -/
def SameOn (V : Set Var) (E E' : Set (Var → Val)) : Prop :=
  (∀ f ∈ E, ∃ g ∈ E', Set.EqOn f g V) ∧ ∀ g ∈ E', ∃ f ∈ E, Set.EqOn f g V

/-- What is known does not connect the variables in `V` with those in `W`: whatever is possible for
the ones goes with whatever is possible for the others. -/
def Independent (E : Set (Var → Val)) (V W : Set Var) : Prop :=
  ∀ f ∈ E, ∀ g ∈ E, ∃ h ∈ E, Set.EqOn h f V ∧ Set.EqOn h g W

section Semiring

variable [CommSemiring K]

open Classical in
/-- **What all answers come to**, by nested loops. `E` is what is known when the loops begin. A fact
is chosen if it fits that, and the weight of an answer is the product of those of its facts. -/
noncomputable def total : List (Condition Var Val K) → Set (Var → Val) → K
  | [], _ => 1
  | c :: rest, E => (c.map fun fact =>
      if (E ∩ fact.1).Nonempty then fact.2 * total rest (E ∩ fact.1) else 0).sum

variable {E E' : Set (Var → Val)} {V W : Set Var}

theorem SameOn.nonempty_iff (same : SameOn V E E') : E.Nonempty ↔ E'.Nonempty :=
  ⟨fun ⟨f, member⟩ => let ⟨g, member', _⟩ := same.1 f member; ⟨g, member'⟩,
    fun ⟨g, member⟩ => let ⟨f, member', _⟩ := same.2 g member; ⟨f, member'⟩⟩

theorem SameOn.inter (same : SameOn V E E') {F : Set (Var → Val)} (reads : Reads V F) :
    SameOn V (E ∩ F) (E' ∩ F) :=
  ⟨fun f member => let ⟨g, member', equal⟩ := same.1 f member.1
      ⟨g, ⟨member', reads equal member.2⟩, equal⟩,
    fun g member => let ⟨f, member', equal⟩ := same.2 g member.1
      ⟨f, ⟨member', reads equal.symm member.2⟩, equal⟩⟩

/-- **A part's total depends only on what is known of the variables that it reads.** -/
theorem total_congr {conditions : List (Condition Var Val K)} (reads : AllRead V conditions)
    (same : SameOn V E E') : total conditions E = total conditions E' := by
  induction conditions generalizing E E' with
  | nil => rfl
  | cons c rest ih =>
      rw [total, total]
      refine congrArg List.sum (List.map_congr_left fun fact member => ?_)
      have there := same.inter (reads c (List.mem_cons_self ..) fact member)
      rw [ih (fun c' member' => reads c' (List.mem_cons_of_mem _ member')) there]
      by_cases fits : (E ∩ fact.1).Nonempty
      · rw [ite_eq_left fits, ite_eq_left (there.nonempty_iff.mp fits)]
      · rw [ite_eq_right fits, ite_eq_right fun fits' => fits (there.nonempty_iff.mpr fits')]

/-- **Independent parts multiply.** -/
theorem total_append {left right : List (Condition Var Val K)} (readsLeft : AllRead V left)
    (readsRight : AllRead W right) (apart : Independent E V W) :
    total (left ++ right) E = total left E * total right E := by
  induction left generalizing E with
  | nil => rw [List.nil_append, total, one_mul]
  | cons c rest ih =>
      rw [List.cons_append, total, total, ← List.sum_map_mul_right]
      refine congrArg List.sum (List.map_congr_left fun fact member => ?_)
      have reads := readsLeft c (List.mem_cons_self ..) fact member
      by_cases fits : (E ∩ fact.1).Nonempty
      · have still : Independent (E ∩ fact.1) V W := fun f here g there =>
          let ⟨h, known, onV, onW⟩ := apart f here.1 g there.1
          ⟨h, ⟨known, reads onV.symm here.2⟩, onV, onW⟩
        have same : SameOn W (E ∩ fact.1) E :=
          ⟨fun f here => ⟨f, here.1, fun _ _ => rfl⟩, fun g there =>
            let ⟨f, here⟩ := fits
            let ⟨h, known, onV, onW⟩ := apart f here.1 g there
            ⟨h, ⟨known, reads onV.symm here.2⟩, onW⟩⟩
        rw [ite_eq_left fits, ite_eq_left fits,
          ih (fun c' member' => readsLeft c' (List.mem_cons_of_mem _ member')) still,
          total_congr readsRight same, mul_assoc]
      · rw [ite_eq_right fits, ite_eq_right fits, zero_mul]

/-- Two loops, one inside the other, in either order. -/
theorem total_swap (c d : Condition Var Val K) (rest : List (Condition Var Val K))
    (E : Set (Var → Val)) : total (c :: d :: rest) E = total (d :: c :: rest) E := by
  classical
  have both : ∀ (c d : Condition Var Val K), total (c :: d :: rest) E =
      (c.map fun a => (d.map fun b => if (E ∩ (a.1 ∩ b.1)).Nonempty
        then a.2 * (b.2 * total rest (E ∩ (a.1 ∩ b.1))) else 0).sum).sum := by
    intro c d
    rw [total]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    by_cases fits : (E ∩ a.1).Nonempty
    · rw [ite_eq_left fits, total, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
      rw [Set.inter_assoc, mul_ite, mul_zero]
    · rw [ite_eq_right fits]
      refine (List.sum_eq_zero fun value member => ?_).symm
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp member
      exact ite_eq_right fun ⟨f, known, inA, _⟩ => fits ⟨f, known, inA⟩
  rw [both, both]
  have exchanged := Multiset.sum_map_sum_map (c : Multiset (Set (Var → Val) × K))
    (d : Multiset (Set (Var → Val) × K)) (f := fun a b => if (E ∩ (a.1 ∩ b.1)).Nonempty
      then a.2 * (b.2 * total rest (E ∩ (a.1 ∩ b.1))) else 0)
  simp only [Multiset.map_coe, Multiset.sum_coe] at exchanged
  rw [exchanged]
  refine congrArg List.sum (List.map_congr_left fun b _ => congrArg List.sum
    (List.map_congr_left fun a _ => ?_))
  rw [Set.inter_comm a.1 b.1, mul_left_comm]

/-- **The order of the conditions does not matter.** -/
theorem total_perm {conditions conditions' : List (Condition Var Val K)}
    (perm : conditions.Perm conditions') (E : Set (Var → Val)) :
    total conditions E = total conditions' E := by
  induction perm generalizing E with
  | nil => rfl
  | cons c _ ih =>
      rw [total, total]
      exact congrArg List.sum (List.map_congr_left fun fact _ => by rw [ih])
  | swap c d rest => exact total_swap d c rest E
  | trans _ _ ih ih' => rw [ih, ih']

end Semiring

/-! ## The number of answers -/

open Classical in
/-- **The choices of one fact for each condition that fit together**, in the order of the nested
loops, each as what is known at its end. -/
noncomputable def answers : List (List (Set (Var → Val))) → Set (Var → Val) → List (Set (Var → Val))
  | [], E => [E]
  | c :: rest, E => (c.filter fun F => (E ∩ F).Nonempty).flatMap fun F => answers rest (E ∩ F)

/-- With all weights `1` the total is the number of answers. -/
theorem total_one (conditions : List (List (Set (Var → Val)))) (E : Set (Var → Val)) :
    total (conditions.map fun c => c.map fun F => (F, (1 : ℕ))) E =
      (answers conditions E).length := by
  classical
  induction conditions generalizing E with
  | nil => rfl
  | cons c rest ih =>
      rw [List.map_cons, total, answers, List.length_flatMap, List.map_map]
      induction c with
      | nil => rfl
      | cons F c again =>
          rw [List.map_cons, List.sum_cons, again]
          by_cases fits : (E ∩ F).Nonempty
          · simp [fits, ih]
          · simp [fits]

/-! ## Values -/

/-- What is known if the variables in `B` have values, and nothing is known of the others. -/
def values (σ : Var → Val) (B : Set Var) : Set (Var → Val) := {f | Set.EqOn f σ B}

section Values

variable {σ τ : Var → Val} {B V W U : Set Var}

theorem reads_values : Reads B (values σ B) :=
  fun _ _ equal member _ inB => (equal inB).symm.trans (member inB)

open Classical in
/-- **A fact gives values to all variables of its condition**: if it agrees with the values that are
known, the variables of both have values now. -/
theorem values_inter (agree : Set.EqOn σ τ (B ∩ V)) :
    values σ B ∩ values τ V = values (V.piecewise τ σ) (B ∪ V) := by
  ext f
  constructor
  · rintro ⟨known, said⟩ x inside
    by_cases inV : x ∈ V
    · rw [Set.piecewise_eq_of_mem _ _ _ inV]
      exact said inV
    · rw [Set.piecewise_eq_of_notMem _ _ _ inV]
      exact known (inside.resolve_right inV)
  · refine fun all => ⟨fun x inB => ?_, fun _ inV => ?_⟩
    · have value := all (Or.inl inB)
      by_cases inV : x ∈ V
      · rw [Set.piecewise_eq_of_mem _ _ _ inV] at value
        exact value.trans (agree ⟨inB, inV⟩).symm
      · rwa [Set.piecewise_eq_of_notMem _ _ _ inV] at value
    · have value := all (Or.inr inV)
      rwa [Set.piecewise_eq_of_mem _ _ _ inV] at value

/-- A fact that disagrees with a known value does not fit. -/
theorem values_inter_empty {x : Var} (inB : x ∈ B) (inV : x ∈ V) (other : σ x ≠ τ x) :
    ¬(values σ B ∩ values τ V).Nonempty :=
  fun ⟨_, known, said⟩ => other ((known inB).symm.trans (said inV))

/-- If all common variables have values, the others are independent. -/
theorem independent_values (common : V ∩ W ⊆ B) : Independent (values σ B) V W := by
  classical
  refine fun f known g known' =>
    ⟨V.piecewise f g, fun x inB => ?_, fun x inV => ?_, fun x inW => ?_⟩
  · by_cases inV : x ∈ V
    · rw [Set.piecewise_eq_of_mem _ _ _ inV, known inB]
    · rw [Set.piecewise_eq_of_notMem _ _ _ inV, known' inB]
  · exact Set.piecewise_eq_of_mem _ _ _ inV
  · by_cases inV : x ∈ V
    · rw [Set.piecewise_eq_of_mem _ _ _ inV, known (common ⟨inV, inW⟩), known' (common ⟨inV, inW⟩)]
    · exact Set.piecewise_eq_of_notMem _ _ _ inV

/-- Known values are the same for a reader if they are the same where the reader looks. -/
theorem sameOn_values (equal : Set.EqOn σ τ (B ∩ V)) : SameOn V (values σ B) (values τ B) := by
  classical
  constructor
  · refine fun f known => ⟨B.piecewise τ f, fun x inB => Set.piecewise_eq_of_mem _ _ _ inB,
      fun x inV => ?_⟩
    by_cases inB : x ∈ B
    · rw [Set.piecewise_eq_of_mem _ _ _ inB, known inB, equal ⟨inB, inV⟩]
    · rw [Set.piecewise_eq_of_notMem _ _ _ inB]
  · refine fun g known => ⟨B.piecewise σ g, fun x inB => Set.piecewise_eq_of_mem _ _ _ inB,
      fun x inV => ?_⟩
    by_cases inB : x ∈ B
    · rw [Set.piecewise_eq_of_mem _ _ _ inB, known inB, equal ⟨inB, inV⟩]
    · rw [Set.piecewise_eq_of_notMem _ _ _ inB]

/-- Values of variables that a reader does not look at make no difference to it. -/
theorem sameOn_values_diff (unread : Disjoint U V) : SameOn V (values σ B) (values σ (B \ U)) := by
  classical
  refine ⟨fun f known => ⟨f, fun x inside => known inside.1, fun _ _ => rfl⟩, fun g known =>
    ⟨U.piecewise σ g, fun x inB => ?_, fun x inV => ?_⟩⟩
  · by_cases inU : x ∈ U
    · exact Set.piecewise_eq_of_mem _ _ _ inU
    · rw [Set.piecewise_eq_of_notMem _ _ _ inU, known ⟨inB, inU⟩]
  · exact Set.piecewise_eq_of_notMem _ _ _ fun inU => Set.disjoint_left.mp unread inU inV

variable [CommSemiring K]

/-- **Two parts multiply if all variables that they share have values.** -/
theorem total_append_values {left right : List (Condition Var Val K)} (readsLeft : AllRead V left)
    (readsRight : AllRead W right) (common : V ∩ W ⊆ B) :
    total (left ++ right) (values σ B) = total left (values σ B) * total right (values σ B) :=
  total_append readsLeft readsRight (independent_values common)

/-- **The values of a part's variables are a key for its total.** -/
theorem total_congr_values {part : List (Condition Var Val K)} (reads : AllRead V part)
    (equal : Set.EqOn σ τ (B ∩ V)) : total part (values σ B) = total part (values τ B) :=
  total_congr reads (sameOn_values equal)

/-- **A value that no condition left reads need not be noted.** -/
theorem total_unread {part : List (Condition Var Val K)} (reads : AllRead V part)
    (unread : Disjoint U V) : total part (values σ B) = total part (values σ (B \ U)) :=
  total_congr reads (sameOn_values_diff unread)

end Values

/-! ## Controls -/

namespace Controls

/-- The condition `(p $x)` with the facts `(p 0)` … `(p (n - 1))`, each of weight 1. -/
def below (x : Fin 2) (n : ℕ) : Condition (Fin 2) ℕ ℕ :=
  (List.range n).map fun i => (values (fun _ => i) {x}, 1)

theorem reads_below (x : Fin 2) (n : ℕ) : AllRead {x} [below x n] := by
  intro c member fact inside
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp inside
  exact reads_values

/-- Before the loops begin, nothing is known, and every fact fits. -/
theorem total_below (x : Fin 2) (n : ℕ) (σ : Fin 2 → ℕ) : total [below x n] (values σ ∅) = n := by
  have each : ∀ i : ℕ, (values σ ∅ ∩ values (fun _ => i) {x}).Nonempty := fun i =>
    ⟨fun _ => i, fun _ no => no.elim, fun _ _ => rfl⟩
  simp only [total, below, List.map_map, Function.comp_def, each, ↓reduceIte, mul_one]
  simp

/-- **Two conditions without a common variable**: `n * m` answers, `n + m` facts to go through. -/
theorem apart (n m : ℕ) (σ : Fin 2 → ℕ) :
    total [below 0 n, below 1 m] (values σ ∅) = n * m := by
  rw [show [below 0 n, below 1 m] = [below 0 n] ++ [below 1 m] from rfl,
    total_append_values (reads_below 0 n) (reads_below 1 m) (by simp), total_below, total_below]

/-- If the variable has the value `v`, one fact fits, if there is one that says it. -/
theorem total_below_known (x : Fin 2) (n v : ℕ) :
    total [below x n] (values (fun _ => v) {x}) = if v < n then 1 else 0 := by
  have each : ∀ i : ℕ, (values (fun _ => v) {x} ∩ values (fun _ => i) {x}).Nonempty ↔ i = v :=
    fun i => ⟨fun ⟨_, known, said⟩ => (said rfl).symm.trans (known rfl),
      fun equal => ⟨fun _ => v, fun _ _ => rfl, fun _ _ => equal.symm⟩⟩
  simp only [total, below, List.map_map, Function.comp_def, each, mul_one]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.sum_range_succ, ih]
      split_ifs <;> omega

/-- **With a common variable that has no value the totals of the parts do not multiply**: `(p $x)`
and `(p $x)` again have as many answers as there are facts. -/
theorem shared (n : ℕ) (σ : Fin 2 → ℕ) : total [below 0 n, below 0 n] (values σ ∅) = n := by
  classical
  rw [total, below, List.map_map]
  refine (congrArg List.sum (List.map_congr_left (g := fun _ => 1) fun i member => ?_)).trans
    (by simp)
  have all : values σ ∅ ∩ values (fun _ => i) {(0 : Fin 2)} = values (fun _ => i) {0} :=
    Set.inter_eq_right.mpr fun _ _ _ no => no.elim
  change (if (values σ ∅ ∩ values (fun _ => i) {(0 : Fin 2)}).Nonempty then
    1 * total [below 0 n] (values σ ∅ ∩ values (fun _ => i) {(0 : Fin 2)}) else 0) = 1
  rw [all, ite_eq_left ⟨fun _ => i, fun _ _ => rfl⟩, one_mul, total_below_known,
    ite_eq_left (List.mem_range.mp member)]

theorem shared_not_product : total [below 0 2, below 0 2] (values (fun _ => 0) ∅) ≠
    total [below 0 2] (values (fun _ => 0) ∅) * total [below 0 2] (values (fun _ => 0) ∅) := by
  rw [shared, total_below]
  decide

/-- **The value of a part's variable belongs to its key.** -/
theorem key_matters : total [below 0 1] (values (fun _ => 0) {0}) ≠
    total [below 0 1] (values (fun _ => 1) {0}) := by
  rw [total_below_known, total_below_known]
  decide

end Controls

end Mettapedia.Algebra.Collections.JoinsByParts
