module

public import Mettapedia.Cybernetics.HabitCircles
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.Combinatorics.Matroid.Loop
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# When is what is easy to repair hard to destroy?

Finitely many people trust or do not.  Each has a habit: whether to trust next, given who trusts now.  More trust never
lowers anybody's trust, and nobody looks at the own last act.  Let `R` be the least number of people who can lead from
general distrust to general trust while the others keep their habits, and `D` the least number who can lead back.

* `R + D ≤ n` always (`leastCost_add_leastCost_le`): in every society some people suffice to repair, and the others
  suffice to destroy.
* `R + D = n` exactly if influence is **mutual** (`leastCost_add_eq_iff`): whenever the trust of `j` would win over `i`,
  the trust of `i` would win over `j`.  Where influence runs one way, repair and harm can both be easy.
* Mutual influence is the exchange law of a matroid: the habit "trust if you are in the closure of those who trust"
  (`mutual_iff_exists_matroid`).  Then `R` is its rank and `D` its corank.
* The loops of this matroid are the people who trust anyway, and its coloops those who follow nobody
  (`isLoop_iff_follows`, `isColoop_iff_not_follows`).  Whoever follows nobody is needed for every repair, and whoever
  trusts anyway for every harm (`needed_to_repair`, `needed_to_destroy`), whether influence is mutual or not.
* If it costs `w i` to win `i`, the same holds with costs, provided that people who can win each other over cost the
  same.

A coalition that leads to general trust is nothing else than an order in which all can join, where the members of the
coalition are those who do not follow the ones before them (`leads_iff_exists_order`).  The law about the least
coalitions is a law about these orders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Cybernetics.HabitCircles

open Set

universe u

variable {I : Type u}

/-- Habits of people who trust or do not. -/
abbrev TrustHabits (I : Type u) : Type u := Habits fun _ : I => Bool

/-- More trust never lowers anybody's trust, and nobody looks at the own last act. -/
structure Open (h : TrustHabits I) : Prop where
  mono : ∀ i {s t : I → Bool}, (∀ j, s j = true → t j = true) → h i s = true → h i t = true
  selfless : ∀ i {s t : I → Bool}, (∀ j, j ≠ i → s j = t j) → h i s = h i t

/-! ## Orders in which all can join -/

section Orders

variable [Fintype I]

/-- The people who do not follow those with an earlier place. -/
def needHelp (h : TrustHabits I) (place : I → ℕ) : Finset I :=
  Finset.univ.filter fun i => h i (fun j => decide (place j < place i)) = false

theorem mem_needHelp {h : TrustHabits I} {place : I → ℕ} {i : I} :
    i ∈ needHelp h place ↔ h i (fun j => decide (place j < place i)) = false := by simp [needHelp]

open Classical in
/-- What happens round by round if the members of a coalition always trust. -/
noncomputable def lead (h : TrustHabits I) (C : Set I) : ℕ → I → Bool
  | 0 => fun _ => false
  | n + 1 => fun i => if i ∈ C then true else h i (lead h C n)

variable {h : TrustHabits I} {C : Set I}

omit [Fintype I] in
theorem lead_of_mem {i : I} (inside : i ∈ C) (n : ℕ) : lead h C (n + 1) i = true := by simp [lead, inside]

omit [Fintype I] in
theorem lead_of_notMem {i : I} (outside : i ∉ C) (n : ℕ) : lead h C (n + 1) i = h i (lead h C n) := by
  simp [lead, outside]

omit [Fintype I] in
theorem reach_lead (h : TrustHabits I) (C : Set I) (n : ℕ) : Reach h C (fun _ => false) (lead h C n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail fun i outside => by simp [lead, outside]

omit [Fintype I] in
theorem lead_succ (open_ : Open h) (n : ℕ) : ∀ i, lead h C n i = true → lead h C (n + 1) i = true := by
  induction n with
  | zero => simp [lead]
  | succ n ih =>
    intro i trusts
    by_cases inside : i ∈ C
    · exact lead_of_mem inside _
    · rw [lead_of_notMem inside] at trusts ⊢
      exact open_.mono i ih trusts

omit [Fintype I] in
theorem lead_mono (open_ : Open h) {m n : ℕ} (le : m ≤ n) : ∀ i, lead h C m i = true → lead h C n i = true := by
  induction n, le using Nat.le_induction with
  | base => exact fun _ => id
  | succ n _ ih => exact fun i trusts => lead_succ open_ n i (ih i trusts)

omit [Fintype I] in
/-- Whatever a coalition brings about from general distrust, it could have more trust by always trusting. -/
theorem le_lead_of_reach (open_ : Open h) {t : I → Bool} (reach : Reach h C (fun _ => false) t) :
    ∃ n, ∀ i, t i = true → lead h C n i = true := by
  induction reach with
  | refl => exact ⟨0, by simp⟩
  | tail _ step ih =>
    obtain ⟨n, below⟩ := ih
    refine ⟨n + 1, fun i trusts => ?_⟩
    by_cases inside : i ∈ C
    · exact lead_of_mem inside _
    · rw [lead_of_notMem inside]
      exact open_.mono i below ((step i inside).symm.trans trusts)

/-- **A coalition leads to general trust exactly if all can join in some order**, in which everybody outside follows
those who have joined before. -/
theorem leads_iff_exists_order (open_ : Open h) :
    Reach h C (fun _ => false) (fun _ => true) ↔
      ∃ place : I → ℕ, Function.Injective place ∧ (needHelp h place : Set I) ⊆ C := by
  classical
  constructor
  · intro reach
    obtain ⟨n, all⟩ := le_lead_of_reach open_ reach
    have some (i : I) : ∃ n, lead h C n i = true := ⟨n, all i rfl⟩
    let time (i : I) : ℕ := Nat.find (some i)
    let N := Fintype.card I
    let index := Fintype.equivFin I
    let place (i : I) : ℕ := time i * N + index i
    have bound (i : I) : (index i : ℕ) < N := (index i).isLt
    refine ⟨place, fun i j same => ?_, fun i needs => ?_⟩
    · have : (index i : ℕ) = index j := by
        have := congrArg (· % N) same
        simpa [place, Nat.add_mod, Nat.mod_eq_of_lt (bound _)] using this
      exact index.injective (Fin.ext this)
    · by_contra outside
      have needs := mem_needHelp.mp (Finset.mem_coe.mp needs)
      -- at the time when `i` begins to trust, all who trusted before have an earlier place
      have now : lead h C (time i) i = true := Nat.find_spec (some i)
      obtain ⟨m, before⟩ : ∃ m, time i = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun zero => ?_
        rw [zero] at now
        exact absurd now (by simp [lead])
      rw [before, lead_of_notMem outside] at now
      have follows := open_.mono i (t := fun j => decide (place j < place i)) (fun j trusts => ?_) now
      · rw [needs] at follows
        exact absurd follows (by simp)
      · have early : time j ≤ m := Nat.find_min' (some j) trusts
        have : (time j + 1) * N ≤ time i * N := Nat.mul_le_mul_right N (by omega)
        have := bound j
        simp only [decide_eq_true_eq, place]
        rw [Nat.add_mul, one_mul] at *
        omega
  · rintro ⟨place, injective, inside⟩
    refine Reach.mono inside ?_
    -- after `n` rounds everybody with a place below `n` trusts
    have joined (n : ℕ) : ∀ i, place i < n → lead h (needHelp h place) n i = true := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro i less
        by_cases needs : i ∈ (needHelp h place : Set I)
        · exact lead_of_mem needs _
        · rw [lead_of_notMem needs]
          have follows : h i (fun j => decide (place j < place i)) = true := by
            simpa [mem_needHelp] using needs
          exact open_.mono i (fun j earlier => ih j (by simp only [decide_eq_true_eq] at earlier; omega)) follows
    have all : lead h (needHelp h place) (Finset.univ.sup place + 1) = fun _ => true :=
      funext fun i => joined _ i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
    exact all ▸ reach_lead h _ _

/-! ### Distrust is trust with the signs exchanged -/

omit [Fintype I] in
/-- The same habits, told of those who do not trust. -/
def opposite (h : TrustHabits I) : TrustHabits I := fun i s => !h i fun j => !s j

omit [Fintype I] in
theorem Open.opposite (open_ : Open h) : Open (opposite h) where
  mono i s t more trusts := by
    simp only [HabitCircles.opposite, Bool.not_eq_true'] at trusts ⊢
    by_contra yes
    rw [Bool.not_eq_false] at yes
    rw [open_.mono i (fun j no => ?_) yes] at trusts
    · exact absurd trusts (by simp)
    · by_contra trustsJ
      simp only [Bool.not_eq_true', Bool.not_eq_false] at no trustsJ
      exact absurd (more j trustsJ) (by simp [no])
  selfless i s t same := by
    simp only [HabitCircles.opposite]
    rw [open_.selfless i fun j other => by rw [same j other]]

omit [Fintype I] in
theorem reach_opposite {s t : I → Bool} (reach : Reach h C s t) :
    Reach (opposite h) C (fun j => !s j) fun j => !t j := by
  induction reach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail fun i outside => by simp [opposite, step i outside]

omit [Fintype I] in
theorem opposite_opposite (h : TrustHabits I) : opposite (opposite h) = h := by
  funext i s
  simp [opposite]

/-- Who does not need help in one order needs help to distrust in the opposite order. -/
theorem needHelp_opposite [DecidableEq I] (open_ : Open h) {place : I → ℕ} (injective : Function.Injective place) {M : ℕ}
    (below : ∀ i, place i ≤ M) : needHelp (opposite h) (fun i => M - place i) = (needHelp h place)ᶜ := by
  ext i
  rw [Finset.mem_compl, mem_needHelp, mem_needHelp, opposite, Bool.not_eq_false', Bool.not_eq_false]
  rw [open_.selfless i (t := fun j => decide (place j < place i)) fun j other => ?_]
  have ne : place j ≠ place i := fun same => other (injective same)
  have := below i
  have := below j
  rw [← decide_not, decide_eq_decide]
  omega

/-- **A coalition leads to general distrust exactly if it contains, for some order of joining, all who do not need help
in it.** -/
theorem leads_back_iff_exists_order [DecidableEq I] (open_ : Open h) :
    Reach h C (fun _ => true) (fun _ => false) ↔
      ∃ place : I → ℕ, Function.Injective place ∧ (((needHelp h place)ᶜ : Finset I) : Set I) ⊆ C := by
  have turn {place : I → ℕ} (injective : Function.Injective place) :
      ∃ back : I → ℕ, Function.Injective back ∧ needHelp (opposite h) back = (needHelp h place)ᶜ := by
    have below (i : I) : place i ≤ Finset.univ.sup place := Finset.le_sup (Finset.mem_univ i)
    refine ⟨fun i => Finset.univ.sup place - place i, fun i j same => injective ?_, needHelp_opposite open_ injective below⟩
    have := below i
    have := below j
    simp only at same
    omega
  constructor
  · intro reach
    have forth := reach_opposite reach
    simp only [Bool.not_true, Bool.not_false] at forth
    obtain ⟨place, injective, inside⟩ := (leads_iff_exists_order open_.opposite).mp forth
    have below (i : I) : place i ≤ Finset.univ.sup place := Finset.le_sup (Finset.mem_univ i)
    refine ⟨fun i => Finset.univ.sup place - place i, fun i j same => injective ?_, ?_⟩
    · have := below i
      have := below j
      simp only at same
      omega
    · have same := needHelp_opposite open_.opposite injective below
      rw [opposite_opposite] at same
      rw [same, compl_compl]
      exact inside
  · rintro ⟨place, injective, inside⟩
    obtain ⟨back, injective', same⟩ := turn injective
    have forth := (leads_iff_exists_order open_.opposite).mpr ⟨back, injective', same ▸ inside⟩
    have := reach_opposite forth
    rw [opposite_opposite] at this
    simpa using this

end Orders

/-! ## What the least coalitions cost -/

section Costs

variable [Fintype I] [DecidableEq I]

/-- The least cost of a coalition that leads from one state to another, if it costs `w i` to win `i`. -/
noncomputable def leastCost (w : I → ℕ) (h : TrustHabits I) (s t : I → Bool) : ℕ :=
  sInf {n | ∃ C : Finset I, ∑ i ∈ C, w i = n ∧ Reach h C s t}

omit [DecidableEq I] in
/-- With equal costs this is the number of people. -/
theorem leastCost_one (h : TrustHabits I) (s t : I → Bool) : leastCost (fun _ => 1) h s t = effort h s t := by
  simp [leastCost, effort]

omit [Fintype I] [DecidableEq I] in
theorem leastCost_le {w : I → ℕ} {h : TrustHabits I} {s t : I → Bool} {C : Finset I} (reach : Reach h C s t) :
    leastCost w h s t ≤ ∑ i ∈ C, w i := Nat.sInf_le ⟨C, rfl, reach⟩

omit [DecidableEq I] in
theorem exists_leastCost (w : I → ℕ) (h : TrustHabits I) (s t : I → Bool) :
    ∃ C : Finset I, ∑ i ∈ C, w i = leastCost w h s t ∧ Reach h C s t :=
  Nat.sInf_mem (s := {n | ∃ C : Finset I, ∑ i ∈ C, w i = n ∧ Reach h C s t})
    ⟨_, Finset.univ, rfl, by simpa using reach_univ h s t⟩

variable {h : TrustHabits I} (w : I → ℕ)

/-- What the help in an order costs. -/
def helpCost (w : I → ℕ) (h : TrustHabits I) (place : I → ℕ) : ℕ := ∑ i ∈ needHelp h place, w i

/-- **In every order those who need help can repair, and the others can destroy.** -/
theorem repair_and_destroy_le (open_ : Open h) {place : I → ℕ} (injective : Function.Injective place) :
    leastCost w h (fun _ => false) (fun _ => true) ≤ helpCost w h place ∧
      leastCost w h (fun _ => true) (fun _ => false) + helpCost w h place ≤ ∑ i, w i := by
  refine ⟨leastCost_le ((leads_iff_exists_order open_).mpr ⟨place, injective, subset_rfl⟩), ?_⟩
  have back := leastCost_le (w := w) (C := (needHelp h place)ᶜ)
    ((leads_back_iff_exists_order open_).mpr ⟨place, injective, subset_rfl⟩)
  calc _ ≤ ∑ i ∈ (needHelp h place)ᶜ, w i + ∑ i ∈ needHelp h place, w i := Nat.add_le_add_right back _
    _ = _ := Finset.sum_compl_add_sum _ _

/-- And some orders are best for each. -/
theorem exists_best_orders (open_ : Open h) :
    (∃ place : I → ℕ, Function.Injective place ∧ helpCost w h place ≤ leastCost w h (fun _ => false) fun _ => true) ∧
      ∃ place : I → ℕ, Function.Injective place ∧
        ∑ i, w i ≤ leastCost w h (fun _ => true) (fun _ => false) + helpCost w h place := by
  constructor
  · obtain ⟨C, cost, reach⟩ := exists_leastCost w h (fun _ => false) fun _ => true
    obtain ⟨place, injective, inside⟩ := (leads_iff_exists_order open_).mp reach
    exact ⟨place, injective, cost ▸ Finset.sum_le_sum_of_subset (Finset.coe_subset.mp inside)⟩
  · obtain ⟨C, cost, reach⟩ := exists_leastCost w h (fun _ => true) fun _ => false
    obtain ⟨place, injective, inside⟩ := (leads_back_iff_exists_order open_).mp reach
    refine ⟨place, injective, ?_⟩
    rw [← cost, ← Finset.sum_compl_add_sum (needHelp h place)]
    exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset (Finset.coe_subset.mp inside)) _

/-- **Repair and harm together cost at most as much as everybody.** -/
theorem leastCost_add_leastCost_le (open_ : Open h) :
    leastCost w h (fun _ => false) (fun _ => true) + leastCost w h (fun _ => true) (fun _ => false) ≤ ∑ i, w i := by
  have := repair_and_destroy_le w open_ (place := fun i => (Fintype.equivFin I i : ℕ))
    (Fin.val_injective.comp (Fintype.equivFin I).injective)
  omega

/-- They cost just as much exactly if the help costs the same in every order. -/
theorem leastCost_add_eq_iff_helpCost (open_ : Open h) :
    leastCost w h (fun _ => false) (fun _ => true) + leastCost w h (fun _ => true) (fun _ => false) = ∑ i, w i ↔
      ∀ place place' : I → ℕ, Function.Injective place → Function.Injective place' →
        helpCost w h place = helpCost w h place' := by
  constructor
  · intro equal place place' injective injective'
    have one := repair_and_destroy_le w open_ injective
    have two := repair_and_destroy_le w open_ injective'
    omega
  · intro constant
    obtain ⟨⟨place, injective, cheap⟩, place', injective', dear⟩ := exists_best_orders w open_
    have := constant place place' injective injective'
    have := leastCost_add_leastCost_le w open_
    omega

end Costs

/-! ## Mutual influence -/

section Mutual

variable [DecidableEq I]

/-- `i` trusts if just the people in `S` have trusted. -/
def Follows (h : TrustHabits I) (i : I) (S : Finset I) : Prop := h i (fun j => decide (j ∈ S)) = true

instance (h : TrustHabits I) (i : I) (S : Finset I) : Decidable (Follows h i S) :=
  inferInstanceAs (Decidable (h i (fun j => decide (j ∈ S)) = true))

/-- **Influence is mutual.**  Whenever the trust of `j` wins over `i`, who did not follow the others, the trust of `i`
would win over `j` as well. -/
def Mutual (h : TrustHabits I) : Prop :=
  ∀ (S : Finset I) (i j : I), i ∉ S → j ∉ S → i ≠ j → ¬ Follows h i S → Follows h i (insert j S) →
    ¬ Follows h j S ∧ Follows h j (insert i S)

variable {h : TrustHabits I} (w : I → ℕ)

theorem Follows.mono (open_ : Open h) {i : I} {S T : Finset I} (sub : S ⊆ T) (follows : Follows h i S) :
    Follows h i T := open_.mono i (fun j inside => by
      simp only [decide_eq_true_eq] at inside ⊢
      exact sub inside) follows

theorem follows_insert_self (open_ : Open h) {i : I} {S : Finset I} : Follows h i (insert i S) ↔ Follows h i S := by
  rw [Follows, Follows, open_.selfless i (t := fun j => decide (j ∈ S)) fun j other => by simp [other]]

/-- What it costs to let somebody join those who trust. -/
def joinCost (w : I → ℕ) (h : TrustHabits I) (i : I) (S : Finset I) : ℕ := if Follows h i S then 0 else w i

theorem joinCost_of_follows {i : I} {S : Finset I} (yes : Follows h i S) : joinCost w h i S = 0 := ite_eq_left yes

theorem joinCost_of_not_follows {i : I} {S : Finset I} (no : ¬ Follows h i S) : joinCost w h i S = w i :=
  ite_eq_right no

/-- What it costs to let the people of a list join one after the other. -/
def listCost (w : I → ℕ) (h : TrustHabits I) : Finset I → List I → ℕ
  | _, [] => 0
  | S, i :: l => joinCost w h i S + listCost w h (insert i S) l

/-- The order of two people makes no difference. -/
def Fair (w : I → ℕ) (h : TrustHabits I) : Prop :=
  ∀ (S : Finset I) (i j : I), i ∉ S → j ∉ S → i ≠ j →
    joinCost w h i S + joinCost w h j (insert i S) = joinCost w h j S + joinCost w h i (insert j S)

/-- If it costs something to win each person, the order of two people makes no difference exactly if influence is mutual
and people who can win each other over cost the same. -/
theorem fair_iff_mutual (open_ : Open h) (positive : ∀ i, 0 < w i) :
    Fair w h ↔ Mutual h ∧ ∀ (S : Finset I) (i j : I), i ∉ S → j ∉ S → i ≠ j → ¬ Follows h i S →
      Follows h i (insert j S) → w i = w j := by
  have grow (S : Finset I) (i j : I) : Follows h i S → Follows h i (insert j S) :=
    Follows.mono open_ (Finset.subset_insert j S)
  constructor
  · intro fair
    have both (S : Finset I) (i j : I) (hi : i ∉ S) (hj : j ∉ S) (other : i ≠ j) (no : ¬ Follows h i S)
        (yes : Follows h i (insert j S)) : (¬ Follows h j S ∧ Follows h j (insert i S)) ∧ w i = w j := by
      have equal := fair S i j hi hj other
      have := positive i
      have := positive j
      rw [joinCost_of_not_follows w no, joinCost_of_follows w yes, add_zero] at equal
      by_cases one : Follows h j S
      · rw [joinCost_of_follows w one, joinCost_of_follows w (grow S j i one)] at equal
        omega
      · rw [joinCost_of_not_follows w one] at equal
        by_cases two : Follows h j (insert i S)
        · rw [joinCost_of_follows w two, add_zero] at equal
          exact ⟨⟨one, two⟩, equal⟩
        · rw [joinCost_of_not_follows w two] at equal
          omega
    exact ⟨fun S i j hi hj other no yes => (both S i j hi hj other no yes).1,
      fun S i j hi hj other no yes => (both S i j hi hj other no yes).2⟩
  · rintro ⟨exchange, same⟩ S i j hi hj other
    by_cases pivot : ¬ Follows h i S ∧ Follows h i (insert j S)
    · obtain ⟨no, yes⟩ := exchange S i j hi hj other pivot.1 pivot.2
      rw [joinCost_of_not_follows w pivot.1, joinCost_of_follows w pivot.2, joinCost_of_not_follows w no,
        joinCost_of_follows w yes, same S i j hi hj other pivot.1 pivot.2]
    · have steady (i j : I) (none : ¬ (¬ Follows h i S ∧ Follows h i (insert j S))) :
          joinCost w h i S = joinCost w h i (insert j S) := by
        by_cases follows : Follows h i S
        · rw [joinCost_of_follows w follows, joinCost_of_follows w (grow S i j follows)]
        · rw [joinCost_of_not_follows w follows, joinCost_of_not_follows w fun yes => none ⟨follows, yes⟩]
      rw [steady i j pivot, steady j i fun ⟨no, yes⟩ => pivot (exchange S j i hj hi other.symm no yes), add_comm]

variable {w}

theorem listCost_append (S : Finset I) (l l' : List I) :
    listCost w h S (l ++ l') = listCost w h S l + listCost w h (S ∪ l.toFinset) l' := by
  induction l generalizing S with
  | nil => simp [listCost]
  | cons i l ih =>
    rw [List.cons_append, listCost, listCost, ih, add_assoc, List.toFinset_cons, Finset.insert_union,
      Finset.union_insert]

/-- If the order of two people makes no difference, no order does. -/
theorem listCost_perm (fair : Fair w h) {l l' : List I} (perm : l.Perm l') : ∀ S : Finset I, l.Nodup →
    (∀ i ∈ l, i ∉ S) → listCost w h S l = listCost w h S l' := by
  induction perm with
  | nil => exact fun _ _ _ => rfl
  | cons i _ ih =>
    intro S once new
    obtain ⟨fresh, once⟩ := List.nodup_cons.mp once
    rw [listCost, listCost, ih _ once fun j inside => ?_]
    rw [Finset.mem_insert, not_or]
    exact ⟨fun same => fresh (same ▸ inside), new j (List.mem_cons_of_mem _ inside)⟩
  | swap i j l =>
    intro S once new
    have other : j ≠ i := fun same => (List.nodup_cons.mp once).1 (same ▸ List.mem_cons_self)
    have law := fair S j i (new j List.mem_cons_self) (new i (List.mem_cons_of_mem _ List.mem_cons_self)) other
    simp only [listCost]
    rw [← add_assoc, ← add_assoc, law, Finset.insert_comm]
  | trans first _ ih ih' =>
    intro S once new
    exact (ih S once new).trans (ih' S (first.nodup_iff.mp once) fun i inside => new i (first.mem_iff.mpr inside))

/-- What it costs to win a set of people from nothing. -/
noncomputable def setCost (w : I → ℕ) (h : TrustHabits I) (S : Finset I) : ℕ := listCost w h ∅ S.toList

theorem setCost_eq (fair : Fair w h) {S : Finset I} {l : List I} (perm : l.Perm S.toList) :
    listCost w h ∅ l = setCost w h S :=
  listCost_perm fair perm ∅ (perm.nodup_iff.mpr S.nodup_toList) (by simp)

theorem setCost_insert (fair : Fair w h) {S : Finset I} {i : I} (new : i ∉ S) :
    setCost w h (insert i S) = setCost w h S + joinCost w h i S := by
  have perm : (S.toList ++ [i]).Perm (insert i S).toList :=
    (List.perm_append_singleton i S.toList).trans (Finset.toList_insert new).symm
  rw [← setCost_eq fair perm, listCost_append]
  simp [listCost, setCost]

/-- To win a set of people and then others costs what the larger set costs. -/
theorem setCost_union (fair : Fair w h) {S T : Finset I} (disjoint : Disjoint S T) :
    setCost w h (S ∪ T) = setCost w h S + listCost w h S T.toList := by
  have perm : (S.toList ++ T.toList).Perm (S ∪ T).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (S ∪ T).nodup_toList).mpr fun i => by simp
    exact List.Nodup.append S.nodup_toList T.nodup_toList fun i hS hT =>
      Finset.disjoint_left.mp disjoint (Finset.mem_toList.mp hS) (Finset.mem_toList.mp hT)
  rw [← setCost_eq fair perm, listCost_append]
  simp [setCost]

section Finite

variable [Fintype I]

theorem joinCost_filter (place : I → ℕ) (i : I) :
    joinCost w h i (Finset.univ.filter fun j => place j < place i) =
      if h i (fun j => decide (place j < place i)) = false then w i else 0 := by
  have same : Follows h i (Finset.univ.filter fun j => place j < place i) ↔
      h i (fun j => decide (place j < place i)) = true := by
    unfold Follows
    simp
  by_cases yes : Follows h i (Finset.univ.filter fun j => place j < place i)
  · rw [joinCost_of_follows w yes, same.mp yes]
    simp
  · rw [joinCost_of_not_follows w yes, ite_eq_left (by simpa using mt same.mpr yes)]

/-- The help in an order is what the list in this order costs. -/
theorem helpCost_eq_setCost (fair : Fair w h) {place : I → ℕ} (injective : Function.Injective place) :
    helpCost w h place = setCost w h Finset.univ := by
  -- people with a place below `n`
  let early (n : ℕ) : Finset I := Finset.univ.filter fun i => place i < n
  have step (n : ℕ) : setCost w h (early n) = ∑ i ∈ early n, joinCost w h i (early (place i)) := by
    induction n with
    | zero => simp [early, setCost, listCost]
    | succ n ih =>
      by_cases someone : ∃ i, place i = n
      · obtain ⟨i, here⟩ := someone
        have new : i ∉ early n := by simp [early, here]
        have next : early (n + 1) = insert i (early n) := by
          ext j
          simp only [early, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro less
            rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | same
            · exact Or.inr less
            · exact Or.inl (injective (same.trans here.symm))
          · rintro (rfl | less) <;> omega
        rw [next, setCost_insert fair new, ih, Finset.sum_insert new, here, add_comm]
      · have next : early (n + 1) = early n := by
          ext j
          simp only [early, Finset.mem_filter, Finset.mem_univ, true_and]
          have : place j ≠ n := fun same => someone ⟨j, same⟩
          omega
        rw [next, ih]
  have all : early (Finset.univ.sup place + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  rw [← all, step, all, helpCost, needHelp, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => (joinCost_filter place i).symm

/-- The help in the order of a list is what the list costs. -/
theorem helpCost_idxOf {l : List I} (once : l.Nodup) (all : ∀ i, i ∈ l) :
    helpCost w h (fun i => l.idxOf i) = listCost w h ∅ l := by
  have tail (rest : List I) : ∀ first : List I, (first ++ rest).Nodup → listCost w h first.toFinset rest =
      (rest.map fun i => joinCost w h i
        (Finset.univ.filter fun j => (first ++ rest).idxOf j < (first ++ rest).idxOf i)).sum := by
    induction rest with
    | nil => exact fun _ _ => rfl
    | cons i rest ih =>
      intro first once
      have fresh : i ∉ first := fun inside =>
        List.disjoint_of_nodup_append once inside List.mem_cons_self
      have shift : first ++ i :: rest = (first ++ [i]) ++ rest := by simp
      have before : (Finset.univ.filter fun j => (first ++ i :: rest).idxOf j < (first ++ i :: rest).idxOf i) =
          first.toFinset := by
        ext j
        have here : (first ++ i :: rest).idxOf i = first.length := by
          rw [List.idxOf_append_of_notMem fresh, List.idxOf_cons_self, add_zero]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, here]
        by_cases inside : j ∈ first
        · simp only [inside, iff_true]
          rw [List.idxOf_append_of_mem inside]
          exact List.idxOf_lt_length_iff.mpr inside
        · simp only [inside, iff_false, not_lt]
          rw [List.idxOf_append_of_notMem inside]
          exact Nat.le_add_right _ _
      have next := ih (first ++ [i]) (shift ▸ once)
      rw [← shift] at next
      rw [listCost, List.map_cons, List.sum_cons, before, ← next, List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, Finset.union_comm, Finset.insert_eq]
  have whole : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (all i)
  have cost := tail l [] once
  rw [List.toFinset_nil, List.nil_append] at cost
  rw [cost, ← List.sum_toFinset _ once, whole, helpCost, needHelp, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => (joinCost_filter (fun j => l.idxOf j) i).symm

/-- If no order makes a difference, the order of two people makes none. -/
theorem fair_of_helpCost_eq (equal : ∀ place place' : I → ℕ, Function.Injective place → Function.Injective place' →
    helpCost w h place = helpCost w h place') : Fair w h := by
  intro S i j hi hj other
  -- first `S`, then the two, then the others
  let rest := ((Finset.univ \ S).erase i).erase j
  let order (a b : I) : List I := S.toList ++ (a :: b :: rest.toList)
  have once (a b : I) (ha : a ∉ S) (hb : b ∉ S) (ne : a ≠ b) (na : a ∉ rest) (nb : b ∉ rest) : (order a b).Nodup := by
    refine List.nodup_append.mpr ⟨S.nodup_toList, ?_, ?_⟩
    · simp [ne, na, nb, rest.nodup_toList]
    · intro x hx y hy same
      subst same
      rw [Finset.mem_toList] at hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha hx
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hb hx
        · simp [rest, hx] at hy
  have outI : i ∉ rest := by simp [rest]
  have outJ : j ∉ rest := by simp [rest]
  have all (x : I) : x ∈ S ∨ x = i ∨ x = j ∨ x ∈ rest := by
    by_cases h1 : x ∈ S <;> by_cases h2 : x = i <;> by_cases h3 : x = j <;> simp [rest, h1, h2, h3]
  have injective {l : List I} (every : ∀ x, x ∈ l) : Function.Injective fun x => l.idxOf x := fun x y same =>
    (List.idxOf_inj (every x)).mp same
  have one (x : I) : x ∈ order i j := by simpa [order] using all x
  have two (x : I) : x ∈ order j i := by
    have := all x
    simp only [order, List.mem_append, Finset.mem_toList, List.mem_cons]
    tauto
  have cost := equal _ _ (injective one) (injective two)
  rw [helpCost_idxOf (once i j hi hj other outI outJ) one, helpCost_idxOf (once j i hj hi other.symm outJ outI) two] at cost
  simp only [order, listCost_append, listCost, Finset.toList_toFinset, Finset.empty_union] at cost
  rw [Finset.insert_comm i j S] at cost
  omega

/-- **Repair and harm add up to the whole exactly if influence is mutual**, and people who can win each other over cost
the same. -/
theorem leastCost_add_eq_iff (open_ : Open h) (positive : ∀ i, 0 < w i) :
    leastCost w h (fun _ => false) (fun _ => true) + leastCost w h (fun _ => true) (fun _ => false) = ∑ i, w i ↔
      Mutual h ∧ ∀ (S : Finset I) (i j : I), i ∉ S → j ∉ S → i ≠ j → ¬ Follows h i S →
        Follows h i (insert j S) → w i = w j := by
  rw [← fair_iff_mutual w open_ positive, leastCost_add_eq_iff_helpCost w open_]
  exact ⟨fair_of_helpCost_eq, fun fair place place' injective injective' =>
    (helpCost_eq_setCost fair injective).trans (helpCost_eq_setCost fair injective').symm⟩

/-- For numbers of people: what is easy to repair is hard to destroy, `R + D = n`, exactly if influence is mutual. -/
theorem effort_add_eq_iff_mutual (open_ : Open h) :
    effort h (fun _ => false) (fun _ => true) + effort h (fun _ => true) (fun _ => false) = Fintype.card I ↔
      Mutual h := by
  have := leastCost_add_eq_iff (w := fun _ => 1) open_ fun _ => Nat.one_pos
  rw [leastCost_one, leastCost_one, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at this
  rw [this]
  exact ⟨And.left, fun exchange => ⟨exchange, fun _ _ _ _ _ _ _ _ => rfl⟩⟩

end Finite

end Mutual

/-! ## Matroids -/

section Matroids

variable [DecidableEq I] {h : TrustHabits I}

/-- A set of people none of whom follows the others: each has to be won by itself. -/
def Unswayed (h : TrustHabits I) (S : Finset I) : Prop := ∀ i ∈ S, ¬ Follows h i (S.erase i)

/-- If influence is mutual, somebody who cannot join a set of unswayed people as an unswayed one follows them. -/
theorem follows_of_not_unswayed (exchange : Mutual h) {S : Finset I} (free : Unswayed h S) {e : I}
    (new : e ∉ S) (bound : ¬ Unswayed h (insert e S)) : Follows h e S := by
  simp only [Unswayed, not_forall, not_not] at bound
  obtain ⟨i, inside, follows⟩ := bound
  rcases Finset.mem_insert.mp inside with rfl | old
  · rwa [Finset.erase_insert new] at follows
  · have ne : i ≠ e := fun same => new (same ▸ old)
    have shape : (insert e S).erase i = insert e (S.erase i) := Finset.erase_insert_of_ne ne.symm
    rw [shape] at follows
    have won := (exchange (S.erase i) i e (Finset.notMem_erase i S) (fun h => new (Finset.mem_of_mem_erase h)) ne
      (free i old) follows).2
    rwa [Finset.insert_erase old] at won

/-- To win unswayed people costs one for each. -/
theorem setCost_unswayed (fair : Fair (fun _ => 1) h) (open_ : Open h) {S : Finset I} (free : Unswayed h S) :
    setCost (fun _ => 1) h S = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [setCost, listCost]
  | insert i S new ih =>
    rw [setCost_insert fair new, Finset.card_insert_of_notMem new, ih, joinCost_of_not_follows]
    · have := free i (Finset.mem_insert_self i S)
      rwa [Finset.erase_insert new] at this
    · intro j inside follows
      refine free j (Finset.mem_insert_of_mem inside) (follows.mono open_ ?_)
      exact Finset.erase_subset_erase j (Finset.subset_insert i S)

/-- Who follows costs nothing. -/
theorem listCost_eq_zero (open_ : Open h) (w : I → ℕ) (l : List I) : ∀ S : Finset I, (∀ i ∈ l, Follows h i S) →
    listCost w h S l = 0 := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro S follow
    rw [listCost, joinCost_of_follows w (follow i List.mem_cons_self), zero_add]
    exact ih _ fun j inside => (follow j (List.mem_cons_of_mem _ inside)).mono open_ (Finset.subset_insert i S)

/-- A larger set of people is not cheaper to win. -/
theorem setCost_mono {w : I → ℕ} (fair : Fair w h) {S T : Finset I} (sub : S ⊆ T) : setCost w h S ≤ setCost w h T := by
  rw [← Finset.union_sdiff_of_subset sub, setCost_union fair Finset.disjoint_sdiff]
  exact Nat.le_add_right _ _

/-- **The people as a matroid.**  If influence is mutual, the sets of unswayed people are the independent sets of a
matroid. -/
def matroidOf (h : TrustHabits I) (open_ : Open h) (exchange : Mutual h) : Matroid I :=
  (IndepMatroid.ofFinset univ (Unswayed h) (by simp [Unswayed])
    (fun S T free sub i inside follows => free i (sub inside) (follows.mono open_ (Finset.erase_subset_erase i sub)))
    (fun S T freeS freeT less => by
      by_contra none
      push Not at none
      have fair : Fair (fun _ => 1) h := (fair_iff_mutual _ open_ fun _ => Nat.one_pos).mpr
        ⟨exchange, fun _ _ _ _ _ _ _ _ => rfl⟩
      -- then all others follow the smaller set, and the larger one would cost no more than it
      have follow (e : I) (member : e ∈ T \ S) : Follows h e S := by
        obtain ⟨inside, new⟩ := Finset.mem_sdiff.mp member
        exact follows_of_not_unswayed exchange freeS new (none e inside new)
      have cost : setCost (fun _ => 1) h (S ∪ (T \ S)) = S.card := by
        rw [setCost_union fair Finset.disjoint_sdiff, setCost_unswayed fair open_ freeS,
          listCost_eq_zero open_ _ _ _ fun e inside => follow e (Finset.mem_toList.mp inside), add_zero]
      have := setCost_mono fair (show T ⊆ S ∪ (T \ S) by
        rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right)
      rw [cost, setCost_unswayed fair open_ freeT] at this
      omega)
    fun _ _ => subset_univ _).matroid

theorem indep_matroidOf (open_ : Open h) (exchange : Mutual h) {S : Finset I} :
    (matroidOf h open_ exchange).Indep S ↔ Unswayed h S := by
  simp only [matroidOf, IndepMatroid.matroid_Indep]
  exact IndepMatroid.ofFinset_indep _ _ _ _ _ _

theorem ground_matroidOf (open_ : Open h) (exchange : Mutual h) : (matroidOf h open_ exchange).E = univ := rfl

/-- **To follow is to be in the closure.** -/
theorem mem_closure_matroidOf [Finite I] (open_ : Open h) (exchange : Mutual h) {i : I} {S : Finset I} (new : i ∉ S) :
    i ∈ (matroidOf h open_ exchange).closure S ↔ Follows h i S := by
  set M := matroidOf h open_ exchange
  have fair : Fair (fun _ => 1) h := (fair_iff_mutual _ open_ fun _ => Nat.one_pos).mpr
    ⟨exchange, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨B', basis'⟩ := M.exists_isBasis (S : Set I) (by rw [ground_matroidOf]; exact subset_univ _)
  obtain ⟨B, rfl⟩ : ∃ B : Finset I, (B : Set I) = B' := ⟨(toFinite B').toFinset, by simp⟩
  have free : Unswayed h B := (indep_matroidOf open_ exchange).mp basis'.indep
  have sub : B ⊆ S := Finset.coe_subset.mp basis'.subset
  have rest (s : I) (inside : s ∈ S) (new : s ∉ B) : Follows h s B := by
    refine follows_of_not_unswayed exchange free new fun bigger => new ?_
    have indep : M.Indep (insert s (B : Set I)) := by
      rw [← Finset.coe_insert]
      exact (indep_matroidOf open_ exchange).mpr bigger
    exact Finset.mem_coe.mp (basis'.mem_of_insert_indep (Finset.mem_coe.mpr inside) indep)
  have newB : i ∉ B := fun h => new (sub h)
  -- who follows all of `S` follows already the basis
  have reduce : Follows h i S ↔ Follows h i B := by
    refine ⟨fun follows => ?_, fun follows => follows.mono open_ sub⟩
    by_contra no
    have direct : setCost (fun _ => 1) h (insert i S) = B.card := by
      rw [setCost_insert fair new, joinCost_of_follows _ follows, add_zero, ← Finset.union_sdiff_of_subset sub,
        setCost_union fair Finset.disjoint_sdiff, setCost_unswayed fair open_ free,
        listCost_eq_zero open_ _ _ _ fun e inside => ?_, add_zero]
      obtain ⟨inS, notB⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp inside)
      exact rest e inS notB
    have := setCost_mono fair (Finset.insert_subset_insert i sub)
    rw [direct, setCost_insert fair newB, joinCost_of_not_follows _ no, setCost_unswayed fair open_ free] at this
    omega
  rw [reduce, ← basis'.closure_eq_closure, basis'.indep.mem_closure_iff_of_notMem (by simpa using newB)]
  rw [Matroid.dep_iff, ← Finset.coe_insert, indep_matroidOf open_ exchange]
  constructor
  · rintro ⟨bound, _⟩
    exact follows_of_not_unswayed exchange free newB bound
  · refine fun follows => ⟨fun bigger => bigger i (Finset.mem_insert_self i B) ?_, subset_univ _⟩
    rwa [Finset.erase_insert newB]

/-- **Influence is mutual exactly if the habits are the closure of a matroid.** -/
theorem mutual_iff_exists_matroid [Finite I] (open_ : Open h) :
    Mutual h ↔ ∃ M : Matroid I, M.E = univ ∧ ∀ (S : Finset I) (i : I), i ∉ S → (Follows h i S ↔ i ∈ M.closure S) := by
  constructor
  · exact fun exchange => ⟨matroidOf h open_ exchange, rfl, fun S i new => (mem_closure_matroidOf open_ exchange new).symm⟩
  · rintro ⟨M, _, same⟩ S i j hi hj other no yes
    have one : i ∉ insert j S := by simp [other, hi]
    have two : j ∉ insert i S := by simp [other.symm, hj]
    rw [same _ _ hi] at no
    rw [same _ _ one, Finset.coe_insert] at yes
    obtain ⟨inside, outside⟩ := Matroid.closure_exchange ⟨yes, no⟩
    exact ⟨fun h => outside ((same _ _ hj).mp h), (same _ _ two).mpr (by rwa [Finset.coe_insert])⟩

/-- **What it takes to repair is the rank**: the size of every set of people that nobody inside follows and everybody
outside does. -/
theorem effort_eq_rank [Fintype I] (open_ : Open h) (exchange : Mutual h) :
    (effort h (fun _ => false) (fun _ => true) : ℕ∞) = (matroidOf h open_ exchange).eRank := by
  set M := matroidOf h open_ exchange
  have fair : Fair (fun _ => 1) h := (fair_iff_mutual _ open_ fun _ => Nat.one_pos).mpr
    ⟨exchange, fun _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨B', base⟩ := M.exists_isBase
  obtain ⟨B, rfl⟩ : ∃ B : Finset I, (B : Set I) = B' := ⟨(toFinite B').toFinset, by simp⟩
  have free : Unswayed h B := (indep_matroidOf open_ exchange).mp base.indep
  have whole : setCost (fun _ => 1) h Finset.univ = B.card := by
    rw [← Finset.union_sdiff_of_subset (Finset.subset_univ B), setCost_union fair Finset.disjoint_sdiff,
      setCost_unswayed fair open_ free, listCost_eq_zero open_ _ _ _ fun e inside => ?_, add_zero]
    have new : e ∉ B := (Finset.mem_sdiff.mp (Finset.mem_toList.mp inside)).2
    have : e ∈ M.closure B := by rw [base.closure_eq]; exact mem_univ e
    exact (mem_closure_matroidOf open_ exchange new).mp this
  have repair : effort h (fun _ => false) (fun _ => true) = B.card := by
    rw [← leastCost_one, ← whole]
    obtain ⟨⟨place, injective, cheap⟩, _⟩ := exists_best_orders (fun _ => 1) open_
    have := (repair_and_destroy_le (fun _ => 1) open_ injective).1
    rw [helpCost_eq_setCost fair injective] at cheap this
    omega
  rw [repair, ← base.encard_eq_eRank, encard_coe_eq_coe_finsetCard]

/-- **Who trusts anyway is a loop**: nobody ever has to win this person. -/
theorem isLoop_iff_follows [Finite I] (open_ : Open h) (exchange : Mutual h) (i : I) :
    (matroidOf h open_ exchange).IsLoop i ↔ Follows h i ∅ := by
  rw [← mem_closure_matroidOf open_ exchange (Finset.notMem_empty i), Finset.coe_empty]
  rfl

/-- **Who follows nobody is a coloop**: even if all others trust, this person has to be won. -/
theorem isColoop_iff_not_follows [Fintype I] (open_ : Open h) (exchange : Mutual h) (i : I) :
    (matroidOf h open_ exchange).IsColoop i ↔ ¬ Follows h i (Finset.univ.erase i) := by
  rw [← mem_closure_matroidOf open_ exchange (Finset.notMem_erase i _), Finset.coe_erase, Finset.coe_univ,
    Matroid.isColoop_iff_notMem_closure_compl (mem_univ i)]
  rfl

/-- Whoever follows nobody belongs to every coalition that leads to general trust. -/
theorem needed_to_repair [Fintype I] (open_ : Open h) {i : I} (never : ¬ Follows h i (Finset.univ.erase i)) {C : Set I}
    (reach : Reach h C (fun _ => false) fun _ => true) : i ∈ C := by
  refine mem_of_reach (x := false) (fun s _ => ?_) rfl (by simp) reach
  by_contra trusts
  refine never (open_.mono i (fun j _ => ?_) ((open_.selfless i (t := Function.update s i false) fun j other => ?_) ▸
    Bool.eq_true_of_not_eq_false trusts))
  · by_cases same : j = i
    · subst same
      simp_all
    · simp [same]
  · simp [other]

/-- Whoever trusts anyway belongs to every coalition that leads to general distrust. -/
theorem needed_to_destroy (open_ : Open h) {i : I} (always : Follows h i ∅) {C : Set I}
    (reach : Reach h C (fun _ => true) fun _ => false) : i ∈ C :=
  mem_of_reach (x := true) (fun _ _ => open_.mono i (fun j inside => by simp at inside) always) rfl (by simp) reach

end Matroids

/-! ## Who influences whom -/

section Examples

/-- Whoever trusts as soon as `k` others do is open. -/
theorem open_threshold [Fintype I] [DecidableEq I] (k : ℕ) : Open (threshold k : TrustHabits I) where
  mono i s t more trusts := by
    simp only [threshold, decide_eq_true_eq] at trusts ⊢
    exact trusts.trans (Finset.card_le_card fun j member => by
      simp only [Finset.mem_filter] at member ⊢
      exact ⟨member.1, more j member.2⟩)
  selfless i s t same := by
    simp only [threshold]
    congr 2
    refine congrArg Finset.card (Finset.filter_congr fun j member => ?_)
    rw [same j (Finset.ne_of_mem_erase member)]

/-- **Counting is mutual.**  Everybody counts for everybody else in the same way. -/
theorem mutual_threshold [Fintype I] [DecidableEq I] (k : ℕ) : Mutual (threshold k : TrustHabits I) := by
  have count (i : I) (S : Finset I) (new : i ∉ S) : Follows (threshold k) i S ↔ k ≤ S.card := by
    have same : ((Finset.univ.erase i).filter fun j => j ∈ S) = S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨And.right, fun inside => ⟨fun equal => new (equal ▸ inside), inside⟩⟩
    simp only [Follows, threshold, decide_eq_true_eq, same]
  intro S i j hi hj other no yes
  have one : i ∉ insert j S := by simp [other, hi]
  have two : j ∉ insert i S := by simp [other.symm, hj]
  rw [count i S hi] at no
  rw [count i _ one, Finset.card_insert_of_notMem hj] at yes
  rw [count j S hj, count j _ two, Finset.card_insert_of_notMem hi]
  exact ⟨no, yes⟩

/-- Three people in a ring, each of whom does what the next one did. -/
def ring : TrustHabits (Fin 3) := fun i s => s (i + 1)

/-- **Influence that runs one way.**  In a ring one person can lead all to trust, and one person can lead all to
distrust: what is easy to repair is easy to destroy. -/
theorem effort_ring : effort ring (fun _ => false) (fun _ => true) = 1 ∧
    effort ring (fun _ => true) (fun _ => false) = 1 := by
  have open_ : Open ring := ⟨fun i s t more trusts => more _ trusts, fun i s t same => same _ (by omega)⟩
  -- whoever leads is followed by the one before, and then by the one before that
  have way (b : Bool) : Reach ring ((({0} : Finset (Fin 3)) : Set (Fin 3))) (fun _ => !b) fun _ => b := by
    have first : Step ring (({0} : Finset (Fin 3)) : Set (Fin 3)) (fun _ => !b) ![b, !b, !b] := by
      intro i outside
      fin_cases i <;> simp [ring] at outside ⊢
    have second : Step ring (({0} : Finset (Fin 3)) : Set (Fin 3)) ![b, !b, !b] ![b, !b, b] := by
      intro i outside
      fin_cases i <;> simp [ring] at outside ⊢
    have third : Step ring (({0} : Finset (Fin 3)) : Set (Fin 3)) ![b, !b, b] fun _ => b := by
      intro i outside
      fin_cases i <;> simp [ring] at outside ⊢
    exact ((Relation.ReflTransGen.single first).tail second).tail third
  have nobody (b : Bool) : ¬ Reach ring (∅ : Set (Fin 3)) (fun _ => !b) fun _ => b := by
    intro reach
    have trap : Traps ring ∅ {fun _ : Fin 3 => !b} := by
      rintro _ rfl t step
      exact funext fun i => step i (notMem_empty i)
    have := congrFun (trap.reach rfl reach) 0
    simp at this
  have value (b : Bool) : effort ring (fun _ => !b) (fun _ => b) = 1 := by
    refine le_antisymm (Nat.sInf_le ⟨{0}, rfl, way b⟩) ?_
    obtain ⟨C, size, reach⟩ := Nat.sInf_mem (s := {m | ∃ C : Finset (Fin 3), C.card = m ∧ Reach ring C (fun _ => !b) fun _ => b})
      ⟨1, {0}, rfl, way b⟩
    by_contra less
    have zero : C.card = 0 := by
      change ¬ 1 ≤ sInf _ at less
      omega
    rw [Finset.card_eq_zero.mp zero, Finset.coe_empty] at reach
    exact nobody b reach
  exact ⟨value true, value false⟩

/-- **Why nobody may look at the own last act.**  If everybody keeps on as before, all are needed to repair and all to
destroy, twice as many as there are. -/
theorem effort_keep [Fintype I] : effort (fun (i : I) (s : I → Bool) => s i) (fun _ => false) (fun _ => true) = Fintype.card I ∧
    effort (fun (i : I) (s : I → Bool) => s i) (fun _ => true) (fun _ => false) = Fintype.card I := by
  have all (b : Bool) (C : Finset I) : Reach (fun (i : I) (s : I → Bool) => s i) (C : Set I) (fun _ => !b) (fun _ => b) ↔
      Fintype.card I ≤ C.card := by
    constructor
    · intro reach
      have everybody : C = Finset.univ := Finset.eq_univ_of_forall fun i =>
        Finset.mem_coe.mp (mem_of_reach (i := i) (x := !b) (fun _ same => same) rfl (by simp) reach)
      rw [everybody, Finset.card_univ]
    · intro many
      have everybody : C = Finset.univ := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ C) many)
      rw [everybody, Finset.coe_univ]
      exact reach_univ _ _ _
  exact ⟨effort_eq le_rfl (all true), effort_eq le_rfl (all false)⟩

end Examples

end Mettapedia.Cybernetics.HabitCircles
