module

public import Mettapedia.Machines.ConstraintPropagation.RestingPoints
public import Mettapedia.Machines.ConstraintPropagation.DomainProjection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.FinRange
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Order.PiLex

/-!
# Labelling, and the best solution

Finitely many unknowns have finite sets of values. `label` propagates in any way (`tell`), picks an
unknown with more than one value, divides its set into a lower and an upper part (`Division`), and goes
on first with the lower and then with the upper one. The lower part can be the least value alone
(`leastFirst`) or a half (`halves`, `bisect`). It ends, since every branch has fewer values.

* It lists every solution once, whatever is propagated in between, whichever unknown is picked and
  however its set is divided (`label_exact`).
* If it always picks the first unknown that is open, the solutions come in lexicographic order, so
  the list is one and the same for every propagation, from none at all to the strongest, and for
  every way to divide the sets (`leftmost_sorted`, `leftmost_unique`). For falling values take the
  dual order of the values. What is known in between does depend on the propagation
  (`RestingPoints.same_list_other_knowledge`).
* If the pick depends on the sizes of the sets, the order depends on the strength of the propagation
  (`Examples.smallest_first_order`).
* If the propagators have both halves, the test at the end is that all of them rest
  (`label_by_resting`). Propagators for arbitrary sets of values can be used (`onChoices_rests`). The
  strongest one becomes the projection of `DomainProjection` (`onChoices_common`).

**The best solution.** Each solution that is found gives a bound for the others (`Improves`). The
bound is knowledge that is not taken back: the second branch begins with the older sets and with the
newer bound, which never gets worse (`improves_le`). When the search has ended, the last solution
found is one of the best, and if none was found, there is none (`improves_best`). After a success it
may go on or start again from any place before, by `Improves.better`. Every search that ends for all
solutions ends for the best one too (`improves_of_explores`).

The solutions in the order of a cost, and for the same cost in the order of labelling, are what
labelling gives if the cost is made the first unknown (`Examples.cost_first`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.Labelling

open RestingPoints

section Label

variable {n : ℕ} {V : Type*} [LinearOrder V]

/-- A finite set of values for each unknown. Fewer values are more knowledge. -/
abbrev Choices (n : ℕ) (V : Type*) := (DomainProjection.Menus fun _ : Fin n => V)ᵒᵈ

def chosen (w : Fin n → V) : Choices n V := OrderDual.toDual fun q => {w q}

omit [LinearOrder V] in
theorem mem_open {D : Choices n V} {w : Fin n → V} :
    w ∈ Open chosen D ↔ ∀ q, w q ∈ D.ofDual q := forall_congr' fun _ => Finset.singleton_subset_iff

/-- The first unknown in which two worlds differ decides. -/
abbrev Before (v w : Fin n → V) : Prop := Pi.Lex (· < ·) (fun {_} => (· < ·)) v w

instance : Std.Irrefl (Before (n := n) (V := V)) := ⟨fun _ ⟨_, _, less⟩ => lt_irrefl _ less⟩

instance : Std.Antisymm (Before (n := n) (V := V)) := ⟨by
  rintro v w ⟨i, same, less⟩ ⟨j, same', less'⟩
  rcases lt_trichotomy i j with earlier | rfl | later
  · exact absurd (same' i earlier) less.ne'
  · exact absurd less less'.not_gt
  · exact absurd (same j later) less'.ne'⟩

/-- Give an unknown another set of values. -/
def restrict (D : Choices n V) (q : Fin n) (A : Finset V) : Choices n V :=
  OrderDual.toDual (Function.update D.ofDual q A)

omit [LinearOrder V] in
theorem mem_open_restrict {D : Choices n V} {q : Fin n} {A : Finset V} {w : Fin n → V} :
    w ∈ Open chosen (restrict D q A) ↔ w q ∈ A ∧ ∀ j, j ≠ q → w j ∈ D.ofDual j := by
  rw [mem_open]
  constructor
  · intro fits
    refine ⟨by simpa [restrict] using fits q, fun j other => ?_⟩
    simpa [restrict, other] using fits j
  · rintro ⟨here, others⟩ j
    by_cases same : j = q
    · subst same
      simpa [restrict] using here
    · simpa [restrict, same] using others j same

omit [LinearOrder V] in
theorem le_restrict {D : Choices n V} {q : Fin n} {A : Finset V} (fewer : A ⊆ D.ofDual q) :
    D ≤ restrict D q A := fun j => by
  change Function.update D.ofDual q A j ⊆ D.ofDual j
  by_cases same : j = q
  · subst same
    rwa [Function.update_self]
  · rw [Function.update_of_ne same]

/-- If all unknowns before `q` are known, smaller values of `q` give earlier worlds. -/
theorem split_before {D : Choices n V} {q : Fin n} {A B : Finset V}
    (known : ∀ j < q, (D.ofDual j).card ≤ 1) (below : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ∀ v ∈ Open chosen (restrict D q A), ∀ w ∈ Open chosen (restrict D q B), Before v w := by
  intro v hv w hw
  rw [mem_open_restrict] at hv hw
  exact ⟨q, fun j earlier => Finset.card_le_one.mp (known j earlier) _ (hv.2 j earlier.ne) _
    (hw.2 j earlier.ne), below _ hv.1 _ hw.1⟩

/-- How many values are left. -/
def size (D : Choices n V) : ℕ := ∑ q, (D.ofDual q).card

omit [LinearOrder V] in
theorem size_antitone : Antitone (size (n := n) (V := V)) := fun _ _ more =>
  Finset.sum_le_sum fun q _ => Finset.card_le_card (more q)

omit [LinearOrder V] in
theorem size_restrict {D : Choices n V} {q : Fin n} {A : Finset V}
    (fewer : A.card < (D.ofDual q).card) : size (restrict D q A) < size D := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨q, Finset.mem_univ q, by simpa [restrict] using fewer⟩
  by_cases same : j = q
  · subst same
    simpa [restrict] using fewer.le
  · simp [restrict, same]

/-- Which unknown comes next. -/
structure Selection (n : ℕ) (V : Type*) where
  pick : Choices n V → Option (Fin n)
  is_open : ∀ {D q}, pick D = some q → 1 < (D.ofDual q).card
  complete : ∀ {D}, pick D = none → ∀ q, (D.ofDual q).card ≤ 1

/-- The first one that is open. -/
def leftmost : Selection n V where
  pick D := (List.finRange n).find? fun q => 1 < (D.ofDual q).card
  is_open found := by simpa using List.find?_some found
  complete none q := by
    have := List.find?_eq_none.mp none q (List.mem_finRange q)
    simpa using this

omit [LinearOrder V] in
theorem leftmost_known {D : Choices n V} {q : Fin n} (found : leftmost.pick D = some q) :
    ∀ j < q, (D.ofDual j).card ≤ 1 := by
  obtain ⟨-, first, later, split, closed⟩ := List.find?_eq_some_iff_append.mp found
  intro j earlier
  have sorted := List.pairwise_lt_finRange n
  rw [split] at sorted
  have here : j ∈ first ++ q :: later := split ▸ List.mem_finRange j
  rcases List.mem_append.mp here with before | after
  · simpa using closed j before
  · rcases List.mem_cons.mp after with rfl | after
    · exact (lt_irrefl _ earlier).elim
    · exact ((List.rel_of_pairwise_cons (List.pairwise_append.mp sorted).2.1 after).not_gt
        earlier).elim

/-- How a set with more than one value is divided: into a lower part, which is neither empty nor all, and the
rest, which has only greater values. -/
structure Division (V : Type*) [LinearOrder V] where
  low : Finset V → Finset V
  part : ∀ {A}, 1 < A.card → low A ⊂ A
  some_ : ∀ {A}, 1 < A.card → (low A).Nonempty
  below : ∀ {A}, 1 < A.card → ∀ a ∈ low A, ∀ b ∈ A \ low A, a < b

/-- The least value, and the others. -/
def leastFirst : Division V where
  low A := if h : A.Nonempty then {A.min' h} else ∅
  part {A} many := by
    have some_ : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_succ_lt many)
    rw [dite_eq_left some_]
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _), fun same => ?_⟩
    rw [← same, Finset.card_singleton] at many
    exact lt_irrefl _ many
  some_ {A} many := by
    rw [dite_eq_left (Finset.card_pos.mp (Nat.lt_of_succ_lt many))]
    exact Finset.singleton_nonempty _
  below {A} many a ha b hb := by
    have some_ : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_succ_lt many)
    rw [dite_eq_left some_] at ha hb
    obtain ⟨inside, other⟩ := Finset.mem_sdiff.mp hb
    rw [Finset.mem_singleton] at ha other
    subst ha
    exact lt_of_le_of_ne (Finset.min'_le _ _ inside) (Ne.symm other)

/-- The values with fewer than half of all values below them. -/
def halves : Division V where
  low A := A.filter fun a => (A.filter (· < a)).card < A.card / 2
  part {A} many := by
    have some_ : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_succ_lt many)
    refine Finset.filter_ssubset.mpr ⟨A.max' some_, Finset.max'_mem _ _, ?_⟩
    have others : (A.filter (· < A.max' some_)) = A.erase (A.max' some_) := by
      ext b
      rw [Finset.mem_filter, Finset.mem_erase, and_comm]
      refine and_congr_left fun inside => ⟨ne_of_lt, fun other => ?_⟩
      exact lt_of_le_of_ne (Finset.le_max' _ _ inside) other
    rw [others, Finset.card_erase_of_mem (Finset.max'_mem _ _)]
    omega
  some_ {A} many := by
    have some_ : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_succ_lt many)
    refine ⟨A.min' some_, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, ?_⟩⟩
    rw [Finset.filter_eq_empty_iff.mpr fun b inside => (Finset.min'_le _ _ inside).not_gt,
      Finset.card_empty]
    omega
  below {A} _ a ha b hb := by
    obtain ⟨inside, few⟩ := Finset.mem_filter.mp ha
    obtain ⟨inside', out⟩ := Finset.mem_sdiff.mp hb
    have many : ¬ (A.filter (· < b)).card < A.card / 2 := fun few' =>
      out (Finset.mem_filter.mpr ⟨inside', few'⟩)
    by_contra! above
    refine many (lt_of_le_of_lt (Finset.card_le_card fun c hc => ?_) few)
    obtain ⟨here, less⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨here, less.trans_le above⟩

/-- For integers: up to the middle between the ends, and above it. -/
def bisect : Division ℤ where
  low A := if h : A.Nonempty then A.filter (· ≤ (A.min' h + A.max' h) / 2) else ∅
  part {A} many := by
    have some_ : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_succ_lt many)
    have apart := Finset.min'_lt_max'_of_card A many
    rw [dite_eq_left some_]
    exact Finset.filter_ssubset.mpr ⟨A.max' some_, Finset.max'_mem _ _, by omega⟩
  some_ {A} many := by
    have some_ : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_succ_lt many)
    have apart := Finset.min'_lt_max'_of_card A many
    rw [dite_eq_left some_]
    exact ⟨A.min' some_, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, by omega⟩⟩
  below {A} many a ha b hb := by
    have some_ : A.Nonempty := Finset.card_pos.mp (Nat.lt_of_succ_lt many)
    rw [dite_eq_left some_] at ha hb
    have low := (Finset.mem_filter.mp ha).2
    obtain ⟨inside, out⟩ := Finset.mem_sdiff.mp hb
    have high : ¬ b ≤ (A.min' some_ + A.max' some_) / 2 := fun le =>
      out (Finset.mem_filter.mpr ⟨inside, le⟩)
    omega

/-- Propagate, pick, divide, and take first the lower and then the upper part. A world that is reached is
reported if it passes the test. -/
def label (select : Selection n V) (divide : Division V) (tell : Choices n V → Choices n V)
    (grows : ∀ D, D ≤ tell D) (right : (Fin n → V) → Bool) (D : Choices n V) : List (Fin n → V) :=
  match _found : select.pick (tell D) with
  | none =>
    if full : ∀ q, ((tell D).ofDual q).Nonempty then
      if right (fun q => ((tell D).ofDual q).min' (full q)) then
        [fun q => ((tell D).ofDual q).min' (full q)] else []
    else []
  | some q =>
    label select divide tell grows right (restrict (tell D) q (divide.low ((tell D).ofDual q))) ++
      label select divide tell grows right
        (restrict (tell D) q ((tell D).ofDual q \ divide.low ((tell D).ofDual q)))
termination_by size D
decreasing_by
  · exact (size_restrict (Finset.card_lt_card (divide.part (select.is_open _found)))).trans_le
      (size_antitone (grows D))
  · exact (size_restrict (Finset.card_lt_card (Finset.sdiff_ssubset
      (divide.part (select.is_open _found)).subset (divide.some_ (select.is_open _found))))).trans_le
        (size_antitone (grows D))

variable {select : Selection n V} {divide : Division V} {tell : Choices n V → Choices n V}
  {right : (Fin n → V) → Bool} {law : Set (Fin n → V)}

theorem label_explores (grows : ∀ D, D ≤ tell D) {R : (Fin n → V) → (Fin n → V) → Prop}
    (ordered : ∀ {D q}, select.pick D = some q → ∀ A B : Finset V, (∀ a ∈ A, ∀ b ∈ B, a < b) →
      ∀ v ∈ Open chosen (restrict D q A), ∀ w ∈ Open chosen (restrict D q B), R v w)
    (keeps : Keeps chosen law tell) (test : ∀ w, right w = true ↔ w ∈ law) (D : Choices n V) :
    Explores chosen law R D (label select divide tell grows right D) := by
  refine .narrow (grows D) (keeps D) ?_
  rw [label]
  split
  next none =>
    have few := select.complete none
    split
    next full =>
      have only : Open chosen (tell D) = {fun q => ((tell D).ofDual q).min' (full q)} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_open.mpr fun q => Finset.min'_mem _ _,
          fun w possible => funext fun q => ?_⟩
        exact Finset.card_le_one.mp (few q) _ (mem_open.mp possible q) _ (Finset.min'_mem _ _)
      split
      next passes => exact .found ((test _).mp passes) only
      next fails =>
        refine .none (only ▸ Set.singleton_inter_eq_empty.mpr fun solution => ?_)
        exact fails ((test _).mpr solution)
    next empty =>
      refine .failed (Set.eq_empty_of_forall_notMem fun w possible => empty fun q => ?_)
      exact ⟨_, mem_open.mp possible q⟩
  next q found =>
    have open_ := select.is_open found
    have part := divide.part open_
    have first : size (restrict (tell D) q (divide.low ((tell D).ofDual q))) < size D :=
      (size_restrict (Finset.card_lt_card part)).trans_le (size_antitone (grows D))
    have others : size (restrict (tell D) q
        ((tell D).ofDual q \ divide.low ((tell D).ofDual q))) < size D :=
      (size_restrict (Finset.card_lt_card (Finset.sdiff_ssubset part.subset
        (divide.some_ open_)))).trans_le (size_antitone (grows D))
    refine .choose (le_restrict part.subset) (le_restrict Finset.sdiff_subset) (fun w h => ?_)
      (fun v hv w hw => ordered found _ _ (divide.below open_) v hv.1 w hw.1)
      (label_explores grows ordered keeps test _) (label_explores grows ordered keeps test _)
    have fits := mem_open.mp h.1
    by_cases lower : w q ∈ divide.low ((tell D).ofDual q)
    · exact .inl (mem_open_restrict.mpr ⟨lower, fun j _ => fits j⟩)
    · exact .inr (mem_open_restrict.mpr ⟨Finset.mem_sdiff.mpr ⟨fits q, lower⟩, fun j _ => fits j⟩)
termination_by size D
decreasing_by all_goals assumption

/-- Every solution once, for any propagation, any choice of the next unknown and any division of its set. -/
theorem label_exact (grows : ∀ D, D ≤ tell D) (keeps : Keeps chosen law tell)
    (test : ∀ w, right w = true ↔ w ∈ law)
    (D : Choices n V) : (∀ w, w ∈ label select divide tell grows right D ↔
      (∀ q, w q ∈ D.ofDual q) ∧ w ∈ law) ∧ (label select divide tell grows right D).Nodup := by
  have search := label_explores (select := select) (divide := divide) grows (R := (· ≠ ·))
    (fun _ _ _ below v hv w hw same =>
      (below _ (mem_open_restrict.mp hv).1 _ (mem_open_restrict.mp hw).1).ne (congrFun same _))
    keeps test D
  exact ⟨fun w => ((explores_exact search).1 w).trans (and_congr_left' mem_open),
    (explores_exact search).2⟩

/-- From left to right the solutions come in lexicographic order. -/
theorem leftmost_sorted (grows : ∀ D, D ≤ tell D) (keeps : Keeps chosen law tell)
    (test : ∀ w, right w = true ↔ w ∈ law)
    (D : Choices n V) : Explores chosen law Before D (label leftmost divide tell grows right D) :=
  label_explores grows (fun found _ _ below => split_before (leftmost_known found) below)
    keeps test D

/-- So the list does not depend on the propagation, nor on the way the sets are divided, nor on the way the law
is tested. In particular, to take the values one by one and to halve the sets give the same list. -/
theorem leftmost_unique {divide' : Division V} {tell' : Choices n V → Choices n V}
    {right' : (Fin n → V) → Bool}
    (grows : ∀ D, D ≤ tell D) (grows' : ∀ D, D ≤ tell' D)
    (keeps : Keeps chosen law tell) (keeps' : Keeps chosen law tell')
    (test : ∀ w, right w = true ↔ w ∈ law) (test' : ∀ w, right' w = true ↔ w ∈ law)
    (D : Choices n V) :
    label leftmost divide tell grows right D = label leftmost divide' tell' grows' right' D :=
  explores_unique (leftmost_sorted grows keeps test D) (leftmost_sorted grows' keeps' test' D)

open Classical in
/-- Several propagators with both halves. Between two choices any of them take turns, as `visits`
says, in any order and to any end. A world is reported if all of them rest there. Then the list has
exactly the solutions of all laws. -/
theorem label_by_resting {I : Type*} (ps : I → Propagator (Choices n V))
    {laws : I → Set (Fin n → V)}
    (own : ∀ i, rests chosen (ps i).apply = laws i) (visits : Choices n V → List I)
    (D : Choices n V) (w : Fin n → V) :
    w ∈ label select divide (fun D => run ps (visits D) D) (fun D => le_run ps (visits D) D)
        (fun w => decide (Quiescent ps (chosen w))) D ↔
      (∀ q, w q ∈ D.ofDual q) ∧ ∀ i, w ∈ laws i := by
  rw [← Set.mem_iInter]
  refine (label_exact (fun D => le_run ps (visits D) D) (fun D v h => ?_) (fun v => ?_) D).1 w
  · exact run_le_fixed ps _ h.1 ((all_rest_iff chosen own v).mpr h.2)
  · rw [decide_eq_true_iff]
    exact all_rest_iff chosen own v

/-- Finite sets among all sets of values. -/
def asDomains (D : Choices n V) : Domains fun _ : Fin n => V :=
  OrderDual.toDual fun q => (D.ofDual q : Set V)

open Classical in
/-- A propagator for sets of values works on finite sets as well. -/
noncomputable def onChoices (p : Propagator (Domains fun _ : Fin n => V)) :
    Propagator (Choices n V) where
  apply D := OrderDual.toDual fun q =>
    (D.ofDual q).filter fun v => v ∈ (p.apply (asDomains D)).ofDual q
  monotone_apply D E more q v here := by
    obtain ⟨inside, stays⟩ := Finset.mem_filter.mp here
    exact Finset.mem_filter.mpr ⟨more q inside, p.monotone_apply
      (show asDomains D ≤ asDomains E from fun q => Finset.coe_subset.mpr (more q)) q stays⟩
  le_apply _ _ := Finset.filter_subset _ _

omit [LinearOrder V] in
/-- It keeps both halves. -/
theorem onChoices_rests (p : Propagator (Domains fun _ : Fin n => V)) :
    rests chosen (onChoices p).apply = rests single p.apply := by
  classical
  refine Set.ext fun w => ?_
  have same : asDomains (chosen w) = single w := OrderDual.ofDual.injective (funext fun q =>
    Finset.coe_singleton (w q))
  constructor
  · intro quiet
    refine le_antisymm (fun q v here => ?_) (p.le_apply _)
    obtain rfl : v = w q := here
    have stays : w q ∈ ((onChoices p).apply (chosen w)).ofDual q := by
      rw [show (onChoices p).apply (chosen w) = chosen w from quiet]
      exact Finset.mem_singleton_self _
    exact same ▸ (Finset.mem_filter.mp stays).2
  · refine fun quiet => le_antisymm (fun q v here => ?_) ((onChoices p).le_apply _)
    refine Finset.mem_filter.mpr ⟨here, ?_⟩
    rw [same, show p.apply (single w) = single w from quiet]
    exact Finset.mem_singleton.mp here

omit [LinearOrder V] in
/-- The strongest propagator for sets of values is on finite sets the projection of `DomainProjection`. -/
theorem onChoices_common (law : Set (Fin n → V)) (D : Choices n V) :
    (onChoices (common single law)).apply D = (DomainProjection.propagator law).apply D := by
  classical
  refine OrderDual.ofDual.injective (funext fun q => Finset.ext fun v => ?_)
  refine Finset.mem_filter.trans (Iff.trans ?_ (DomainProjection.mem_project (law := law) (D := D.ofDual)).symm)
  rw [domain_consistency]
  constructor
  · rintro ⟨-, w, solution, fits, value⟩
    exact ⟨w, ⟨solution, fits⟩, value⟩
  · rintro ⟨w, ⟨solution, fits⟩, rfl⟩
    exact ⟨fits q, w, solution, fits, rfl⟩

end Label

section Best

variable {W S C : Type*} [PartialOrder S] [LinearOrder C]
  (point : W → S) (law : Set W) (cost : W → C)

/-- A search for a solution of least cost. It begins at `s` with a bound for the cost, `⊤` if there
is none, and ends with a new bound. It lists the solutions that it finds, each better than all
before. Only those below the bound have to be kept. The second branch of a choice begins with the
knowledge from before the choice, but with the bound from the end of the first branch. -/
inductive Improves : WithTop C → S → WithTop C → List W → Prop where
  | done {bound : WithTop C} {s : S} (none : ∀ w ∈ Open point s ∩ law, bound ≤ cost w) :
      Improves bound s bound []
  | better {bound last : WithTop C} {s : S} {w : W} {ws : List W}
      (solution : w ∈ Open point s ∩ law) (less : cost w < bound) (rest : Improves (cost w) s last ws) : Improves bound s last (w :: ws)
  | narrow {bound last : WithTop C} {s t : S} {ws : List W} (more : s ≤ t)
      (keeps : ∀ w ∈ Open point s ∩ law, cost w < bound → w ∈ Open point t)
      (rest : Improves bound t last ws) : Improves bound s last ws
  | choose {bound middle last : WithTop C} {s a b : S} {vs ws : List W}
      (left : s ≤ a) (right : s ≤ b)
      (covers : ∀ w ∈ Open point s ∩ law, cost w < bound → w ∈ Open point a ∪ Open point b)
      (first : Improves bound a middle vs) (second : Improves middle b last ws) :
      Improves bound s last (vs ++ ws)

variable {point law cost}

/-- The bound never gets worse. So what followed from an older bound still follows, also after going
back: the solutions below the new bound are among those below the old one (`RestingPoints.kept`). -/
theorem improves_le {bound last : WithTop C} {s : S} {ws : List W}
    (search : Improves point law cost bound s last ws) : last ≤ bound := by
  induction search with
  | done => exact le_rfl
  | better _ less _ ih => exact ih.trans less.le
  | narrow _ _ _ ih => exact ih
  | choose _ _ _ _ _ first second => exact second.trans first

/-- No solution is better than the bound at the end. -/
theorem improves_bound {bound last : WithTop C} {s : S} {ws : List W}
    (search : Improves point law cost bound s last ws) :
    ∀ w ∈ Open point s ∩ law, last ≤ cost w := by
  induction search with
  | done none => exact none
  | better _ _ _ ih => exact ih
  | @narrow bound last s t ws more keeps rest ih =>
    intro w h
    rcases lt_or_ge (cost w : WithTop C) bound with below | above
    · exact ih w ⟨keeps w h below, h.2⟩
    · exact (improves_le rest).trans above
  | @choose bound middle last s a b vs ws left right covers first second ihl ihr =>
    intro w h
    rcases lt_or_ge (cost w : WithTop C) bound with below | above
    · rcases covers w h below with here | there
      · exact (improves_le second).trans (ihl w ⟨here, h.2⟩)
      · exact ihr w ⟨there, h.2⟩
    · exact ((improves_le second).trans (improves_le first)).trans above

/-- All that is listed are solutions. If there is any, the bound at the end is the cost of the last
one. -/
theorem improves_last {bound last : WithTop C} {s : S} {ws : List W}
    (search : Improves point law cost bound s last ws) :
    (∀ w ∈ ws, w ∈ Open point s ∩ law) ∧ (ws = [] ∧ last = bound ∨
      ∃ w, ws.getLast? = some w ∧ last = cost w) := by
  induction search with
  | done => exact ⟨by simp, .inl ⟨rfl, rfl⟩⟩
  | @better bound last s w ws solution less rest ih =>
    refine ⟨by simpa using ⟨solution, ih.1⟩, .inr ?_⟩
    rcases ih.2 with ⟨rfl, same⟩ | ⟨v, found, same⟩
    · exact ⟨w, rfl, same⟩
    · exact ⟨v, by rw [List.getLast?_cons, found]; rfl, same⟩
  | narrow more _ _ ih =>
    exact ⟨fun w h => ⟨open_antitone point more (ih.1 w h).1, (ih.1 w h).2⟩, ih.2⟩
  | choose left right _ _ _ ihl ihr =>
    refine ⟨fun w h => ?_, ?_⟩
    · rcases List.mem_append.mp h with here | there
      · exact ⟨open_antitone point left (ihl.1 w here).1, (ihl.1 w here).2⟩
      · exact ⟨open_antitone point right (ihr.1 w there).1, (ihr.1 w there).2⟩
    · rcases ihr.2 with ⟨rfl, same⟩ | ⟨v, found, same⟩
      · simpa [same] using ihl.2
      · exact .inr ⟨v, by rw [List.getLast?_append, found]; rfl, same⟩

/-- The last solution found is one of the best. If none was found, there is none. -/
theorem improves_best {last : WithTop C} {s : S} {ws : List W}
    (search : Improves point law cost ⊤ s last ws) :
    (∀ w, ws.getLast? = some w → w ∈ Open point s ∩ law ∧
      ∀ v ∈ Open point s ∩ law, cost w ≤ cost v) ∧ (ws = [] ↔ Open point s ∩ law = ∅) := by
  obtain ⟨sound, ending⟩ := improves_last search
  refine ⟨fun w found => ⟨sound w (List.mem_of_getLast? found), fun v h => ?_⟩, ?_⟩
  · rcases ending with ⟨rfl, -⟩ | ⟨u, found', same⟩
    · exact absurd found (by simp)
    · obtain rfl : u = w := Option.some.inj (found'.symm.trans found)
      exact WithTop.coe_le_coe.mp (same ▸ improves_bound search v h)
  · constructor
    · rintro rfl
      rcases ending with ⟨-, same⟩ | ⟨u, found', -⟩
      · refine Set.eq_empty_of_forall_notMem fun w h => ?_
        exact WithTop.coe_ne_top (top_le_iff.mp (same ▸ improves_bound search w h))
      · exact absurd found' (by simp)
    · exact fun none => List.eq_nil_iff_forall_not_mem.mpr fun w h =>
        Set.notMem_empty w (none ▸ sound w h)

/-- Each solution that is found is better than the bound and than all found before. -/
theorem improves_falls {bound last : WithTop C} {s : S} {ws : List W}
    (search : Improves point law cost bound s last ws) :
    (∀ w ∈ ws, (cost w : WithTop C) < bound) ∧ ws.Pairwise fun v w => cost w < cost v := by
  induction search with
  | done => simp
  | better _ less _ ih =>
    refine ⟨List.forall_mem_cons.mpr ⟨less, fun w h => (ih.1 w h).trans less⟩,
      List.pairwise_cons.mpr ⟨fun w h => WithTop.coe_lt_coe.mp (ih.1 w h), ih.2⟩⟩
  | narrow _ _ _ ih => exact ih
  | choose _ _ _ first _ ihl ihr =>
    refine ⟨fun w h => (List.mem_append.mp h).elim (ihl.1 w)
      fun there => (ihr.1 w there).trans_le (improves_le first),
      List.pairwise_append.mpr ⟨ihl.2, ihr.2, fun v hv w hw => WithTop.coe_lt_coe.mp
        ((ihr.1 w hw).trans_le (improves_bound first v ((improves_last first).1 v hv)))⟩⟩

/-- Every search for all solutions gives a search for the best, whatever the bound is. So this one
ends as well, for example with `label` for finite sets. -/
theorem improves_of_explores {before : W → W → Prop} {s : S} {ws : List W}
    (search : Explores point law before s ws) (bound : WithTop C) :
    ∃ last vs, Improves point law cost bound s last vs := by
  induction search generalizing bound with
  | none empty => exact ⟨_, _, .done fun w h => (Set.notMem_empty w (empty ▸ h)).elim⟩
  | @found s w solution only =>
    have here : w ∈ Open point s ∩ law := ⟨only ▸ Set.mem_singleton w, solution⟩
    have same (v : W) (h : v ∈ Open point s ∩ law) : v = w := by
      have := h.1
      rwa [only] at this
    rcases lt_or_ge (cost w : WithTop C) bound with less | above
    · exact ⟨_, _, .better here less (.done fun v h => by rw [same v h])⟩
    · exact ⟨_, _, .done fun v h => by rwa [same v h]⟩
  | narrow more keeps _ ih =>
    obtain ⟨last, vs, rest⟩ := ih bound
    exact ⟨_, _, .narrow more (fun w h _ => keeps h) rest⟩
  | choose left right covers _ _ _ ihl ihr =>
    obtain ⟨middle, vs, first⟩ := ihl bound
    obtain ⟨last, us, second⟩ := ihr middle
    exact ⟨_, _, .choose left right (fun w h _ => covers h) first second⟩

end Best

namespace Examples

/-- The unknown with the fewest values, among those that are open. -/
def smallest {n : ℕ} {V : Type*} : Selection n V where
  pick D := ((List.finRange n).filter fun q => 1 < (D.ofDual q).card).argmin
    fun q => (D.ofDual q).card
  is_open found := by simpa using (List.mem_filter.mp (List.argmin_mem found)).2
  complete none q := by
    have empty := List.argmin_eq_none.mp none
    have := List.filter_eq_nil_iff.mp empty q (List.mem_finRange q)
    simpa using this

/-- Here only `0` and `1` are possible for the second unknown. If this is seen before the first
choice, the second unknown is the smaller one. -/
def seen (D : Choices 2 ℕ) : Choices 2 ℕ := restrict D 1 (D.ofDual 1 ∩ {0, 1})

/-- With the smallest set first, propagation changes the order of the solutions. -/
theorem smallest_first_order :
    let D : Choices 2 ℕ := OrderDual.toDual ![{0, 1, 2}, {0, 1, 2, 3}]
    label smallest leastFirst id (fun _ => le_rfl) (fun w => decide (w 1 ≤ 1)) D =
      [![0, 0], ![0, 1], ![1, 0], ![1, 1], ![2, 0], ![2, 1]] ∧
    label smallest leastFirst seen (fun _ => le_restrict Finset.inter_subset_left)
        (fun w => decide (w 1 ≤ 1)) D =
      [![0, 0], ![1, 0], ![2, 0], ![0, 1], ![1, 1], ![2, 1]] := by
  decide +kernel

/-- `x + y = 3` for two numbers from `0` to `3`, by trying all and testing at the end. -/
theorem sum_example : label leftmost leastFirst id (fun _ => le_rfl) (fun w => decide (w 0 + w 1 = 3))
    (OrderDual.toDual fun _ : Fin 2 => ({0, 1, 2, 3} : Finset ℕ)) =
      [![0, 3], ![1, 2], ![2, 1], ![3, 0]] := by
  decide +kernel

/-- The same by halves, and `{1, 2, 3, 9}` in halves and at the middle between its ends. -/
theorem halves_example :
    label leftmost halves id (fun _ => le_rfl) (fun w => decide (w 0 + w 1 = 3))
        (OrderDual.toDual fun _ : Fin 2 => ({0, 1, 2, 3} : Finset ℕ)) =
      [![0, 3], ![1, 2], ![2, 1], ![3, 0]] ∧
    (halves (V := ℕ)).low {1, 2, 3, 9} = {1, 2} ∧ bisect.low {1, 2, 3, 9} = {1, 2, 3} := by
  decide +kernel

/-- **Resting is all that a search has to see.** `x < y` and `x ≠ 1`, each with the strongest propagator, any turns in
between, any choice of the next unknown and any division: the list has exactly the solutions. -/
theorem by_resting_example (select : Selection 2 ℕ) (divide : Division ℕ)
    (visits : Choices 2 ℕ → List Bool) (D : Choices 2 ℕ) (w : Fin 2 → ℕ) :
    let laws : Bool → Set (Fin 2 → ℕ) := fun i => bif i then {w | w 0 < w 1} else {w | w 0 ≠ 1}
    let ps := fun i => onChoices (common single (laws i))
    w ∈ label select divide (fun D => run ps (visits D) D) (fun D => le_run ps (visits D) D)
        (fun w => @decide (Quiescent ps (chosen w)) (Classical.propDecidable _)) D ↔
      (∀ q, w q ∈ D.ofDual q) ∧ w 0 < w 1 ∧ w 0 ≠ 1 := by
  intro laws ps
  refine (label_by_resting ps (laws := laws) (fun i => (onChoices_rests _).trans (domains_rests _))
    visits D w).trans (and_congr_right fun _ => ?_)
  rw [Bool.forall_bool, and_comm]
  rfl

/-- If the cost is the first unknown, labelling gives the solutions by rising cost, and those of the
same cost in the order of labelling. -/
theorem cost_first {n : ℕ} {V : Type*} [LinearOrder V] (cost : (Fin n → V) → V) (v w : Fin n → V) :
    Before (Fin.cons (cost v) v : Fin (n + 1) → V) (Fin.cons (cost w) w) ↔
      cost v < cost w ∨ cost v = cost w ∧ Before v w := Fin.pi_lex_lt_cons_cons (fun {_} => (· < ·))

/-- Among `4`, `2` and `7` first `4` is found, then `2`, and then nothing is better. -/
theorem best_example : Improves (fun n : ℕ => OrderDual.toDual {n}) {4, 2, 7} id ⊤
    (OrderDual.toDual (Set.univ : Set ℕ)) (2 : ℕ) [4, 2] := by
  refine .better ⟨Set.subset_univ _, by simp⟩ (WithTop.coe_lt_top _)
    (.better ⟨Set.subset_univ _, by simp⟩ (WithTop.coe_lt_coe.mpr (by decide)) (.done ?_))
  rintro w ⟨-, rfl | rfl | rfl⟩ <;> exact WithTop.coe_le_coe.mpr (by decide)

/-- It cannot stop at `4`. -/
theorem not_best {last : WithTop ℕ} : ¬ Improves (fun n : ℕ => OrderDual.toDual {n}) {4, 2, 7} id ⊤
    (OrderDual.toDual (Set.univ : Set ℕ)) last [4] := fun search =>
  absurd ((improves_best search).1 4 rfl |>.2 2 ⟨Set.subset_univ _, by simp⟩) (by decide)

end Examples

end Mettapedia.Machines.ConstraintPropagation.Labelling
