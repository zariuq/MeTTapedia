module

public import Mettapedia.Machines.ConstraintPropagation.LinearSums

/-!
# The truth value of a law

A law `C` gets an unknown truth value `b`, and `b` is true exactly where `C` holds (`truth`). It
needs one propagator for `C` and one for the opposite of `C`, here `side true` and `side false`.

* A truth value goes if its side finds a contradiction (`judge`). So `b` becomes true if the
  opposite of `C` fails, and false if `C` fails. This alone has the right law with both halves
  (`judge_rests`).
* If one truth value is left, its side is used (`useSide`). This has one half only
  (`useSide_rests`), and together with `judge` the law stays the right one (`parts_rest_iff`).
* With the strongest propagator on each side, to judge once and then to use the side that is left
  gives all that follows for `b` and for the unknowns of `C` (`one_pass`). For sets of values this needs
  two things (`one_pass_domains`). At least one truth value is left at the beginning
  (`no_truth_left`), and `b` is not itself an unknown of `C`. If it is one, as in `b ↔ (b = false)`,
  nobody sees the contradiction (`own_truth_not_seen`). For other kinds of knowledge it has to say all
  that its open worlds have in common, if there is one.
* While both truth values are left, nothing follows for the unknowns of `C`, whatever the
  propagators are (`open_truth_says_nothing`).

For a linear inequality both sides are the strongest and look at ends only (`atMost_compl`). For an
equation the side of `C` consists of two inequalities (`chain_rests`), and the other side is a
disequation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.TruthValues

open RestingPoints

section Parts

variable {W S : Type*} [PartialOrder S] (point : W → S)

/-- What is known about a truth value, and about the unknowns of the law. -/
abbrev Judged (S : Type*) := (Set Bool)ᵒᵈ × S

/-- A truth value and a world. -/
def paired (w : Bool × W) : Judged S := (OrderDual.toDual {w.1}, point w.2)

/-- The worlds of `C`, or the others. -/
def sideOf (C : Set W) (b : Bool) : Set W := if b then C else Cᶜ

/-- The truth value is true exactly where `C` holds. -/
def truth (C : Set W) : Set (Bool × W) := {w | w.1 = true ↔ w.2 ∈ C}

variable {point} {C : Set W}

theorem mem_truth {b : Bool} {w : W} : (b, w) ∈ truth C ↔ w ∈ sideOf C b := by
  cases b <;> simp [truth, sideOf]

theorem mem_open_paired {k : Judged S} {b : Bool} {w : W} :
    (b, w) ∈ Open (paired point) k ↔ b ∈ k.1.ofDual ∧ w ∈ Open point k.2 :=
  and_congr Set.singleton_subset_iff Iff.rfl

theorem paired_apart (apart : Apart point) : Apart (paired point) := fun _ _ below =>
  Prod.ext (Set.singleton_subset_singleton.mp below.1).symm (apart _ _ below.2)

variable (point) (side : Bool → Propagator S)

/-- A truth value goes if its side finds a contradiction. -/
def judge : Propagator (Judged S) where
  apply k := (OrderDual.toDual {b ∈ k.1.ofDual | (Open point ((side b).apply k.2)).Nonempty}, k.2)
  monotone_apply _ _ more := ⟨fun b here => ⟨more.1 here.1,
    here.2.mono (open_antitone point ((side b).monotone_apply more.2))⟩, more.2⟩
  le_apply _ := ⟨fun _ here => here.1, le_rfl⟩

omit point in
open Classical in
/-- If the other truth value is gone, the side of `b` is used. -/
noncomputable def useSide (b : Bool) : Propagator (Judged S) where
  apply k := (k.1, if (!b) ∈ k.1.ofDual then k.2 else (side b).apply k.2)
  monotone_apply k l more := by
    refine ⟨more.1, ?_⟩
    by_cases early : (!b) ∈ k.1.ofDual
    · by_cases late : (!b) ∈ l.1.ofDual
      · simpa [early, late] using more.2
      · simpa [early, late] using more.2.trans ((side b).le_apply _)
    · have late : (!b) ∉ l.1.ofDual := fun h => early (more.1 h)
      simpa [early, late] using (side b).monotone_apply more.2
  le_apply k := by
    refine ⟨le_rfl, ?_⟩
    by_cases both : (!b) ∈ k.1.ofDual
    · simp [both]
    · simpa [both] using (side b).le_apply k.2

variable {side}

omit point in
/-- What `useSide` does if the other truth value is gone. -/
theorem useSide_gone {b : Bool} {k : Judged S} (gone : (!b) ∉ k.1.ofDual) :
    (useSide side b).apply k = (k.1, (side b).apply k.2) := Prod.ext rfl (ite_eq_right gone)

/-- To judge alone has the right law with both halves. -/
theorem judge_rests (apart : Apart point) (own : ∀ b, rests point (side b).apply = sideOf C b) :
    rests (paired point) (judge point side).apply = truth C := by
  refine Set.ext fun v => ?_
  obtain ⟨b, w⟩ := v
  rw [mem_truth, ← own b]
  constructor
  · intro quiet
    have stays : b ∈ ((judge point side).apply (paired point (b, w))).1.ofDual := by
      rw [show (judge point side).apply (paired point (b, w)) = paired point (b, w) from quiet]
      exact Set.mem_singleton b
    obtain ⟨v, above⟩ := stays.2
    obtain rfl := apart w v (((side b).le_apply _).trans above)
    exact le_antisymm above ((side b).le_apply _)
  · refine fun quiet => Prod.ext (Set.Subset.antisymm (fun _ here => here.1) fun c here => ?_) rfl
    obtain rfl : c = b := here
    exact ⟨rfl, w, (show (side c).apply (point w) = point w from quiet).le⟩

/-- To use a side has one half: it refuses this truth value where the law does not have it. -/
theorem useSide_rests (own : ∀ b, rests point (side b).apply = sideOf C b) (b : Bool) :
    rests (paired point) (useSide side b).apply = {w | w.1 = b → w.2 ∈ sideOf C b} := by
  refine Set.ext fun v => ?_
  obtain ⟨c, w⟩ := v
  rw [Set.mem_ofPred_eq, ← own b]
  by_cases same : c = b
  · subst same
    have gone : (!c) ∉ (paired point (c, w)).1.ofDual := by cases c <;> simp [paired]
    simp only [rests, useSide, gone, ite_false, Set.mem_ofPred_eq, true_imp_iff]
    exact ⟨fun quiet => congrArg Prod.snd quiet, fun quiet => Prod.ext rfl quiet⟩
  · have there : (!b) ∈ (paired point (c, w)).1.ofDual := by
      cases b <;> cases c <;> simp_all [paired]
    simp [rests, useSide, there, same]

/-- The three together: to judge, and to use each side. -/
noncomputable def parts (point : W → S) (side : Bool → Propagator S) :
    Option Bool → Propagator (Judged S)
  | none => judge point side
  | some b => useSide side b

/-- All three rest at a solved case exactly if the truth value is the right one. -/
theorem parts_rest_iff (apart : Apart point) (own : ∀ b, rests point (side b).apply = sideOf C b)
    (b : Bool) (w : W) :
    Quiescent (parts point side) (paired point (b, w)) ↔ (b = true ↔ w ∈ C) := by
  constructor
  · intro quiet
    have here : (b, w) ∈ rests (paired point) (judge point side).apply := quiet none
    exact (judge_rests point apart own ▸ here : (b, w) ∈ truth C)
  · intro right
    have right : w ∈ sideOf C b := mem_truth.mp right
    rintro (_ | c)
    · exact (judge_rests point apart own ▸ mem_truth.mpr right :
        (b, w) ∈ rests (paired point) (judge point side).apply)
    · exact (useSide_rests point own c ▸ (fun same => same ▸ right) :
        (b, w) ∈ rests (paired point) (useSide side c).apply)

/-- One propagator after the other: the laws of both. -/
def chain (p q : Propagator S) : Propagator S where
  apply s := q.apply (p.apply s)
  monotone_apply _ _ more := q.monotone_apply (p.monotone_apply more)
  le_apply s := (p.le_apply s).trans (q.le_apply _)

theorem chain_rests (p q : Propagator S) :
    rests point (chain p q).apply = rests point p.apply ∩ rests point q.apply := by
  refine Set.ext fun w => ⟨fun quiet => ?_, fun ⟨first, second⟩ => ?_⟩
  · have quiet : q.apply (p.apply (point w)) = point w := quiet
    have first : p.apply (point w) = point w :=
      le_antisymm ((q.le_apply _).trans_eq quiet) (p.le_apply _)
    exact ⟨first, by rwa [first] at quiet⟩
  · change q.apply (p.apply (point w)) = point w
    rw [show p.apply (point w) = point w from first]
    exact second

end Parts

section Strongest

variable {W S : Type*} [CompleteLattice S] (point : W → S) (C : Set W)

/-- With the strongest propagator on each side. -/
def strongestSide (b : Bool) : Propagator S := common point (sideOf C b)

/-- While both truth values are open nothing follows for the unknowns of the law. What one case and
the other have in common was known before. -/
theorem open_truth_says_nothing {side : Bool → Propagator S}
    (keeps : ∀ b, Keeps point (sideOf C b) (side b).apply) {s : S} (tight : Tight point s) :
    (side true).apply s ⊓ (side false).apply s = s := by
  refine le_antisymm (tight _ fun w possible => ?_)
    (le_inf ((side true).le_apply s) ((side false).le_apply s))
  by_cases here : w ∈ C
  · exact inf_le_left.trans (keeps true s ⟨possible, here⟩)
  · exact inf_le_right.trans (keeps false s ⟨possible, here⟩)

variable {point C}

/-- With the strongest sides a truth value stays exactly if its case is still possible. So `b`
becomes true when `C` holds in all open worlds, and false when it holds in none. -/
theorem judge_strongest (consistent : ∀ w, point w ≠ ⊤) (k : Judged S) (b : Bool) :
    b ∈ ((judge point (strongestSide point C)).apply k).1.ofDual ↔
      b ∈ k.1.ofDual ∧ (Open point k.2 ∩ sideOf C b).Nonempty := by
  refine and_congr_right fun _ => ⟨fun some_ => ?_, fun ⟨w, h⟩ => ⟨w, common_keeps point _ _ h⟩⟩
  by_contra none
  rw [Set.not_nonempty_iff_eq_empty] at none
  rw [strongestSide, common_eq_top point none] at some_
  exact some_.elim fun w top => consistent w (top_le_iff.mp top)

/-- To judge once and then to use the side that is left gives all that follows. -/
theorem one_pass (apart : Apart point) (consistent : ∀ w, point w ≠ ⊤) {k : Judged S}
    (left : k.1.ofDual.Nonempty) (tight : (Open point k.2).Nonempty → Tight point k.2) :
    run (parts point (strongestSide point C)) [none, some true, some false] k =
      (common (paired point) (truth C)).apply k := by
  classical
  have own (b : Bool) : rests point (strongestSide point C b).apply = sideOf C b :=
    common_rests point apart consistent _
  have keeps := common_keeps (paired point) (truth C) k
  have found {b : Bool} {w : W} (hb : b ∈ k.1.ofDual) (possible : w ∈ Open point k.2)
      (right : w ∈ sideOf C b) :
      b ∈ ((common (paired point) (truth C)).apply k).1.ofDual ∧
        w ∈ Open point ((common (paired point) (truth C)).apply k).2 :=
    mem_open_paired.mp (keeps ⟨mem_open_paired.mpr ⟨hb, possible⟩, mem_truth.mpr right⟩)
  refine le_antisymm (common_strongest (paired point)
    (f := fun k => run (parts point (strongestSide point C)) [none, some true, some false] k)
    (fun k w h => run_le_fixed _ _ h.1 ((parts_rest_iff point apart own w.1 w.2).mpr h.2)) k)
    (Prod.le_def.mpr ⟨fun b here => ?_, ?_⟩)
  · obtain ⟨hb, some_⟩ : b ∈ k.1.ofDual ∧
      (Open point ((strongestSide point C b).apply k.2)).Nonempty := here
    by_contra gone
    have none : Open point k.2 ∩ sideOf C b = ∅ :=
      Set.eq_empty_of_forall_notMem fun w h => gone (found hb h.1 h.2).1
    rw [strongestSide, common_eq_top point none] at some_
    exact some_.elim fun w top => consistent w (top_le_iff.mp top)
  · have used {b : Bool} (hb : b ∈ k.1.ofDual) :
        ((common (paired point) (truth C)).apply k).2 ≤ (strongestSide point C b).apply k.2 :=
      (le_common_iff point).mpr fun w h => (found hb h.1 h.2).2
    have failed {b : Bool}
        (contradictory : ¬ (Open point ((strongestSide point C b).apply k.2)).Nonempty) :
        (strongestSide point C b).apply k.2 = ⊤ := by
      refine top_le_iff.mp (common_tight point _ k.2 ⊤ ?_)
      rw [Set.not_nonempty_iff_eq_empty] at contradictory
      exact contradictory.subset.trans (Set.empty_subset _)
    simp only [run, parts, judge, useSide, Bool.not_true, Bool.not_false, OrderDual.ofDual_toDual]
    by_cases yes : true ∈
        {b ∈ k.1.ofDual | (Open point ((strongestSide point C b).apply k.2)).Nonempty} <;>
      by_cases no : false ∈
        {b ∈ k.1.ofDual | (Open point ((strongestSide point C b).apply k.2)).Nonempty} <;>
      simp only [yes, no, ite_true, ite_false]
    · refine tight (yes.2.mono (open_antitone point ((strongestSide point C true).le_apply _))) _
        fun w possible => ?_
      by_cases here : w ∈ C
      · exact (found yes.1 possible here).2
      · exact (found no.1 possible here).2
    · exact used yes.1
    · exact used no.1
    · suffices (strongestSide point C false).apply ((strongestSide point C true).apply k.2) = ⊤ from
        this ▸ le_top
      obtain ⟨b, hb⟩ := left
      cases b with
      | true =>
        rw [failed fun h => yes ⟨hb, h⟩]
        exact top_le_iff.mp ((strongestSide point C false).le_apply ⊤)
      | false =>
        refine top_le_iff.mp ((failed fun h => no ⟨hb, h⟩).symm.trans_le ?_)
        exact (strongestSide point C false).monotone_apply ((strongestSide point C true).le_apply _)

/-- For sets of values it is enough that a truth value is left. If one of the sets is empty, both sides fail. -/
theorem one_pass_domains {Q : Type*} [Nonempty Q] {V : Q → Type*} {C : Set (∀ q, V q)}
    {k : Judged (Domains V)} (left : k.1.ofDual.Nonempty) :
    run (parts single (strongestSide single C)) [none, some true, some false] k =
      (common (paired single) (truth C)).apply k :=
  one_pass single_apart single_consistent left fun ⟨_, possible⟩ =>
    tight_domains fun q => ⟨_, mem_open.mp possible q⟩

end Strongest

section Examples

open LinearSums

/-- The opposite of a linear inequality is again one. So both sides look at ends only and are the
strongest (`trim_eq_common`). -/
theorem atMost_compl {Q : Type*} [Fintype Q] (a : Q → ℤ) (b : ℤ) :
    sideOf (atMost a b) false = atMost (-a) (-(b + 1)) := by
  ext w
  rw [atMost_neg]
  change ¬ (∑ q, a q * w q ≤ b) ↔ _
  omega

/-- The opposite of an equation is a disequation, by definition. -/
theorem equals_compl {Q : Type*} [Fintype Q] (a : Q → ℤ) (b : ℤ) :
    sideOf (equals a b) false = differs a b := rfl

/-- The side of an equation: its two inequalities, one after the other. -/
theorem equation_side {Q : Type*} [Fintype Q] [Nonempty Q] (a : Q → ℤ) (b : ℤ) :
    rests single (chain (equation a b false) (equation a b true)).apply =
      sideOf (equals a b) true := by
  rw [chain_rests, show sideOf (equals a b) true = equals a b from rfl, equals_eq_inter]
  congr 1 <;> exact domains_rests _

/-- `b ↔ x ≤ 3` with `x` from `0` to `2`: `b` becomes true, and `x` keeps its values. -/
theorem judged_example :
    let k : Judged (Sets (Fin 1)) := (OrderDual.toDual Set.univ, OrderDual.toDual ![Set.Icc 0 2])
    let after := run (parts single (strongestSide single (atMost ![1] 3))) [none, some true, some false] k
    after.1.ofDual = {true} ∧ after.2 = k.2 := by
  intro k after
  have same : after = (common (paired single) (truth (atMost ![1] 3))).apply k :=
    one_pass_domains (show k.1.ofDual.Nonempty from Set.univ_nonempty)
  have holds (x : ℤ) (low : 0 ≤ x) (high : x ≤ 2) :
      (true, ![x]) ∈ Open (paired single) k ∩ truth (atMost ![1] 3) := by
    refine ⟨mem_open_paired.mpr ⟨Set.mem_univ _, mem_open.mpr fun q => ?_⟩, mem_truth.mpr ?_⟩
    · fin_cases q
      exact ⟨low, high⟩
    · change ∑ q, ![1] q * ![x] q ≤ 3
      simpa using high.trans (by decide)
  have keeps := common_keeps (paired single) (truth (atMost ![1] 3)) k
  constructor
  · refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun b here => ?_⟩
    · rw [same]
      exact (mem_open_paired.mp (keeps (holds 0 le_rfl (by decide)))).1
    · by_contra wrong
      obtain rfl : b = false := by simpa using wrong
      obtain ⟨-, w, possible⟩ : _ ∧ (Open single
        ((strongestSide single (atMost ![1] 3) false).apply k.2)).Nonempty := here
      have none : Open single k.2 ∩ sideOf (atMost ![1] 3) false = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun w h => h.2 ?_
        have high : w 0 ≤ 2 := (mem_open.mp h.1 0).2
        change ∑ q, ![1] q * w q ≤ 3
        simpa using high.trans (by decide)
      rw [strongestSide, common_eq_top single none] at possible
      exact single_consistent w (top_le_iff.mp possible)
  · refine le_antisymm (fun q v here => ?_) (same ▸ ((common _ _).le_apply k).2)
    rw [same]
    fin_cases q
    exact mem_open.mp (mem_open_paired.mp (keeps (holds v here.1 here.2))).2 0

/-- **A truth value has to be left at the beginning.** If there is none, the knowledge is contradictory already.
But for `x = y` with two values each, neither side finds anything, so the sets stay as they are. -/
theorem no_truth_left :
    let C : Set (Fin 2 → Bool) := {w | w 0 = w 1}
    let k : Judged (Domains fun _ : Fin 2 => Bool) :=
      (OrderDual.toDual ∅, OrderDual.toDual fun _ => Set.univ)
    run (parts single (strongestSide single C)) [none, some true, some false] k = k ∧
      (common (paired single) (truth C)).apply k = ⊤ ∧ k ≠ ⊤ := by
  intro C k
  let all : Domains fun _ : Fin 2 => Bool := OrderDual.toDual fun _ => Set.univ
  have silent (b : Bool) : (strongestSide single C b).apply all = all := by
    refine le_antisymm (fun q v _ => ?_) ((strongestSide single C b).le_apply _)
    refine (domain_consistency _ all q v).mpr ⟨fun i => if b || i == q then v else !v, ?_,
      fun _ => Set.mem_univ _, by simp⟩
    cases b <;> fin_cases q <;> cases v <;> simp [sideOf, C]
  have none : Open (paired single) k ∩ truth C = ∅ :=
    Set.eq_empty_of_forall_notMem fun w h => (mem_open_paired.mp h.1).1.elim
  refine ⟨?_, common_eq_top _ none, fun same => ?_⟩
  · set j := (judge single (strongestSide single C)).apply k with judged
    have gone (b : Bool) : b ∉ j.1.ofDual := fun here => here.1.elim
    have same : j = k := Prod.ext (Set.Subset.antisymm (fun _ here => here.1.elim) (Set.empty_subset _)) rfl
    have used (b : Bool) : (useSide (strongestSide single C) b).apply j = j := by
      rw [useSide_gone (gone _)]
      exact Prod.ext rfl (silent b)
    change (useSide (strongestSide single C) false).apply
      ((useSide (strongestSide single C) true).apply j) = k
    rw [used, used, same]
  · have stays : true ∈ (⊤ : Judged (Domains fun _ : Fin 2 => Bool)).2.ofDual 0 := by
      rw [← same]
      exact Set.mem_univ true
    exact stays

/-- `b ↔ (b = false)` has no solution. If the `b` inside is treated like any other unknown, nothing
is found. -/
theorem own_truth_not_seen :
    let point : Bool → (Set Bool)ᵒᵈ := fun b => OrderDual.toDual {b}
    let k : Judged (Set Bool)ᵒᵈ := (OrderDual.toDual Set.univ, OrderDual.toDual Set.univ)
    run (parts point (strongestSide point {b | b = false})) [none, some true, some false] k = k ∧
      ¬ ∃ b : Bool, (b, b) ∈ truth {b | b = false} := by
  intro point k
  have apart : Apart point := fun v w below => (Set.singleton_subset_singleton.mp below).symm
  have consistent (w : Bool) : point w ≠ ⊤ := fun same => Set.singleton_ne_empty w same
  have full : Tight point k.2 := fun t above v _ =>
    Set.singleton_subset_iff.mp (above (show k.2 ≤ point v from Set.subset_univ _))
  refine ⟨?_, by simp [truth]⟩
  rw [one_pass apart consistent (show k.1.ofDual.Nonempty from Set.univ_nonempty) fun _ => full]
  refine le_antisymm (Prod.le_def.mpr ⟨fun b _ => ?_, fun b _ => ?_⟩) ((common _ _).le_apply k)
  · exact (mem_open_paired.mp (common_keeps (paired point) (truth {b | b = false}) k
      (show (b, !b) ∈ _ from
        ⟨⟨Set.subset_univ _, Set.subset_univ _⟩, by cases b <;> simp [truth]⟩))).1
  · exact Set.singleton_subset_iff.mp (mem_open_paired.mp (common_keeps (paired point)
      (truth {b | b = false}) k (show (!b, b) ∈ _ from
        ⟨⟨Set.subset_univ _, Set.subset_univ _⟩, by cases b <;> simp [truth]⟩))).2

end Examples

end Mettapedia.Machines.ConstraintPropagation.TruthValues
