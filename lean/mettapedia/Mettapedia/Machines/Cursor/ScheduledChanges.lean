module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta
public import Mettapedia.Machines.Step.Firing

/-!
# Comparing steps with a common effect on cardinality

The canonical scheduler compares successors by sorted atoms. If two
firings change the number of atoms by the same amount, the least atom
whose net change differs suffices. The common store cancels even if
the firings compete for one and the same copy. For unequal cardinality
the end of a word is observable and this cancellation can be false.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.ScheduledChanges

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.MultisetLexDelta
open Mettapedia.Machines.Step

variable {α : Type} [LinearOrder α]

/-- At the first disagreement, the state that has fewer copies of this
element has a later element, except when it is a proper prefix. -/
theorem later {s t : Multiset α} {x : α} (size : s.card = t.card)
    (earlier : ∀ a < x, s.count a = t.count a) (extra : t.count x < s.count x) :
    ∃ b ∈ t, x < b := by
  by_contra missing
  have sub : t ≤ s := by
    refine Multiset.le_iff_count.mpr fun a => ?_
    rcases lt_trichotomy a x with lt | rfl | gt
    · exact (earlier a lt).ge
    · exact extra.le
    · have h : a ∉ t := fun mem => missing ⟨a,mem,gt⟩
      simp [h]
  have same := Multiset.eq_of_le_of_card_le sub size.le
  rw [same] at extra
  exact lt_irrefl _ extra

theorem before_iff {s t : Multiset α} (size : s.card = t.card) :
    LexLt (toSortedList s) (toSortedList t) ↔
      ∃ x, (∀ a < x, s.count a = t.count a) ∧ t.count x < s.count x := by
  constructor
  · intro order
    have ne : s ≠ t := fun e => lexLt_irrefl _ (e ▸ order)
    obtain ⟨x,prior,diff⟩ := exists_min_diff ne
    refine ⟨x,prior,?_⟩
    rcases lt_or_gt_of_ne diff with lt | gt
    · obtain ⟨b,hb,hx⟩ := later size.symm (fun a h => (prior a h).symm) lt
      exact False.elim (not_lt_of_ge ((lexLt_iff_of_min_diff_lt prior lt).mp order b hb) hx)
    · exact gt
  · rintro ⟨x,prior,lt⟩
    exact (lexLt_iff_of_min_diff_gt prior lt).mpr (later size prior lt)

/-- Compare only the changes. Repeated outputs and repeated consumptions
are counted separately. No disjointness between the two proposals is
needed. -/
theorem compare_delta {s : Multiset α} {f g : Firing α}
    (a : f.Enabled s) (b : g.Enabled s)
    (equal : f.outputs.card + g.takes.card = g.outputs.card + f.takes.card) :
    LexLt (toSortedList (f.fire s)) (toSortedList (g.fire s)) ↔
      LexLt (toSortedList (f.outputs + g.takes)) (toSortedList (g.outputs + f.takes)) := by
  have left := Multiset.card_le_card a.1
  have right := Multiset.card_le_card b.1
  have size : (f.fire s).card = (g.fire s).card := by
    rw [Firing.fire,Firing.fire,Multiset.card_add,Multiset.card_add,
        Multiset.card_sub a.1,Multiset.card_sub b.1]
    omega
  have balance : (f.outputs + g.takes).card = (g.outputs + f.takes).card := by
    simpa only [Multiset.card_add] using equal
  rw [before_iff size,before_iff balance]
  apply exists_congr
  intro x
  simp only [Firing.fire,step_count_eq_iff a.1 b.1,step_count_lt_iff b.1 a.1]
  simp only [Multiset.count_add]

/-- The order on two independent enabled proposals is unchanged by
any intervening commits that leave both enabled. -/
theorem priority_stable {s t : Multiset α} {f g : Firing α}
    (fs : f.Enabled s) (gs : g.Enabled s) (ft : f.Enabled t) (gt : g.Enabled t)
    (equal : f.outputs.card + g.takes.card = g.outputs.card + f.takes.card) :
    LexLt (toSortedList (f.fire s)) (toSortedList (g.fire s)) ↔
      LexLt (toSortedList (f.fire t)) (toSortedList (g.fire t)) :=
  (compare_delta fs gs equal).trans (compare_delta ft gt equal).symm

/-- An empty output can precede a singleton by prefix. A common frame
containing a larger atom reverses that answer. -/
example : LexLt (toSortedList (0 : Multiset Nat)) (toSortedList {2}) ∧
    ¬ LexLt (toSortedList ({3} : Multiset Nat)) (toSortedList ({3} + {2})) := by
  constructor
  · exact (lexLt_iff_of_min_diff_lt (x := 2) (by intro a lt; simp [show a ≠ 2 by omega]) (by simp)).mpr
      (by simp)
  · intro order
    have h := (lexLt_iff_of_min_diff_lt (x := 2) (s₁ := ({3} : Multiset Nat))
      (s₂ := {3} + {2}) (by intro a lt; rw [Multiset.count_add]; simp [show a ≠ 2 by omega]) (by simp)).mp order
    exact (by have := h 3 (by simp); omega)

section Batch

/-- An eligible family of instances. No currently enabled instance can
lose its enabling conditions and then become enabled again through the
outputs of a peer. Hypotheses range over all instances of the program,
including those that have no matching occurrence in the entry store. -/
structure Isolated (program : Firing α → Prop) where
  positive : ∀ f, program f → ∀ a, ¬ f.absent a
  separate : ∀ f g, program f → program g → f.NoFeed g

def SingleUse (s : Multiset α) (f : Firing α) : Prop :=
  ∃ x ∈ f.takes, s.count x = f.takes.count x

/-- Sort this list once, using the effects of the two instances alone. -/
def InOrder (f g : Firing α) : Prop :=
  f.outputs.card + g.takes.card = g.outputs.card + f.takes.card ∧
  ¬ LexLt (toSortedList (g.outputs + f.takes)) (toSortedList (f.outputs + g.takes))

/-- The selected instance is minimal among all enabled choices, and
its suffix has the same property after publishing the result. The final
state admits no further instance. -/
inductive Canonical (program : Firing α → Prop) : Multiset α → List (Firing α) → Prop
  | halt {s} : (∀ f, program f → ¬f.Enabled s) → Canonical program s []
  | next {s f fs} : program f → f.Enabled s →
      (∀ g, program g → g.Enabled s →
         ¬ LexLt (toSortedList (g.fire s)) (toSortedList (f.fire s))) →
      Canonical program (f.fire s) fs → Canonical program s (f :: fs)

variable {program : Firing α → Prop} {s : Multiset α} {f g : Firing α}

theorem Isolated.before (rules : Isolated program)
    (fp : program f) (gp : program g) (en : g.Enabled (f.fire s)) : g.Enabled s := by
  obtain ⟨consumed,observed,_⟩ := (Firing.enabled_iff_count ..).mp en
  refine (Firing.enabled_iff_count ..).mpr ⟨fun a => ?_,fun a mem => ?_,
    fun a _ => rules.positive g gp a⟩
  · by_cases present : a ∈ f.outputs
    · simp [(rules.separate f g fp gp a present).1]
    · have h := consumed a
      rw [Firing.count_fire,Multiset.count_eq_zero_of_notMem present] at h
      omega
  · have absent : a ∉ f.outputs :=
      fun h => (rules.separate f g fp gp a h).2 mem
    have h := observed a mem
    rw [Firing.count_fire,Multiset.count_eq_zero_of_notMem absent] at h
    omega

theorem Isolated.spent (rules : Isolated program) (fp : program f)
    (uses : SingleUse s f) : ¬ f.Enabled (f.fire s) := by
  obtain ⟨a,ha,all⟩ := uses
  have absent : a ∉ f.outputs := fun h => (rules.separate f f fp fp a h).1 ha
  intro en
  have h := Multiset.count_le_of_le a en.1
  have lt := Multiset.count_pos.mpr ha
  rw [Firing.count_fire,all,Multiset.count_eq_zero_of_notMem absent] at h
  omega

theorem still_single (en : g.Enabled (f.fire s)) (apart : f.NoFeed g)
    (uses : SingleUse s g) : SingleUse (f.fire s) g := by
  obtain ⟨a,ha,all⟩ := uses
  have absent : a ∉ f.outputs := fun h => (apart a h).1 ha
  have h := Multiset.count_le_of_le a en.1
  refine ⟨a,ha,?_⟩
  rw [Firing.count_fire,Multiset.count_eq_zero_of_notMem absent] at h ⊢
  omega

/-- A new scan after each firing has exactly the old choices minus
the consumed one. The order of the remaining list stays valid. -/
theorem scheduled {fs : List (Firing α)} (rules : Isolated program)
    (enumerated : ∀ h, program h ∧ h.Enabled s ↔ h ∈ fs)
    (once : ∀ h ∈ fs, SingleUse s h)
    (runs : ∀ gs, fs.Perm gs → Firing.Runs gs s)
    (sorted : fs.Pairwise InOrder) : Canonical program s fs := by
  induction fs generalizing s with
  | nil =>
    exact .halt fun _ hp en => List.not_mem_nil ((enumerated _).mp ⟨hp,en⟩)
  | cons h hs ih =>
    obtain ⟨hp,he⟩ := (enumerated h).mpr (List.mem_cons_self ..)
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    have suffix : ∀ gs, hs.Perm gs → Firing.Runs gs (h.fire s) :=
      fun gs perm => (runs (h :: gs) (perm.cons h)).2
    have enabled : ∀ g ∈ hs, g.Enabled (h.fire s) := by
      intro g mem
      obtain ⟨xs,ys,e⟩ := List.append_of_mem mem
      exact (suffix (g :: (xs ++ ys)) (by rw [e]; exact List.perm_middle)).1
    refine .next hp he ?_ (ih ?_ ?_ suffix tail)
    · intro g gp ge
      rcases List.mem_cons.mp ((enumerated g).mp ⟨gp,ge⟩) with rfl | mem
      · exact lexLt_irrefl _
      · have pair := first g mem
        exact fun order => pair.2 ((compare_delta ge he pair.1.symm).mp order)
    · intro g
      constructor
      · rintro ⟨gp,ge⟩
        have prev := (enumerated g).mp ⟨gp,rules.before hp gp ge⟩
        rcases List.mem_cons.mp prev with rfl | mem
        · exact (rules.spent hp (once _ (List.mem_cons_self ..)) ge).elim
        · exact mem
      · intro mem
        exact ⟨((enumerated g).mpr (List.mem_cons_of_mem _ mem)).1,enabled _ mem⟩
    · intro g mem
      have old := List.mem_cons_of_mem h mem
      exact still_single (enabled _ mem)
        (rules.separate _ _ hp ((enumerated g).mpr old).1) (once g old)

/-- A wave of independent firings is enough to justify all permutations.
The observable trace still consists of single steps. -/
theorem canonical_wave {fs : List (Firing α)} (rules : Isolated program)
    (enumerated : ∀ h, program h ∧ h.Enabled s ↔ h ∈ fs)
    (once : ∀ h ∈ fs, SingleUse s h) (wave : Firing.Wave fs s)
    (sorted : fs.Pairwise InOrder) : Canonical program s fs :=
  scheduled rules enumerated once
    (fun gs perm => (Firing.wave_runs gs s (Firing.wave_perm wave perm).1).1) sorted

end Batch

end Mettapedia.Machines.Cursor.ScheduledChanges
