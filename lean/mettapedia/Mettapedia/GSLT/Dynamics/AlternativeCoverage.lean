module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.List.Basic

/-!
# Exact memory for a family of alternative-route questions

An occurrence with several accepted routes is counted once, not once per
route. On any downward closed menu of questions, all union counts determine
and are determined by the intersection counts on nonempty subquestions.
The alphabet, the number of sources and the arity are unrestricted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.AlternativeCoverage

variable {P : Type*} [DecidableEq P]
abbrev Rows (P : Type*) := List (Finset P)

def hits (ds : Rows P) (s : Finset P) :=
  (ds.filter fun d => decide (¬Disjoint s d)).length

def joint (ds : Rows P) (s : Finset P) :=
  (ds.filter fun d => decide (s ⊆ d)).length

def through (ds : Rows P) (p : P) :=
  ds.filter fun d => decide (p ∈ d)

@[simp] theorem hits_single (ds : Rows P) (p : P) :
    hits ds {p} = (through ds p).length := by simp [hits, through]

@[simp] theorem joint_single (ds : Rows P) (p : P) :
    joint ds {p} = (through ds p).length := by simp [joint, through]

theorem joint_insert (ds : Rows P) (p : P) (s : Finset P) :
    joint ds (insert p s) = joint (through ds p) s := by
  simp [joint, through, List.filter_filter, Finset.insert_subset_iff, Bool.and_comm]

theorem peel (ds : Rows P) (p : P) (s : Finset P) :
    hits ds (insert p s) + hits (through ds p) s = hits ds s + hits ds {p} := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [hits, through] at ih ⊢
    by_cases h : p ∈ d <;> by_cases e : Disjoint s d <;>
      simp only [Finset.disjoint_insert_left, List.filter_cons, Finset.disjoint_singleton_left,
        h, e, not_true_eq_false, not_false_eq_true, false_and, true_and,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢ <;> omega

theorem pair_count (ds : Rows P) (p q : P) :
    hits ds {p,q} + joint ds {p,q} = joint ds {p} + joint ds {q} := by
  simpa only [hits_single, joint_insert, joint_single, Nat.add_comm] using peel ds p {q}

theorem reconstruct_joint (s : Finset P) (ds es : Rows P) (nonempty : s.Nonempty)
    (test : ∀ t ⊆ s, hits ds t = hits es t) : joint ds s = joint es s := by
  induction s using Finset.induction_on generalizing ds es with
  | empty => simp at nonempty
  | @insert p s _ ih =>
    have first := test {p} (by simp)
    by_cases small : s = ∅
    · subst s; simpa using first
    rw [joint_insert,joint_insert]
    apply ih _ _ (Finset.nonempty_iff_ne_empty.mpr small)
    intro t sub
    have same := test t (sub.trans (Finset.subset_insert _ _))
    have both := test (insert p t) (Finset.insert_subset_insert p sub)
    have h := peel ds p t
    rw [same, first, both, ← peel es p t] at h
    exact Nat.add_left_cancel h

theorem reconstruct_hits (s : Finset P) (ds es : Rows P)
    (test : ∀ t ⊆ s, t.Nonempty → joint ds t = joint es t) :
    hits ds s = hits es s := by
  induction s using Finset.induction_on generalizing ds es with
  | empty => simp [hits]
  | @insert p s _ ih =>
    have first : hits ds {p} = hits es {p} := by
      simpa using test {p} (by simp) (Finset.singleton_nonempty _)
    have rest := ih ds es fun t le => test t (le.trans (Finset.subset_insert _ _))
    have both : hits (through ds p) s = hits (through es p) s := by
      apply ih
      intro t le _
      rw [← joint_insert, ← joint_insert]
      exact test _ (Finset.insert_subset_insert p le) (Finset.insert_nonempty _ _)
    have h := peel ds p s
    rw [rest,first,both,← peel es p s] at h
    exact Nat.add_right_cancel h

/-- Uniform in the vocabulary. If the interface never asks a wider
question it need not pay for higher intersections. -/
theorem exact (menu : Set (Finset P)) (down : ∀ s ∈ menu, ∀ t ⊆ s, t ∈ menu)
    (ds es : Rows P) :
    (∀ s ∈ menu, hits ds s = hits es s) ↔
      ∀ s ∈ menu, s.Nonempty → joint ds s = joint es s := by
  exact ⟨fun h s hs ne => reconstruct_joint s ds es ne (fun t sub => h t (down s hs t sub)),
    fun h s hs => reconstruct_hits s ds es (fun t sub => h t (down s hs t sub))⟩

theorem addition (ds es : Rows P) (s : Finset P) :
    joint (ds ++ es) s = joint ds s + joint es s := by simp [joint]

theorem replace_one (before after : Rows P) (old new s : Finset P) :
    joint (before ++ new :: after) s + joint [old] s =
      joint (before ++ old :: after) s + joint [new] s := by
  have split (t : Finset P) : joint (t :: after) s = joint [t] s + joint after s :=
    addition [t] after s
  rw [addition, addition, split, split]
  omega

namespace Controls

def even : Rows (Fin 3) := [∅,{0,1},{0,2},{1,2}]
def odd : Rows (Fin 3) := [{0},{1},{2},{0,1,2}]

theorem wider_probe :
    (∀ i j, hits even {i,j} = hits odd {i,j}) ∧
    hits even {0,1,2} = 3 ∧ hits odd {0,1,2} = 4 := by
  decide

end Controls
end Mettapedia.GSLT.Dynamics.AlternativeCoverage
