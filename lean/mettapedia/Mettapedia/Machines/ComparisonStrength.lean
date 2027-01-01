module

public import Mathlib.Order.Lattice
public import Mathlib.Data.List.Pairwise

/-!
# Keeping one representative of repeated comparisons

Each occurrence exposes a set of observations. Two occurrences need
agree only on what they both expose. A larger grade makes a stronger
comparison available. After a successful comparison one may forget
an occurrence exactly when every future observation it could share
is available from the retained one. The converse is uniform over all
families of equivalences with the given order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ComparisonStrength

variable {G X : Type} [SemilatticeInf G]

structure Tests (G X : Type) [SemilatticeInf G] where
  agree : G → X → X → Prop
  equiv : ∀ g, Equivalence (agree g)
  restrict : ∀ {g h x y}, g ≤ h → agree h x y → agree g x y

variable (T : Tests G X) {a b c : G} {x y z : X}

/-- Is the comparison at b sufficient to replace the one at a
when the next occurrence has grade c? -/
theorem through (covers : a ⊓ c ≤ b) (first : T.agree (a ⊓ b) x y)
    (second : T.agree (b ⊓ c) y z) : T.agree (a ⊓ c) x z :=
  (T.equiv _).trans (T.restrict (le_inf inf_le_left covers) first)
    (T.restrict (le_inf covers inf_le_right) second)

/-- A single observable bit at a selected threshold. -/
def bit (atLeast : G) : Tests G Bool where
  agree g u v := atLeast ≤ g → u = v
  equiv _ := ⟨fun _ _ => rfl, fun h yes => (h yes).symm, fun h k yes => (h yes).trans (k yes)⟩
  restrict le h yes := h (yes.trans le)

theorem through_iff (a b c : G) :
    (∀ (Y : Type) (tests : Tests G Y) (u v w : Y),
      tests.agree (a ⊓ b) u v → tests.agree (b ⊓ c) v w → tests.agree (a ⊓ c) u w) ↔
      a ⊓ c ≤ b := by
  constructor
  · intro valid
    by_contra missing
    have impossible := valid Bool (bit (a ⊓ c)) false true true
      (fun h => (missing (h.trans inf_le_right)).elim) (fun _ => rfl)
    exact Bool.false_ne_true (impossible le_rfl)
  · intro covers Y tests u v w
    exact through tests covers

theorem any_future (a b : G) : (∀ c, a ⊓ c ≤ b) ↔ a ≤ b := by
  constructor
  · intro h
    simpa using h a
  · exact fun h _ => inf_le_left.trans h

variable (grade : X → G)

def compatible (x y : X) := T.agree (grade x ⊓ grade y) x y

theorem compatible_symm (ok : compatible T grade x y) : compatible T grade y x := by
  unfold compatible
  rw [inf_comm]
  exact (T.equiv _).symm ok

variable (prefer : X → X → Bool)

/-- Select one of the occurrences. No ability to construct a new
value at their join is assumed. -/
def keep (x y : X) := if prefer x y then y else x

def scan : X → List X → Prop
  | _, [] => True
  | x, y :: rest => compatible T grade x y ∧ scan (keep prefer x y) rest

/-- The order condition is local to the future of each choice. -/
def permitted : X → List X → Prop
  | _, [] => True
  | x, y :: rest =>
    (∀ z ∈ rest, grade x ⊓ grade z ≤ grade (keep prefer x y) ∧
                  grade y ⊓ grade z ≤ grade (keep prefer x y)) ∧
    permitted (keep prefer x y) rest

theorem scan_iff {xs : List X} (allowed : permitted grade prefer x xs) :
    scan T grade prefer x xs ↔ (x :: xs).Pairwise (compatible T grade) := by
  induction xs generalizing x with
  | nil => simp [scan]
  | cons y rest ih =>
    obtain ⟨choice,next⟩ := allowed
    rw [scan,ih next]
    simp only [List.pairwise_cons]
    constructor
    · rintro ⟨xy,all,later⟩
      cases picked : prefer x y with
      | false =>
        simp only [keep,picked,Bool.false_eq_true,ite_false] at choice all
        refine ⟨List.forall_mem_cons.mpr ⟨xy,all⟩, ?_,later⟩
        intro z h
        exact through T (choice z h).2 (compatible_symm T grade xy) (all z h)
      | true =>
        simp only [keep,picked,ite_true] at choice all
        refine ⟨List.forall_mem_cons.mpr ⟨xy,?_⟩,all,later⟩
        intro z h
        exact through T (choice z h).1 xy (all z h)
    · rintro ⟨xs,ys,later⟩
      obtain ⟨xy,xs⟩ := List.forall_mem_cons.mp xs
      exact ⟨xy,by unfold keep; split <;> assumption,later⟩

/-- For unrestricted future inputs it suffices to retain the larger
grade whenever two occurrences are compared. -/
theorem permitted_of_max (maximal : ∀ u v, grade u ≤ grade (keep prefer u v) ∧
    grade v ≤ grade (keep prefer u v)) (x : X) (xs : List X) : permitted grade prefer x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have choice := maximal x y
    exact ⟨fun _ _ => ⟨inf_le_left.trans choice.1, inf_le_left.trans choice.2⟩, ih _⟩

/-- A single value with which every observation agrees, at the
full grade of that observation. The witness need not have occurred
in the input. -/
def common (xs : List X) (w : X) := ∀ x ∈ xs, T.agree (grade x) x w

theorem pairs_of_common {xs : List X} {w : X} (valid : common T grade xs w) :
    xs.Pairwise (compatible T grade) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first,others⟩ := List.forall_mem_cons.mp valid
    apply List.pairwise_cons.mpr
    refine ⟨fun y used => ?_,ih others⟩
    exact (T.equiv _).trans (T.restrict inf_le_left first)
      (T.restrict inf_le_right ((T.equiv _).symm (others y used)))

theorem every_pair {xs : List X} (all : xs.Pairwise (compatible T grade)) :
    ∀ x ∈ xs, ∀ y ∈ xs, compatible T grade x y := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp all
    intro x hx y hy
    rcases List.mem_cons.mp hx with eq | inside
    · subst x
      rcases List.mem_cons.mp hy with eq | next
      · subst y
        exact (T.equiv _).refl _
      · exact first y next
    · rcases List.mem_cons.mp hy with eq | next
      · subst y
        exact compatible_symm T grade (first x inside)
      · exact ih tail x inside y next

def representative : X → List X → X
  | x, [] => x
  | x, y :: rest => representative (keep prefer x y) rest

def comparisons : X → List X → List (X × X)
  | _, [] => []
  | x, y :: rest => (x,y) :: comparisons (keep prefer x y) rest

theorem comparison_count (x : X) (xs : List X) :
    (comparisons prefer x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => rw [comparisons,List.length_cons,ih,List.length_cons]

theorem comparisons_iff (x : X) (xs : List X) :
    (∀ pair ∈ comparisons prefer x xs, compatible T grade pair.1 pair.2) ↔ scan T grade prefer x xs := by
  induction xs generalizing x with
  | nil => simp [comparisons,scan]
  | cons y ys ih => rw [comparisons,List.forall_mem_cons,ih,scan]

variable (maximal : ∀ u v, grade u ≤ grade (keep prefer u v) ∧ grade v ≤ grade (keep prefer u v))
include maximal

theorem greatest (x : X) (xs : List X) :
    representative prefer x xs ∈ x :: xs ∧
    ∀ a ∈ x :: xs, grade a ≤ grade (representative prefer x xs) := by
  induction xs generalizing x with
  | nil => simp [representative]
  | cons y ys ih =>
    rw [representative]
    obtain ⟨hit,all⟩ := ih (keep prefer x y)
    obtain ⟨top,rest⟩ := List.forall_mem_cons.mp all
    obtain ⟨one,two⟩ := maximal x y
    refine ⟨?_,List.forall_mem_cons.mpr ⟨one.trans top,
      List.forall_mem_cons.mpr ⟨two.trans top,rest⟩⟩⟩
    rcases List.mem_cons.mp hit with eq | later
    · rw [eq]
      unfold keep
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later)

theorem scan_common (x : X) (xs : List X) :
    scan T grade prefer x xs ↔ common T grade (x :: xs) (representative prefer x xs) := by
  rw [scan_iff T grade prefer (permitted_of_max grade prefer maximal x xs)]
  refine ⟨?_,pairs_of_common T grade⟩
  intro pairs a hit
  obtain ⟨chosen,higher⟩ := greatest grade prefer maximal x xs
  have cmp := every_pair T grade pairs a hit _ chosen
  rwa [compatible,inf_eq_left.mpr (higher a hit)] at cmp

theorem scan_iff_exists (x : X) (xs : List X) :
    scan T grade prefer x xs ↔ ∃ w, common T grade (x :: xs) w := by
  refine ⟨fun yes => ⟨_,(scan_common T grade prefer maximal x xs).mp yes⟩, ?_⟩
  rintro ⟨w,ok⟩
  exact (scan_iff T grade prefer (permitted_of_max grade prefer maximal x xs)).mpr
    (pairs_of_common T grade ok)

end Mettapedia.Machines.ComparisonStrength
