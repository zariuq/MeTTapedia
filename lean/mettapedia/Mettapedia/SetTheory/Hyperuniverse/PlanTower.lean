module

public import Mettapedia.SetTheory.Hyperuniverse.PositivePlans
public import Mettapedia.SetTheory.Hyperuniverse.FiniteParameters

/-!
# Iterating positive comprehension

To use the results of one layer as parameters of the next, keep
a finite description of the members of each parameter. This can
be a plan, not just a list. The self test below uses the solution
of Y = X ∪ {Y} to avoid circular appeals to X ∈ X.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositivePlans

open PositiveTests
open Mettapedia.SetTheory.Profiles.ProfileGraphReadout.Presentations

variable {P Q : Type}

structure Basis (P : Type) extends Table P where
  expand : P → Plan P

structure Correct (k : Basis P) (v : P → N) : Prop extends Exact k.toTable v where
  expand : ∀ p, denote v (k.expand p) = v p

def named (k : Basis P) (a b : Plan P) :=
  b.singles.any fun p => equal k.toTable a (k.expand p)

def supplied (k : Basis P) (a : Plan P) (r : Cone P) :=
  r.terms.all (test k.toTable a)

def diagonal (k : Basis P) (a : Plan P) : Bool :=
  named k a a || a.cones.any (supplied k a)

def belongs (k : Basis P) (a b : Plan P) : Bool :=
  named k a b || b.cones.any fun r => (!r.loop || diagonal k a) && supplied k a r

variable {k : Basis P} {v : P → N}

theorem named_iff (h : Correct k v) (a b : Plan P) :
    named k a b = true ↔ ∃ p ∈ b.singles, v p = denote v a := by
  simp only [named,List.any_eq_true,equal_iff h.toExact,h.expand]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem supplied_iff (h : Correct k v) (a : Plan P) (r : Cone P) :
    supplied k a r = true ↔ ∀ p ∈ r.terms, member (v p) (denote v a) := by
  simp only [supplied,List.all_eq_true,test_iff h.toExact,mem_denote]

theorem diagonal_iff (h : Correct k v) (a : Plan P) :
    diagonal k a = true ↔ member (denote v a) (denote v a) := by
  simp only [diagonal,Bool.or_eq_true,named_iff h,List.any_eq_true,supplied_iff h]
  exact (diagonal_law v a).symm


theorem belongs_iff (h : Correct k v) (a b : Plan P) :
    belongs k a b = true ↔ member (denote v a) (denote v b) := by
  rw [belongs,Bool.or_eq_true,named_iff h,List.any_eq_true,mem_denote v b]
  apply or_congr Iff.rfl
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [Bool.and_eq_true,Bool.or_eq_true,diagonal_iff h,supplied_iff h,Meets]
  cases r.loop <;> simp

def Cone.map (f : P → Q) (r : Cone P) : Cone Q :=
  ⟨r.loop,r.terms.map f⟩

def Plan.map (f : P → Q) (s : Plan P) : Plan Q :=
  ⟨s.singles.map f,s.cones.map (Cone.map f)⟩

theorem denote_map {w : Q → N} (f : P → Q) (preserves : ∀ p, w (f p) = v p)
    (s : Plan P) : denote w (s.map f) = denote v s := by
  apply member_ext
  intro x
  simp [mem_denote,Accepts,Meets,Plan.map,Cone.map,preserves]

def next (k : Basis P) : Basis (Plan P) where
  same := equal k.toTable
  mem := belongs k
  expand := Plan.map k.expand

theorem Correct.next (h : Correct k v) : Correct (PositivePlans.next k) (denote v) where
  same := equal_iff h.toExact
  mem := belongs_iff h
  expand := denote_map _ h.expand

def graphs : Basis Checked where
  same := equality
  mem := membership
  expand := fun p => ⟨children p,[]⟩

theorem graphs_correct : Correct graphs point where
  same := same_point
  mem := Partition.finite_test
  expand := by
    intro p
    apply member_ext
    intro x
    rw [mem_denote,member_point]
    simp [Accepts,graphs]

/-- Height counts layers of description, not rank in the membership
relation. Even the bottom layer admits cycles. -/
def Layer : ℕ → Type
  | 0 => Checked
  | n+1 => Plan (Layer n)

def basis : (n : ℕ) → Basis (Layer n)
  | 0 => graphs
  | n+1 => next (basis n)

noncomputable def read : (n : ℕ) → Layer n → N
  | 0 => point
  | n+1 => denote (read n)

theorem correct (n : ℕ) : Correct (basis n) (read n) := by
  induction n with
  | zero => exact graphs_correct
  | succ n ih => exact ih.next

theorem promote (n : ℕ) (p : Layer n) :
    read (n+1) ((basis n).expand p) = read n p :=
  (correct n).expand p

end Mettapedia.SetTheory.Hyperuniverse.PositivePlans
