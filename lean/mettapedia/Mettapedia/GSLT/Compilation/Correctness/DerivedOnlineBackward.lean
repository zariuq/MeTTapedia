module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlinePruning

/-!
# One pass from longer input histories to shorter ones

Continuation only looks at a strictly longer source history. Order
the input once and compute the largest closed relation in one pass,
without recomputing a state or enumerating its past segmentations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Backward

abbrev Pair (A B : Stage) := History A × History B

def depth (z : Pair A B) := (word z.1.block.val).length

def ordered (t : Table A B) :=
  t.mergeSort fun x y => decide (depth x ≤ depth y)

theorem order (t : Table A B) :
    (ordered t).Pairwise (fun x y => depth x ≤ depth y) := by
  let cmp (x y : Pair A B) : Bool := decide (depth x ≤ depth y)
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    intro a b c
    simp only [cmp,decide_eq_true_eq]
    exact Nat.le_trans
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simpa [cmp] using Nat.le_total (depth a) (depth b)
  simpa only [cmp,ordered,decide_eq_true_eq] using List.pairwise_mergeSort trans total t

variable (f : State A → State B) (t : Table A B)

def usable (w : Table A B) (z : Pair A B) :=
  ready t w f (word z.1.block.val) (word z.2.block.val)

def process : Table A B → Table A B
  | [] => []
  | z :: rest =>
    let w := process rest
    if usable f t w z then z :: w else w

theorem portion (l : Table A B) : (process f t l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons z zs ih =>
    rw [process]
    split
    · exact ih.cons_cons _
    · exact ih.cons _

theorem retain_tail (z : Pair A B) (l : Table A B) :
    process f t l ⊆ process f t (z :: l) := by
  intro v mem
  rw [process]
  split
  · exact List.mem_cons_of_mem _ mem
  · exact mem

theorem sound (l : Table A B) (given : l ⊆ t) :
    Closed (allows t) (allows (process f t l)) f := by
  refine ⟨fun _ _ h => given ((portion f t l).subset h),?_⟩
  induction l with
  | nil => intro p q no; cases no
  | cons z zs ih =>
    intro p q hit
    have old : (p,q) ∈ process f t zs ∨
        (z = (p,q) ∧ usable f t (process f t zs) (p,q) = true) := by
      unfold allows at hit
      rw [process] at hit
      split at hit
      · rename_i keep
        rcases List.mem_cons.mp hit with rfl | m
        · exact Or.inr ⟨rfl,keep⟩
        · exact Or.inl m
      · exact Or.inl hit
    have safe : Ready (allows t) (allows (process f t zs)) f
        (word p.block.val) (word q.block.val) := by
      rcases old with m|⟨_,ok⟩
      · exact ih (fun {_} a => given (List.mem_cons_of_mem _ a)) p q m
      exact (ready_iff ..).mp ok
    exact safe.enlarge fun _ _ h => retain_tail f t z zs h

/-- All potential answers to a challenge have exactly one additional
source event. The number of receiving events is unrestricted. -/
def Following (l : Table A B) : Prop :=
  ∀ z ∈ l, ∀ w ∈ t, depth z < depth w → w ∈ l

theorem complete {W : RelationAt A B} (h : Closed (allows t) W f)
    (l : Table A B) (incl : Following t l)
    (sorted : l.Pairwise (fun x y => depth x ≤ depth y)) :
    ∀ z ∈ l, W z.1 z.2 → z ∈ process f t l := by
  induction l with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨least,orderedTail⟩ := List.pairwise_cons.mp sorted
    have still : Following t tail := by
      intro z mem w offered longer
      rcases List.mem_cons.mp (incl z (List.mem_cons_of_mem _ mem) w offered longer) with eq|m
      · subst w
        exact False.elim (Nat.not_lt_of_ge (least z mem) longer)
      · exact m
    intro z present good
    rcases List.mem_cons.mp present with eq|inRest
    · subst head
      have usableHere : usable f t (process f t tail) z = true := by
        apply (ready_iff ..).mpr
        intro e need
        obtain ⟨b,p,q,ok,src,out⟩ := h.forward _ _ good e need
        have later : depth z < depth (p,q) := by
          unfold depth
          simp [src]
        have inList := incl z List.mem_cons_self (p,q) (h.allowed p q ok) later
        have mem : (p,q) ∈ tail := (List.mem_cons.mp inList).resolve_left (by
          intro same
          exact (Nat.ne_of_lt later) (congrArg depth same.symm))
        exact ⟨b,p,q,ih still orderedTail (p,q) mem ok,src,out⟩
      rw [process]
      rw [ite_eq_left usableHere]
      exact List.mem_cons_self
    · exact retain_tail f t head tail (ih still orderedTail z inRest good)

def result := process f t (ordered t)

theorem stable : Closed (allows t) (allows (result f t)) f :=
  sound f t _ (List.mergeSort_perm t _).subset

theorem equivalent (p : History A) (q : History B) :
    (p,q) ∈ result f t ↔ (p,q) ∈ survivors f t := by
  refine ⟨greatest f t (stable f t) p q,?_⟩
  intro found
  exact complete f t (closed f t) (ordered t)
    (fun _ _ _ mem _ => List.mem_mergeSort.mpr mem) (order t) (p,q)
    (List.mem_mergeSort.mpr (sub f t t.length found)) found

end Backward

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
