module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentArticles

/-!
# Recording publications in a different order

If a block of declarations was admitted in the earlier library,
adding names in front of it leaves the records and enabled rules
it will contribute unchanged. In particular swapping two blocks
checked at the same prefix preserves both lists with multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open Revision.Core (Event result)
open LeanDeclarations.Revised (Library collect)
open IndependentFamilies (Sequence)

namespace PublicationPermutation

structure Same (l r : Library) : Prop where
  entries : l.entries.Perm r.entries
  laws : l.laws.Perm r.laws

variable {l m r : Library} {t u : Theory} {p : AxiomPolicy} {xs ys : List Event}

theorem Same.refl (l : Library) : Same l l := ⟨.refl _,.refl _⟩

theorem Same.symm (h : Same l r) : Same r l := ⟨h.entries.symm,h.laws.symm⟩

theorem Same.trans (h : Same l m) (k : Same m r) : Same l r :=
  ⟨h.entries.trans k.entries,h.laws.trans k.laws⟩

theorem Same.continue (h : Same l r) (t : Theory) (xs : List Event) :
    Same (collect t l xs) (collect t r xs) := by
  induction xs generalizing t l r with
  | nil => exact h
  | cons e es ih =>
    rw [collect,collect]
    exact ih ⟨h.entries.append_left _,h.laws.append_left _⟩ _

theorem append (t : Theory) (l : Library) (xs ys : List Event) :
    collect t l (xs ++ ys) = collect (result t xs) (collect t l xs) ys := by
  induction xs generalizing t l with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append,collect,collect,result,List.foldl_cons,ih]
    rfl

def join (l r : Library) : Library := ⟨l.entries ++ r.entries,l.laws ++ r.laws⟩

theorem right (t : Theory) (l r : Library) (xs : List Event) :
    collect t (join l r) xs = join (collect t l xs) r := by
  induction xs generalizing t l with
  | nil => rfl
  | cons e es ih =>
    have step : (join l r).publish t e = join (l.publish t e) r := by
      simp only [Library.publish,join,List.append_assoc]
    rw [collect,collect,step,ih]

theorem past (t : Theory) (l : Library) (xs : List Event) :
    collect t l xs = join (collect t .empty xs) l :=
  right t .empty l xs

theorem shifted (more : Grows t u) (issued : Sequence p t xs) (l : Library) :
    collect u l xs = collect t l xs := by
  induction issued generalizing u l with
  | empty => rfl
  | @next t e es here rest ih =>
    have same : l.publish u e = l.publish t e := by
      rw [Library.publish,Library.publish,PublicationOrder.same_records more,
        PublicationOrder.same_equations more here]
    rw [collect,collect,same,Event.next_eq,Event.next_eq,ih (PublicationOrder.commit more here)]

theorem pair (valid : t.Valid) (first : Sequence p t xs) (second : Sequence p t ys) (l : Library) :
    Same (collect t l (xs ++ ys)) (collect t l (ys ++ xs)) := by
  rw [append,append,shifted (first.grows valid).1 second,shifted (second.grows valid).1 first,
    past t (collect t l xs) ys,past t (collect t l ys) xs,past t l xs,past t l ys]
  simp only [join,← List.append_assoc]
  exact ⟨List.perm_append_comm.append_right _,List.perm_append_comm.append_right _⟩

end PublicationPermutation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
