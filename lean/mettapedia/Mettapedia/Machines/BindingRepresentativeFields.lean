module

public import Mettapedia.Machines.BindingRepresentativeSupport

/-!
# Reindexing a child representative into its parent

A child can be compressed before the arity of its field is known.
A live slot of that child either denotes one of the local binders
or comes from the parent's support. Its position on the edge is
therefore determined by two ordered lists and the binding depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns
open SharedTerms (freeAt fieldsFreeAt)
open Mettapedia.Machines.Places

variable {H : Type}

variable {xs ys : List Nat} {d n i j : Nat} {h : H} {t : Term H} {fs : Fields H}

/-- The child uses no loose position outside the parent support.
Positions below the cutoff are accounted for by the field itself. -/
def Covers (xs : List Nat) (d : Nat) (ys : List Nat) :=
  ∀ i ∈ ys, d ≤ i → i-d ∈ xs

def edge (xs ys : List Nat) (d i : Nat) := index xs d (select ys i)

theorem edge_at (xs : List Nat) (d : Nat) (inside : i < ys.length) :
    edge xs ys d i = if ys[i] < d then ys[i] else d + xs.idxOf (ys[i]-d) := by
  rw [edge,select_live _ _ inside,index]

theorem edge_fits_iff : Covers xs d ys ↔ ∀ i < ys.length, edge xs ys d i < d + xs.length := by
  constructor
  · intro covers i small
    rw [edge_at xs d small]
    split
    · omega
    · next ge =>
      exact Nat.add_lt_add_left (List.idxOf_lt_length_iff.mpr
        (covers _ (List.getElem_mem small) (Nat.le_of_not_gt ge))) _
  · intro fits k used outer
    have atSlot := fits _ (List.idxOf_lt_length_iff.mpr used)
    rw [edge,select_rank used,index,ite_eq_right (Nat.not_lt.mpr outer)] at atSlot
    exact List.idxOf_lt_length_iff.mp (Nat.lt_of_add_lt_add_left atSlot)

theorem edge_strict (parent : xs.Pairwise (· < ·)) (child : ys.Pairwise (· < ·))
    (covers : Covers xs d ys) (small : j < ys.length) (lt : i < j) :
    edge xs ys d i < edge xs ys d j := by
  have within := Nat.lt_trans lt small
  have ordered := List.pairwise_iff_getElem.mp child _ _ within small lt
  rw [edge_at xs d within,edge_at xs d small]
  split <;> split
  · exact ordered
  · omega
  · omega
  · next first second =>
    have left := covers _ (List.getElem_mem within) (Nat.le_of_not_gt first)
    have right := covers _ (List.getElem_mem small) (Nat.le_of_not_gt second)
    exact Nat.add_lt_add_left ((order parent left right).mpr (by omega)) _

theorem used_in_fields (i : Nat) : ∀ fs : Fields H,
    fieldsFreeAt fs i = true ↔ ∃ n body, (n,body) ∈ Images.fields fs ∧ freeAt body (i+n) = true
  | .nil => by simp [Images.fields]
  | .cons n body rest => by
    rw [SharedTerms.fieldsFreeAt_cons,Bool.or_eq_true,used_in_fields i rest,Images.fields]
    constructor
    · rintro (here | ⟨k,s,hit,used⟩)
      · exact ⟨n,body,List.mem_cons_self,here⟩
      · exact ⟨k,s,.tail _ hit,used⟩
    · rintro ⟨k,s,hit,used⟩
      rcases List.mem_cons.mp hit with pair | later
      · cases pair
        exact .inl used
      · exact .inr ⟨k,s,later,used⟩

theorem parent_support (live : Exact d (.node h fs) xs) (i : Nat) :
    i ∈ xs ↔ ∃ n body, (n,body) ∈ Images.fields fs ∧
      i+d+n ∈ SupportShape.support body := by
  rw [live.2,SharedTerms.freeAt_node,used_in_fields]
  simp only [fun (t : Term H) j => (exact_support t).2 j,Nat.add_zero]

theorem child_covered (parent : Exact d (.node h fs) xs) (field : (n,t) ∈ Images.fields fs)
    (child : Exact 0 t ys) : Covers xs (d+n) ys := by
  intro i used outer
  rw [child.unique (exact_support t)] at used
  exact (parent_support parent _).mpr ⟨n,t,field,by rwa [show i - (d+n) + d + n = i by omega]⟩

/-- This is an equation of renamings. When the parent contains all
the required positions, edge_fits_iff makes the renaming a map into
its actual scope. -/
theorem place (child : Exact 0 t ys) (xs : List Nat) (d : Nat) :
    Term.renameMany (edge xs ys d) (compress ys 0 t) = compress xs d t := by
  let src : Nat → Term H := fun i => .idx (index xs d i)
  let dst : Nat → Term H := fun i => .idx (edge xs ys d i)
  have eq := (readback_iff child src dst).mpr (by
    intro i used
    simp only [src,dst,edge,select_rank used])
  rw [read,read,underBinders_zero,underBinders_zero] at eq
  unfold src dst at eq
  rw [Term.substituteMany_renaming,Term.substituteMany_renaming] at eq
  rw [as_rename xs d]
  exact eq.symm

theorem edge_read (child : Exact 0 t ys) (xs : List Nat) (d : Nat) (σ : Nat → Term H) :
    read d σ (compress xs d t) =
      read 0 (fun j => underBinders d σ (edge xs ys d j)) (compress ys 0 t) := by
  rw [← place child,read,read,underBinders_zero,Term.substituteMany_rename]

theorem edge_read_iff (child : Exact 0 t ys) (xs : List Nat) (d : Nat)
    (σ τ : Nat → Term H) :
    read d σ (compress xs d t) = read d τ (compress xs d t) ↔
      ∀ j < ys.length,
        underBinders d σ (edge xs ys d j) = underBinders d τ (edge xs ys d j) := by
  rw [edge_read child xs d σ,edge_read child xs d τ,read_equal]
  simp only [← child.dense.2,List.mem_range]

/-- Independently prepared children rejoin their parent in order,
with one depth per field, including repeated uses of one child. -/
theorem fields (xs : List Nat) (d : Nat) : ∀ fs : Fields H,
    Images.fields (compressFields xs d fs) = (Images.fields fs).map fun (n,t) =>
      let ys := SupportShape.support t
      (n,Term.renameMany (edge xs ys (d+n)) (compress ys 0 t))
  | .nil => rfl
  | .cons n t more => by
    rw [at_field,Images.fields,Images.fields,List.map_cons,fields xs d more]
    exact congrArg (fun u => (n,u) :: _) (place (exact_support t) xs (d+n)).symm

end Mettapedia.Machines.Delayed.BindingTrees.Representative
