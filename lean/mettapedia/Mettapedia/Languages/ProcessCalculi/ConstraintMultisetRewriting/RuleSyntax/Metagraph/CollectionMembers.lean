module

public import Mettapedia.OSLF.MeTTaIL.CanonicalBags
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.AddSub

/-! # Selecting occurrences in a sequence, bag or set
A selection names a member together with the other members. Equal values
are separate choices in a bag. Neither an allocation address nor a unique
first member is implied by taking the permutation quotient. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
variable {A : Type*}

def split : List A → List (List A × A × List A)
  | [] => []
  | x :: xs => ([],x,xs) :: (split xs).map (fun (l,v,r) => (x::l,v,r))

theorem split_exact (xs l : List A) (v : A) (r : List A) :
    (l,v,r) ∈ split xs ↔ xs = l ++ v :: r := by
  induction xs generalizing l with
  | nil => cases l <;> simp [split]
  | cons x xs ih => cases l with
    | nil => simp [split,eq_comm]
    | cons h t => simp [split,ih,eq_comm,and_comm]

theorem split_length (xs : List A) : (split xs).length = xs.length := by
  induction xs <;> simp_all [split]

variable [DecidableEq A]

/-- Project concrete positions only *after* enumeration, without dedup. -/
def bagRead (xs : List A) : Multiset (A × Multiset A) :=
  ((split xs).map fun (l,v,r) => (v,((l++r : List A) : Multiset A)) : List _)

def choose (bag : Multiset A) := bag.map fun v => (v,bag.erase v)

/-- Independent reference: the bag obtained by forgetting indices of the
list scan agrees, with multiplicity, with the bag derivative. -/
theorem bag_read_exact (xs : List A) : bagRead xs = choose (xs : Multiset A) := by
  have residual (c : List A × A × List A) (h : c ∈ split xs) :
      ((c.1 ++ c.2.2 : List A) : Multiset A) = (xs : Multiset A).erase c.2.1 := by
    rcases c with ⟨l,v,r⟩
    obtain rfl := (split_exact xs l v r).mp h
    rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.cons_coe,
      Multiset.erase_add_right_pos _ (Multiset.mem_cons_self _ _),Multiset.erase_cons_head]
  have values : (split xs).map (fun c => c.2.1) = xs := by
    clear residual
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [split,List.map_map,Function.comp_def] using ih
  unfold bagRead choose
  rw [Multiset.map_coe]
  apply congrArg Multiset.ofList
  trans (split xs).map (fun c => (c.2.1,(xs : Multiset A).erase c.2.1))
  · apply List.map_congr_left; intro c h; exact congrArg (c.2.1,·) (residual c h)
  · exact (List.map_map (f := fun c : List A × A × List A => c.2.1)
      (g := fun a => (a,(xs : Multiset A).erase a))).symm.trans (congrArg (List.map _) values)

theorem read_perm {xs ys : List A} (h : xs.Perm ys) : bagRead xs = bagRead ys := by
  rw [bag_read_exact,bag_read_exact,Multiset.coe_eq_coe.mpr h]

theorem choose_mem (b : Multiset A) (v : A) (r : Multiset A) :
    (v,r) ∈ choose b ↔ b = v ::ₘ r := by
  simp only [choose,Multiset.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,mem,rfl,rfl⟩; exact (Multiset.cons_erase mem).symm
  · rintro rfl; exact ⟨v,by simp,rfl,by simp⟩

/-- Apply an ordered list of input patterns by choosing distinct occurrences,
not necessarily distinct values. Branches remember their common residue. -/
def selections : Nat → Multiset A → Multiset (List A × Multiset A)
  | 0,b => {( [],b )}
  | n+1,b => (choose b).bind fun (v,rest) =>
      (selections n rest).map fun (vs,r) => (v::vs,r)

theorem selections_mem (n : Nat) (b : Multiset A) (vs : List A) (r : Multiset A) :
    (vs,r) ∈ selections n b ↔ vs.length = n ∧ b = (vs : Multiset A) + r := by
  induction n generalizing b vs with
  | zero => cases vs <;> simp [selections,eq_comm]
  | succ n ih =>
    cases vs with
    | nil => simp [selections,Multiset.mem_bind,Multiset.mem_map]
    | cons x xs =>
      simp only [selections,Multiset.mem_bind,Multiset.mem_map,Prod.exists,Prod.mk.injEq,List.cons.injEq]
      constructor
      · rintro ⟨a,rest,first,ys,r',more,⟨rfl,rfl⟩,rfl⟩
        obtain ⟨hn,rfl⟩ := (ih ..).mp more
        exact ⟨by simp [hn],by simpa only [← Multiset.cons_coe,Multiset.cons_add] using (choose_mem ..).mp first⟩
      · rintro ⟨len,eq⟩
        refine ⟨x,(xs : Multiset A)+r,(choose_mem ..).mpr (by simpa only [← Multiset.cons_coe,Multiset.cons_add] using eq),
          xs,r,(ih ..).mpr ⟨by simpa using len,rfl⟩,⟨rfl,rfl⟩,rfl⟩

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon arrange Presents)

/-- The three alternatives belong to the existing pattern syntax. A set's
quantification is over canonical values, never over duplicated spellings. -/
def children (kind : CollType) (xs : List Pattern) : List Pattern :=
  arrange kind (xs.map canon)

def candidates (kind : CollType) (xs : List Pattern) := split (children kind xs)

theorem candidates_presents (kind : CollType) (xs ys : List Pattern)
    (same : Presents kind (xs.map canon) (ys.map canon)) :
    candidates kind xs = candidates kind ys := by
  unfold candidates children
  congr 1
  exact Mettapedia.OSLF.MeTTaIL.CanonicalBags.arrange_eq_of_presents same

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CollectionMembers
