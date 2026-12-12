module

public import Mathlib.Data.Finset.Card
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMoveCost

/-! # Visiting the union of two sorted count tables in one merge
Each atom has at most one entry per input table; counts are not expanded
during the merge. The aligned records retain both populations, including
an explicit zero on a missing side. Sorting or validating the inputs is
a separate cost. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMerge
variable {A : Type} [LinearOrder A]
abbrev Form (A : Type) := List (A × Nat)

structure Row (A : Type) where
  atom : A
  old : Nat
  new_ : Nat
  deriving DecidableEq, Repr

def ordered (xs : Form A) := xs.Pairwise (fun a b => a.1 < b.1)
def align : Form A → Form A → List (Row A)
  | [],ys => ys.map fun (a,n) => ⟨a,0,n⟩
  | xs,[] => xs.map fun (a,n) => ⟨a,n,0⟩
  | x::xs,y::ys =>
    if x.1 < y.1 then ⟨x.1,x.2,0⟩ :: align xs (y::ys)
    else if y.1 < x.1 then ⟨y.1,0,y.2⟩ :: align (x::xs) ys
    else ⟨x.1,x.2,y.2⟩ :: align xs ys
termination_by xs ys => xs.length + ys.length

def contents (xs : Form A) : Multiset A :=
  xs.foldr (fun r bag => Multiset.replicate r.2 r.1 + bag) 0

def before (rows : List (Row A)) : Form A := rows.map fun r => (r.atom,r.old)
def after (rows : List (Row A)) : Form A := rows.map fun r => (r.atom,r.new_)

omit [LinearOrder A] in
private theorem zeroed (xs : Form A) : contents (xs.map (fun x => (x.1,0))) = 0 := by
  induction xs with | nil => rfl | cons x xs ih => simpa [contents] using ih

theorem columns (xs ys : Form A) :
    contents (before (align xs ys)) = contents xs ∧ contents (after (align xs ys)) = contents ys := by
  match xs,ys with
  | [],ys =>
    simp [align,before,after,List.map_map,Function.comp_def,zeroed]
    rfl
  | x::xs,[] =>
    simp [align,before,after,List.map_map,Function.comp_def]
    simpa [contents] using zeroed xs
  | x::xs,y::ys =>
    by_cases left : x.1 < y.1
    · obtain ⟨l,r⟩ := columns xs (y::ys)
      rw [align,ite_eq_left left]; exact ⟨congrArg (Multiset.replicate x.2 x.1 + ·) l,by simpa [after,contents] using r⟩
    · by_cases right : y.1 < x.1
      · obtain ⟨l,r⟩ := columns (x::xs) ys
        rw [align,ite_eq_right left,ite_eq_left right]; exact ⟨by simpa [before,contents] using l,congrArg (Multiset.replicate y.2 y.1 + ·) r⟩
      · have xy : x.1 = y.1 := le_antisymm (le_of_not_gt right) (le_of_not_gt left)
        obtain ⟨l,r⟩ := columns xs ys
        rw [align,ite_eq_right left,ite_eq_right right]
        exact ⟨congrArg (Multiset.replicate x.2 x.1 + ·) l,by
          change Multiset.replicate y.2 x.1 + contents (after (align xs ys)) = Multiset.replicate y.2 y.1 + contents ys; rw [xy,r]⟩
termination_by xs.length + ys.length

theorem keys (xs ys : Form A) (a : A) :
    a ∈ (align xs ys).map Row.atom ↔ a ∈ xs.map Prod.fst ∨ a ∈ ys.map Prod.fst := by
  match xs,ys with
  | [],ys => simp [align,List.map_map,Function.comp_def]
  | x::xs,[] => simp [align,List.map_map,Function.comp_def]
  | x::xs,y::ys =>
    by_cases l : x.1 < y.1
    · rw [align,ite_eq_left l,List.map_cons,List.mem_cons,keys xs (y::ys) a]
      simp only [List.map_cons,List.mem_cons]; tauto
    · by_cases r : y.1 < x.1
      · rw [align,ite_eq_right l,ite_eq_left r,List.map_cons,List.mem_cons,keys (x::xs) ys a]
        simp only [List.map_cons,List.mem_cons]; tauto
      · have eq : x.1 = y.1 := le_antisymm (le_of_not_gt r) (le_of_not_gt l)
        rw [align,ite_eq_right l,ite_eq_right r,List.map_cons,List.mem_cons,keys xs ys a]
        simp only [List.map_cons,List.mem_cons,eq]; tauto
termination_by xs.length + ys.length

theorem ordered_keys (xs ys : Form A) (lx : ordered xs) (ly : ordered ys) :
    ((align xs ys).map Row.atom).Pairwise (· < ·) := by
  match xs,ys with
  | [],ys => simpa [align,List.map_map,Function.comp_def,List.pairwise_map,ordered] using ly
  | x::xs,[] => simpa [align,List.map_map,Function.comp_def,List.pairwise_map,ordered] using lx
  | x::xs,y::ys =>
    obtain ⟨xlt,sx⟩ := List.pairwise_cons.mp lx; obtain ⟨ylt,sy⟩ := List.pairwise_cons.mp ly
    by_cases l : x.1 < y.1
    · rw [align,ite_eq_left l,List.map_cons,List.pairwise_cons]
      refine ⟨?_,ordered_keys xs (y::ys) sx ly⟩
      intro a mem; rcases (keys ..).mp mem with hx|hy
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx; exact xlt q hq
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy; rcases List.mem_cons.mp hq with rfl|tail
        · exact l
        · exact l.trans (ylt q tail)
    · by_cases r : y.1 < x.1
      · rw [align,ite_eq_right l,ite_eq_left r,List.map_cons,List.pairwise_cons]
        refine ⟨?_,ordered_keys (x::xs) ys lx sy⟩
        intro a mem; rcases (keys ..).mp mem with hx|hy
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx; rcases List.mem_cons.mp hq with rfl|tail
          · exact r
          · exact r.trans (xlt q tail)
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy; exact ylt q hq
      · have xy : x.1 = y.1 := le_antisymm (le_of_not_gt r) (le_of_not_gt l)
        rw [align,ite_eq_right l,ite_eq_right r,List.map_cons,List.pairwise_cons]
        refine ⟨?_,ordered_keys xs ys sx sy⟩
        intro a mem; rcases (keys ..).mp mem with hx|hy
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx; exact xlt q hq
        · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy; exact xy ▸ ylt q hq
termination_by xs.length + ys.length

theorem visits (xs ys : Form A) (lx : ordered xs) (ly : ordered ys) :
    (align xs ys).length = ((xs.map Prod.fst).toFinset ∪ (ys.map Prod.fst).toFinset).card := by
  have nd := (ordered_keys xs ys lx ly).imp (fun h => ne_of_lt h)
  have both : ((align xs ys).map Row.atom).toFinset = (xs.map Prod.fst).toFinset ∪ (ys.map Prod.fst).toFinset := by
    ext a; simpa using keys xs ys a
  rw [← both,List.toFinset_card_of_nodup nd,List.length_map]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMerge
