module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder
public import Mettapedia.Machines.ReadOnlyQuery

/-! # Price a clause-order decision in pair-overlap calls
The declarative inversion list is for accounting, not an array that a
production implementation must allocate. In an accepted plan the
checker solves exactly the inverted pairs; a conflict ends the walk at
the first counterexample. This does not price the unifier internally,
rank comparisons, building the proposed permutation, or physical storage. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder.Work
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.ValuePatternLanguage (overlap)
open Mettapedia.Machines.ReadOnlyQuery (Program run)

abbrev Pair := Descriptor × Descriptor
def earlier (a : Descriptor) (rest : List Descriptor) : List Pair :=
  (rest.filter (fun b => decide (b.1 ≤ a.1))).map (a,·)
def inversions : List Descriptor → List Pair
  | [] => []
  | a::r => earlier a r ++ inversions r

abbrev Solver := Pair → Option (List Atom)
def resolve (eq : Pair) : Option (List Atom) := overlap eq.1.2 eq.2.2
def report (p : Pair) (vs : List Atom) : Conflict := ⟨p.1.1,p.2.1,vs⟩
def check (solve : Solver) (a b : Descriptor) :=
  if a.1 < b.1 then none else (solve (a,b)).map (report (a,b))

private theorem first_row (solve : Solver) (a : Descriptor) (xs : List Descriptor) :
    xs.findSome? (check solve a) = (earlier a xs).findSome? (fun p => (solve p).map (report p)) := by
  induction xs with
  | nil => rfl
  | cons b r ih =>
    by_cases forward_ : a.1 < b.1
    · simpa [earlier,check,forward_,Nat.not_le_of_lt forward_] using ih
    · have rev := Nat.le_of_not_gt forward_
      cases h : solve (a,b) <;> simp [earlier,check,forward_,rev,h] at ih ⊢; exact ih

theorem first_inversion (solve : Solver) (p : List Descriptor) :
    scan (check solve) p=(inversions p).findSome? (fun x => (solve x).map (report x)) := by
  induction p with
  | nil => rfl
  | cons a r ih =>
    rw [scan,first_row,ih,inversions,List.findSome?_append]
    cases (earlier a r).findSome? (fun p => (solve p).map (report p)) <;> rfl

/-- Monitor only the original semantic overlap calls. Their two
occurrences stay labelled even when the head patterns are identical. -/
def asks : List Pair → Program Pair (Option (List Atom)) (Option Conflict)
  | [] => .pure none
  | p::rest => .read p (fun ans => match ans with
    | some vs => .pure (some (report p vs))
    | none => asks rest)

theorem measured (solve : Solver) (p : List Pair) :
    let skipped := p.takeWhile (fun x => (solve x).isNone)
    let stop := (p.dropWhile (fun x => (solve x).isNone)).head?
    run solve (asks p) =
      ⟨p.findSome? (fun x => (solve x).map (report x)),
       (skipped++stop.toList).map (fun x => (x,solve x))⟩ := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases result : solve a with
    | none => simp [asks,run,result,ih]
    | some vs => simp [asks,run,result]

theorem original (p : List Descriptor) :
    (run resolve (asks (inversions p))).answer=analyse p := by
  rw [measured]
  exact (first_inversion resolve p).symm

theorem no_reorder {p : List Descriptor} (source : p.Pairwise (fun a b => a.1 < b.1)) : inversions p=[] := by
  induction p with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp source
    have empty : r.filter (fun b => decide (b.1 ≤ a.1))=[] :=
      List.filter_eq_nil_iff.mpr (fun x mem => by simp [Nat.not_le_of_lt (before x mem)])
    simp [inversions,earlier,empty,ih rest]

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaClauseOrder.Work

