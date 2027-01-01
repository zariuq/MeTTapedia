module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PortUse
public import Mettapedia.GSLT.Compilation.AnswerSearch.Observations

/-!
# Clients with different uses of the same interface

A library reorders an exhaustive operation and changes the later
answers of another operation. The recursive client observes only
the first operation's bag and the second operation's first answer.
A client that drops the leading answer can distinguish two streams
even when both their first answer and their final bag agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PortUse.Controls

open Mettapedia.GSLT.Compilation.AnswerSearch.Stream

def left : Equations Bool Nat
  | false => .superpose (.quote 1) (.quote 2)
  | true => .superpose (.quote 9) (.quote 4)

def right : Equations Bool Nat
  | false => .superpose (.quote 2) (.quote 1)
  | true => .superpose (.quote 9) (.quote 7)

def client : Unit → Code (Bool ⊕ Unit) Nat := fun _ =>
  .once (.collapse (.call (.inl false)) fun b =>
    if b.card = 2 then .call (.inl true) else .call (.inr ()))

def plan : Plan client where
  imports q d := d = if q then .first else .bag
  nodes _ d := d = .bag ∨ d = .first
  check _ _ _ := by
    refine .cut (.gather (.call rfl) ?_)
    intro b
    split
    · exact .call rfl
    · exact .call (Or.inr rfl)

theorem paired :
    left.runs .written false (.done [1,2]) ∧ right.runs .written false (.done [2,1]) ∧
    left.runs .written true (.done [9,4]) ∧ right.runs .written true (.done [9,7]) :=
  ⟨(end_iff ..).mpr ⟨1,rfl⟩,(end_iff ..).mpr ⟨1,rfl⟩,
    (end_iff ..).mpr ⟨1,rfl⟩,(end_iff ..).mpr ⟨1,rfl⟩⟩

private theorem bag {P P' : Equations Bool Nat} {b : Bool} {xs ys : List Nat}
    (l : P.runs .written b (.done xs)) (r : P'.runs .written b (.done ys))
    (same : xs.Perm ys) : Preserves (P.runs .written b) (P'.runs .written b) .bag := by
  rintro _ ⟨zs,run,rfl⟩
  rw [unique_end P b run l]
  exact ⟨ys,r,Multiset.coe_eq_coe.mpr same.symm⟩

private theorem first {P P' : Equations Bool Nat} {b : Bool} {xs ys : List Nat}
    (l : P.runs .written b (.done xs)) (r : P'.runs .written b (.done ys))
    (same : xs.take 1 = ys.take 1) :
    Preserves (P.runs .written b) (P'.runs .written b) .first := by
  intro zs h
  exact (first_when_done P' b r).mpr (((first_when_done P b l).mp h).trans same)

/-- Neither a global equality of bags nor a global equality of
first observations is required. -/
theorem mixed (schedule schedule' : (Bool ⊕ Unit) → (Bool ⊕ Unit) → Bool) (b : Multiset Nat) :
    ((left.link id client).inlineProgram schedule).Returns .written (.inr ()) b ↔
      ((right.link id client).inlineProgram schedule').Returns .written (.inr ()) b := by
  obtain ⟨a,c,d,e⟩ := paired
  refine plan.replace left right id id .written ?_ ?_ schedule schedule' (Or.inl rfl) b
  · rintro (_|_) _ rfl
    · exact bag a c (.swap ..)
    · exact first d e rfl
  · rintro (_|_) _ rfl
    · exact bag c a (.swap ..)
    · exact first e d rfl

theorem concrete : (left.link id client).Returns .written (.inr ()) {9} ∧
    (right.link id client).Returns .written (.inr ()) {9} := by
  constructor <;> exact ⟨[9],(end_iff ..).mpr ⟨2,rfl⟩,rfl⟩

theorem neither_uniform :
    ¬ Search.FirstUse (left.runs .written false) (right.runs .written false) ∧
    ¬ Bags.Included (left.runs .written true) (right.runs .written true) := by
  obtain ⟨a,b,c,d⟩ := paired
  constructor
  · intro agree
    have := (first_when_done _ _ b).mp (agree [1] ⟨_,a,rfl⟩)
    cases this
  · intro agree
    obtain ⟨xs,seen,eq⟩ := agree _ ⟨[9,4],c,rfl⟩
    rw [unique_end _ _ seen d] at eq
    exact (by decide : (↑[9,7] : Multiset Nat) ≠ ↑[9,4]) eq

def ordered (x y : Nat) : Equations Bool Nat
  | false => .superpose (.quote 0) (.superpose (.quote x) (.quote y))
  | true => .once (.letE (.call false) (fun v => if v = 0 then .empty else .quote v))

theorem prefix_needed :
    let a := ordered 1 2
    let b := ordered 2 1
    let s := a.runs .written false
    let t := b.runs .written false
    Bags.Included s t ∧ Bags.Included t s ∧ Search.FirstUse s t ∧ Search.FirstUse t s ∧
    a.Returns .written true {1} ∧ ¬ b.Returns .written true {1} := by
  have l : (ordered 1 2).runs .written false (.done [0,1,2]) := (end_iff ..).mpr ⟨1,rfl⟩
  have r : (ordered 2 1).runs .written false (.done [0,2,1]) := (end_iff ..).mpr ⟨1,rfl⟩
  have same : [0,1,2].Perm [0,2,1] := .cons _ (.swap ..)
  refine ⟨bag l r same,bag r l same.symm,first l r rfl,first r l rfl,
    ⟨[1],(end_iff ..).mpr ⟨2,rfl⟩,rfl⟩,?_⟩
  rintro ⟨xs,seen,eq⟩
  have hit : (ordered 2 1).runs .written true (.done [2]) := (end_iff ..).mpr ⟨2,rfl⟩
  rw [unique_end _ _ seen hit] at eq
  simp at eq

end Mettapedia.GSLT.Compilation.AnswerSearch.PortUse.Controls
