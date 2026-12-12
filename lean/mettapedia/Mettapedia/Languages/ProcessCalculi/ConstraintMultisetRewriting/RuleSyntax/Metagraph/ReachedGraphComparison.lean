module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PartialGraphComparison

/-! # Check only the graph pairs reached by a literal comparison
The whole-product fixed point is an independent reference. The rooted
worklist need not visit unrelated nodes; its entries are pairs rather
than individual nodes. Edge enumeration and queue membership still cost
work, so the bound on visited pairs is not a bound on execution time. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReachedGraphComparison
open Mettapedia.Machines.RationalTermGraph
variable {A B L K : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [DecidableEq L]

def search (g : Graph A L) (h : Graph B L) (a : A) (b : B) :=
  Order.Traversal.fromRoot (Order.pairChildren g h) (a,b)

def answers (g : Graph A L) (h : Graph B L) (a : A) (b : B) : Bool :=
  (search g h a b).queue.all fun p => !Order.mismatch g h p

theorem answers_exact (g : Graph A L) (h : Graph B L) (a : A) (b : B) :
    answers g h a b = true ↔ Bisimilar g h a b := by
  simp only [answers,search,List.all_eq_true,Order.Traversal.fromRoot_mem_iff_reachable,Bool.not_eq_true']
  constructor
  · intro no
    let R : A → B → Prop := fun x y => Order.Traversal.Reachable (Order.pairChildren g h) (a,b) (x,y)
    refine ⟨R,?_,.refl⟩
    intro x y member
    have clean := no (x,y) member
    have agree : g.label x = h.label y ∧ (g.children x).length = (h.children y).length := by
      simpa [Order.mismatch] using clean
    refine ⟨agree.1,List.forall₂_iff_zip.mpr ⟨agree.2,?_⟩⟩
    intro u v edge
    apply Relation.ReflTransGen.tail member
    simpa [Order.pairChildren,clean] using edge
  · intro equal p reached
    have follows : Bisimilar g h p.1 p.2 := by
      induction reached with
      | refl => exact equal
      | @tail x y _ edge ih =>
        have good := ih.layer
        have clean : Order.mismatch g h x = false := by simp [Order.mismatch,good.1,good.2.length_eq]
        exact List.forall₂_zip good.2 (by simpa [Order.pairChildren,clean] using edge)
    have good := follows.layer
    simp [Order.mismatch,good.1,good.2.length_eq]

variable [DecidableEq K]

def compareRoots (key : L → Option K) (g : Graph A L) (h : Graph B L) (a : A) (b : B) :=
  answers (g.mapLabel (PartialGraphComparison.tag false ∘ key)) (h.mapLabel (PartialGraphComparison.tag true ∘ key)) a b

omit [DecidableEq L] in
theorem exact_at (key : L → Option K) (g : Graph A L) (h : Graph B L) (a : A) (b : B) :
    compareRoots key g h a b = true ↔ PartialGraphComparison.Related key g h a b :=
  (answers_exact ..).trans (PartialGraphComparison.tagged_graphs ..).symm

omit [DecidableEq L] in
theorem whole_product_agrees (key : L → Option K) (g : Graph A L) (h : Graph B L) (a : A) (b : B) :
    compareRoots key g h a b = PartialGraphComparison.compareGraphs key g h a b := by
  apply Bool.eq_iff_iff.mpr
  rw [exact_at,PartialGraphComparison.compare_exact]

theorem visits (g : Graph A L) (h : Graph B L) (a : A) (b : B) :
    (search g h a b).queue.Nodup ∧ (search g h a b).offset = (search g h a b).queue.length ∧
    (search g h a b).offset ≤ Fintype.card A * Fintype.card B :=
  ⟨Order.Traversal.fromRoot_unique ..,Order.Traversal.fromRoot_complete ..,Order.Traversal.product_processed_bound ..⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ReachedGraphComparison
