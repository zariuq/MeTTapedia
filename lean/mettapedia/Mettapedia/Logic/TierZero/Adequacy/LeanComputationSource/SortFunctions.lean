module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortRelationRanks

/-!
# Function introduction and application for observed terms

A well-formed graph contains a row realising its value on each
input. Conversely, testing the supported domain suffices for
introduction, since every row has a smaller, typed input whose
value still covers the row's output.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice

namespace SortObservation

variable {n : Nat} {m : Shape n} {x y a b : Expr} {f k : TShape}

def Blocked (x : Expr) := ∀ xs out, ¬ Report x xs out

theorem Blocked.app (h : Blocked x) (a : Expr) : Blocked (.app x a) := by
  intro xs out seen
  cases seen
  exact h _ _ (by assumption)

theorem Test.blocked (left : Blocked x) (right : Blocked y) : Test n m x y := by
  induction n generalizing x y with
  | zero => exact fun _ _ => .inl ⟨left [],right []⟩
  | succ n ih =>
    rw [Test]
    have quiet : Silent x ∧ Silent y := ⟨left [],right []⟩
    refine ⟨fun _ _ => .inl quiet,fun _ => .inl quiet,fun _ _ => .inl quiet,
      fun _ _ _ => .inl quiet,?_⟩
    intro g _ _ _ _ a b _
    exact ih (left.app a) (right.app b)

theorem Rows.result {g : WShapeFun n} {F G : Expr → Expr}
    (rows : Rows (Test n) g.1 F G) (operand : WShape n) (arg : Related operand.T a b) :
    Related (g.app operand).T (F a) (G b) := by
  obtain ⟨i,o,row,le,out,_⟩ := g.2.app_spec operand.2
  change Test n (ShapeFun.app g.1 operand.1) _ _
  rw [out]
  exact rows i o row (Test.lower le arg)

theorem Rows.of_support {g : WShapeFun n} {domain : WShape n} {F G : Expr → Expr}
    (supported : WShape.HasDom g domain)
    (body : ∀ i : WShape n, i.HasType domain →
      ∀ ⦃a b⦄, Related i.T a b → Related (g.app i).T (F a) (G b)) :
    Rows (Test n) g.1 F G := by
  intro i o member a b input
  let ix : WShape n := ⟨i,(g.2.2 (i,o) member).1⟩
  obtain ⟨j,le,ok,moved⟩ := supported.app_witness ix
  have result := body j ok (a := a) (b := b) (Test.lower le input)
  exact Test.lower (Shape.le_trans (g.2.app_of_mem member) moved) result

private theorem apply_rank (shape : WShape (n+1)) (operand : WShape n)
    (fn : Test (n+1) shape.1 x y) (arg : Test n operand.1 a b) :
    Related (match (generalizing := false) shape with
      | ⟨ShapeS.lam g,hg⟩ => (WShapeFun.app ⟨g,hg.1⟩ operand).T
      | _ => TShape.bot) (.app x a) (.app y b) := by
  rcases shape with ⟨s,wf⟩
  cases s with
  | lam graph =>
    exact Rows.result (g := ⟨graph,wf.1⟩) (Test.lam.mp fn) operand arg
  | _ => exact Test.bot

theorem Related.app (fn : Related f x y) (arg : Related k a b) :
    Related (TShape.app f k) (.app x a) (.app y b) := by
  let j := max f.1 k.1
  have hf : f.1 ≤ j+1 := Nat.le_succ_of_le (Nat.le_max_left _ _)
  have hk : k.1 ≤ j := Nat.le_max_right _ _
  exact apply_rank (f.2.lift (j+1) hf) (k.2.lift j hk)
    ((Test.lift hf).mpr fn) ((Test.lift hk).mpr arg)

theorem Related.abstraction {g : WShapeFun n} {domain : WShape n}
    (supported : WShape.HasDom g domain)
    (body : ∀ i : WShape n, i.HasType domain →
      ∀ ⦃a b⦄, Related i.T a b → Related (g.app i).T (.app x a) (.app y b)) :
    Related (WShape.lam' g).T x y := by
  unfold WShape.lam'
  split
  · exact Test.lam.mpr (Rows.of_support supported body)
  · exact Test.bot

variable {d domain : WShape n} {g : WShapeFun n} {A B C D : Expr}

theorem Related.product (dom : Related d.T A C) (supported : WShape.HasDom g domain)
    (body : ∀ i : WShape n, i.HasType domain →
      ∀ ⦃a b⦄, Related i.T a b → Related (g.app i).T (B.inst a) (D.inst b)) :
    Related (WShape.forallE d g).T (.forallE A B) (.forallE C D) :=
  Test.product.mpr (.inr ⟨A,B,C,D,.product,.product,dom,Rows.of_support supported body⟩)

theorem Related.components (terms : Related (WShape.forallE d g).T (.forallE A B) (.forallE C D)) :
    Related d.T A C ∧ ∀ (i : WShape n) ⦃a b⦄, Related i.T a b →
      Related (g.app i).T (B.inst a) (D.inst b) := by
  obtain ⟨dom,rows⟩ := (Test.product.mp terms).opened
  exact ⟨dom,fun i _ _ rel => Rows.result (g := g) rows i rel⟩

/-- A partially applied primitive can be tested by asking for its
next argument. With an empty argument stack neither side responds. -/
theorem Related.pending (quiet : Silent x ∧ Silent y)
    (step : ∀ (k : TShape) ⦃a b⦄, Related k a b →
      Related (TShape.app f k) (.app x a) (.app y b)) : Related f x y := by
  rcases f with ⟨n,⟨s,wf⟩⟩
  cases n with
  | zero => exact fun _ _ => .inl quiet
  | succ n =>
    change Test (n+1) s x y
    rw [Test]
    refine ⟨fun _ _ => .inl quiet,fun _ => .inl quiet,fun _ _ => .inl quiet,
      fun _ _ _ => .inl quiet,?_⟩
    intro g eq i o member a b input
    subst s
    let fn : WShapeFun n := ⟨g,wf.1⟩
    let ix : WShape n := ⟨i,(fn.2.2 (i,o) member).1⟩
    let oy : WShape n := ⟨o,(fn.2.2 (i,o) member).2⟩
    have above : oy.T ≤ TShape.app (WShape.lam fn wf.2).T ix.T :=
      TShape.le_trans (WShape.le_to_T (x := oy) (y := fn.app ix) (fn.2.app_of_mem member))
        (TShape.app_lam_eqv fn wf.2 ix).2
    exact Related.lower above (step ix.T input)

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
