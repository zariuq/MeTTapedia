module

public import Mettapedia.Languages.Lean.Spec.ExpressionView
public import Mettapedia.Languages.Lean.Spec.Versions.ApplicationImages

/-!
# Comparing generated expressions with input rows

A generator can supply a telescope, an application, or a reference to
an existing expression. The comparison asks for just the next layer.
The denotation used in the proof need never be constructed during a
successful comparison. Equal input addresses can short-circuit a pair.
A failed attempt, including exhaustion, retains the ordinary decision.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionComparison

open Mettapedia.Machines.SyntaxView
open Mettapedia.Machines.ImageAgreement (Machine)
open Mettapedia.Machines.ImageAgreement.Binders
open HeadMachine.Products.Images (Head look)
open ExpressionView (Layer)
open Expr

variable {X Y : Type}

/-- Use the same typed head labels and binding increments as comparison
of suspended products. A leaf has no expression children. -/
def describe : Layer X → Form Head X
  | .bvar i => .index i
  | .sort u => .op (.leaf (.sort u)) []
  | .const c ls => .op (.leaf (.const c ls)) []
  | .lit l => .op (.leaf (.lit l)) []
  | .app f a => .op .app [(0,f),(0,a)]
  | .lam A b => .op .lam [(0,A),(1,b)]
  | .forallE A B => .op .pi [(0,A),(1,B)]
  | .letE A v b => .op .«let» [(0,A),(0,v),(1,b)]
  | .proj c i s => .op (.proj c i) [(0,s)]

theorem describe_read (read : X → Expr) (v : Layer X) :
    (describe v).outer.read read = (look (ExpressionView.build (read <$> v))).outer := by
  cases v <;> rfl

def compare (view : Access Layer Expr X) (law : view.Accurate ExpressionView.expose)
    (same : X → X → Bool) (preserves : ∀ a b, same a b = true → view.read a = view.read b) :
    Machine Expr X (Label Head) where
  split e := (look e).outer
  recover := Form.outer_injective.comp HeadMachine.Products.Images.distinct
  nodes := Expr.Extent.count
  size := HeadMachine.Products.Images.smaller
  read := view.read
  expose x := (describe (view.head x)).outer
  reveals x := by rw [describe_read, ExpressionView.rebuild view law x]
  compare := sameLabel Head.same
  labels := label_iff Head.equal
  shared := same
  shortcut := preserves

inductive Piece (X : Type)
  | input (key : X)
  | term (e : Expr)
  | arguments (fn : Expr) (lastFirst : List Expr)
  | functions (domains : List Expr) (result : Piece X)
  | products (domains : List Expr) (result : Piece X)

variable (a : Access Layer Expr X)

def read : Piece X → Expr
  | .input k => a.read k
  | .term e => e
  | .arguments f xs => f.appN xs.reverse
  | .functions As body => lamTel As (read body)
  | .products As body => forallTel As (read body)

def head : Piece X → Layer (Piece X)
  | .input k => Piece.input <$> a.head k
  | .term e => Piece.term <$> ExpressionView.expose e
  | .arguments f [] => Piece.term <$> ExpressionView.expose f
  | .arguments f (x :: xs) => .app (.arguments f xs) (.term x)
  | .functions [] body | .products [] body => head body
  | .functions (A :: As) body => .lam (.term A) (.functions As body)
  | .products (A :: As) body => .forallE (.term A) (.products As body)

def view : Access Layer Expr (Piece X) := ⟨head a, read a⟩

theorem accurate (law : a.Accurate ExpressionView.expose) :
    (view a).Accurate ExpressionView.expose := by
  intro e
  change read a <$> head a e = ExpressionView.expose (read a e)
  induction e with
  | input k =>
    rw [head, Functor.map_map]
    exact law k
  | term e => cases e <;> rfl
  | arguments f xs =>
    cases xs with
    | nil => cases f <;> rfl
    | cons x xs =>
      rw [read,List.reverse_cons,appN_append]
      rfl
  | functions As body ih | products As body ih =>
    cases As with
    | nil => exact ih
    | cons => rfl

variable {n : Nat} (rows : Rows Layer n)

def sameRow : Piece (Fin n) → Piece (Fin n) → Bool
  | .input i, .input j => i == j
  | _, _ => false

def machine : Machine Expr (Piece (Fin n)) (Label Head) :=
  compare (view (rows.access ExpressionView.build))
    (accurate _ (rows.accurate ExpressionView.expose_build)) sameRow (by
      intro x y same
      cases x <;> cases y <;> simp only [sameRow, Bool.false_eq_true] at same
      rw [beq_iff_eq.mp same])

theorem probe {i : Fin n} {p : Piece (Fin n)} {limit : Nat}
    (pass : (machine rows).agrees limit (.input i) p = true) :
    rows.decode ExpressionView.build i = read (rows.access ExpressionView.build) p :=
  (machine rows).sound pass

theorem exact_result (i : Fin n) (p : Piece (Fin n)) (limit : Nat) :
    (machine rows).compareWith Expr.eqB limit (.input i) p = true ↔
      rows.decode ExpressionView.build i = read (rows.access ExpressionView.build) p := by
  rw [Machine.compareWith_eq _ _ (fun _ => Expr.eqB_iff.mpr rfl), Expr.eqB_iff]
  rfl

theorem covered (i : Fin n) (p : Piece (Fin n)) (limit : Nat)
    (enough : Expr.Extent.count (rows.decode ExpressionView.build i) ≤ limit) :
    (machine rows).agrees limit (.input i) p = true ↔
      rows.decode ExpressionView.build i = read (rows.access ExpressionView.build) p :=
  (machine rows).bounded enough

end Mettapedia.Languages.Lean.Spec.ExpressionComparison
