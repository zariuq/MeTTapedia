module

public import Mettapedia.Machines.SyntaxView
public import Mettapedia.Languages.Lean.Spec.ExpressionSupport

/-!
# Immediate views of Lean expressions

A layer contains no recursive syntax other than its child positions.
It is shared by ordinary syntax, topologically ordered records, universe
instances and delayed opening. A name from the substitution is already
in the caller's universe context. A local binder changes its index
shift, never the level assignment of the supplied expression.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ExpressionView

open Lean4Lean Mettapedia.Machines.SyntaxView

variable {X Y : Type}

inductive Layer (X : Type) where
  | bvar (i : Nat)
  | sort (u : VLevel)
  | const (c : Name) (us : List VLevel)
  | app (f a : X)
  | lam (A body : X)
  | forallE (A body : X)
  | letE (A v body : X)
  | lit (l : _root_.Lean.Literal)
  | proj (t : Name) (i : Nat) (s : X)

instance : Functor Layer where
  map f
    | .bvar i => .bvar i
    | .sort u => .sort u
    | .const c us => .const c us
    | .app g a => .app (f g) (f a)
    | .lam A b => .lam (f A) (f b)
    | .forallE A b => .forallE (f A) (f b)
    | .letE A v b => .letE (f A) (f v) (f b)
    | .lit l => .lit l
    | .proj t i s => .proj t i (f s)

instance : LawfulFunctor Layer where
  map_const := rfl
  id_map x := by cases x <;> rfl
  comp_map f g x := by cases x <;> rfl

def build : Layer Expr → Expr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app f a
  | .lam A b => .lam A b
  | .forallE A b => .forallE A b
  | .letE A v b => .letE A v b
  | .lit l => .lit l
  | .proj t i s => .proj t i s

def expose : Expr → Layer Expr
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app f a
  | .lam A b => .lam A b
  | .forallE A b => .forallE A b
  | .letE A v b => .letE A v b
  | .lit l => .lit l
  | .proj t i s => .proj t i s

theorem expose_build (l : Layer Expr) : expose (build l) = l := by cases l <;> rfl

theorem build_expose (t : Expr) : build (expose t) = t := by cases t <;> rfl

def syntaxTree : Access Layer Expr Expr := ⟨expose, id⟩

theorem tree : syntaxTree.Accurate expose := fun e => id_map (expose e)

variable (a : Access Layer Expr X)

theorem rebuild (law : a.Accurate expose) (x : X) :
    build (a.read <$> a.head x) = a.read x := by
  rw [law, build_expose]

/-! ## Universes -/

/-- A level instance touches only the levels at the head. All child
addresses still refer to the uninstantiated expression. -/
def levelsAt (us : List VLevel) : Layer X → Layer X
  | .sort u => .sort (u.inst us)
  | .const c ls => .const c (ls.map (VLevel.inst us))
  | layer => layer

def levels (us : List VLevel) : Access Layer Expr X where
  head x := levelsAt us (a.head x)
  read x := (a.read x).instL us

theorem levels_accurate (law : a.Accurate expose) (us : List VLevel) :
    (levels a us).Accurate expose := by
  intro x
  change (levels a us).read <$> levelsAt us (a.head x) = expose ((a.read x).instL us)
  rw [← rebuild a law x]
  cases a.head x <;> rfl

/-- Two stages compose by acting on the earlier instance's levels. -/
theorem levels_compose (us vs : List VLevel) :
    levels (levels a us) vs = levels a (us.map (VLevel.inst vs)) := by
  have head : ∀ l : Layer X, levelsAt vs (levelsAt us l) =
      levelsAt (us.map (VLevel.inst vs)) l := by
    intro l
    cases l with
    | sort u => simp only [levelsAt, VLevel.inst_inst]
    | const c ls =>
      simp only [levelsAt, List.map_map]
      congr 1
      apply List.map_congr_left
      intro l _
      exact VLevel.inst_inst
    | _ => rfl
  unfold levels
  simp only [head, Expr.instL_instL]

/-! ## Delayed term substitutions -/

inductive Place (X : Type) where
  /-- Replace indices from depth on by the images, leaving room for n new indices. -/
  | delayed (x : X) (images : List Expr) (n depth : Nat)
  /-- An image is shifted under the binders crossed on the way to its occurrence. -/
  | raised (e : Expr) (n depth : Nat)

def read : Place X → Expr
  | .delayed x σ n k => (a.read x).substAll σ n k
  | .raised e n k => e.liftN n k

/-- Descend under exactly the binders of each field. In particular
the definition in a let is outside the scope of its own binder. -/
def descend (k : Nat) (index : Nat → Layer Y) (child : X → Nat → Y) : Layer X → Layer Y
  | .bvar i => index i
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f x => .app (child f k) (child x k)
  | .lam A b => .lam (child A k) (child b (k+1))
  | .forallE A b => .forallE (child A k) (child b (k+1))
  | .letE A v b => .letE (child A k) (child v k) (child b (k+1))
  | .lit l => .lit l
  | .proj t i s => .proj t i (child s k)

def raiseHead (e : Expr) (n k : Nat) : Layer (Place X) :=
  descend k (fun i => .bvar (liftVar n i k)) (fun t => Place.raised t n) (expose e)

def lookup (σ : List Expr) (n k i : Nat) : Layer (Place X) :=
  if i < k then .bvar i
  else match σ[i-k]? with
    | some value => raiseHead value k 0
    | none => .bvar (i - σ.length + n)

def delayed : Access Layer Expr (Place X) where
  head
    | .delayed x σ n k => descend k (lookup σ n k) (fun t => Place.delayed t σ n) (a.head x)
    | .raised t n k => raiseHead t n k
  read := read a

theorem raised (t : Expr) (n k : Nat) :
    read a <$> raiseHead t n k = expose (t.liftN n k) := by
  cases t <;> rfl

theorem at_index (σ : List Expr) (n k i : Nat) :
    read a <$> lookup σ n k i = expose ((Expr.bvar i).substAll σ n k) := by
  rw [lookup, Expr.substAll_bvar]
  split
  · rfl
  · cases σ[i-k]? with
    | none => rfl
    | some t => exact raised a t k 0

theorem accurate (law : a.Accurate expose) : (delayed a).Accurate expose := by
  intro p
  cases p with
  | raised t n k => exact raised a t n k
  | delayed x σ n k =>
    change read a <$> descend k (lookup σ n k) (fun t => Place.delayed t σ n) (a.head x) =
      expose ((a.read x).substAll σ n k)
    rw [← rebuild a law x]
    cases a.head x with
    | bvar i => exact at_index a σ n k i
    | _ => rfl

/-- Specializing a declaration acts before supplying the caller's arguments.
Moving the instance through a substitution would also act on each image. -/
theorem levels_substAll (us : List VLevel) (e : Expr) (σ : List Expr) (n k : Nat) :
    (e.substAll σ n k).instL us =
      (e.instL us).substAll (σ.map (Expr.instL us)) n k := by
  induction e generalizing k with
  | bvar i =>
    rw [Expr.instL, Expr.substAll_bvar, Expr.substAll_bvar, List.getElem?_map, List.length_map]
    split
    · rfl
    · cases σ[i-k]? <;> simp only [Option.map_none, Option.map_some, Option.getD_none,
        Option.getD_some, Expr.instL_liftN, Expr.instL]
  | app _ _ f x | lam _ _ f x | forallE _ _ f x => simp only [Expr.instL, Expr.substAll, f, x]
  | letE _ _ _ l m r => simp only [Expr.instL, Expr.substAll, l, m, r]
  | proj _ _ _ ih => simp only [Expr.instL, Expr.substAll, ih]
  | sort | const | lit => rfl

theorem caller_level_changes :
    let t := Expr.bvar 0
    let arg := Expr.sort (.param 0)
    (t.instL [.zero]).substAll [arg] 0 ≠ (t.substAll [arg] 0).instL [.zero] := by
  intro t arg h
  cases h

end Mettapedia.Languages.Lean.Spec.ExpressionView
